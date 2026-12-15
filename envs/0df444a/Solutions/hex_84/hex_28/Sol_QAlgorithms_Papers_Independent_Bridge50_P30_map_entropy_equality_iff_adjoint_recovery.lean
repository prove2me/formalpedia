-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P30.map_entropy_equality_iff_adjoint_recovery
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:46:24.712887+00:00
-- url     : https://prove2.me/submissions/f9837f0b-7d87-4b93-86e5-6bfae180c456

import Definitions.hex_2f.hex_99.Def_QAlgorithms_Papers_Independent_Bridge50_P30

noncomputable section

open scoped BigOperators Matrix ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open QAlgorithms
open QAlgorithms.Papers.Independent.Bridge50.P30
open QAlgorithms.Papers.Independent.Information100.P50
  (M Lin choiMatrix hilbertSchmidtAdjoint)
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

namespace P30Ent

variable {ι : Type} [Fintype ι] [DecidableEq ι]




noncomputable def G (x : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (x i)

lemma mono (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) : G x ≤ G (B.mulVec x) := by
  have hrow : ∀ i, ∑ j, B i j • Real.negMulLog (x j) ≤ Real.negMulLog (B.mulVec x i) := by
    intro i
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun j => B i j)
      (p := x) (fun j _ => nonneg_of_mem_doublyStochastic hB)
      (sum_row_of_mem_doublyStochastic hB i) (fun j _ => Set.mem_Ici.2 (hx j))
    simpa [Matrix.mulVec, dotProduct] using this
  unfold G
  calc ∑ j, Real.negMulLog (x j) = ∑ i, ∑ j, B i j • Real.negMulLog (x j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hB j, one_smul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i

lemma eq_case (B : Matrix ι ι ℝ) (hB : B ∈ doublyStochastic ℝ ι)
    (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) (heq : G (B.mulVec x) = G x) :
    ∀ i j, B i j ≠ 0 → x j = B.mulVec x i := by
  have hrow : ∀ i, ∑ j, B i j • Real.negMulLog (x j) ≤ Real.negMulLog (B.mulVec x i) := by
    intro i
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun j => B i j)
      (p := x) (fun j _ => nonneg_of_mem_doublyStochastic hB)
      (sum_row_of_mem_doublyStochastic hB i) (fun j _ => Set.mem_Ici.2 (hx j))
    simpa [Matrix.mulVec, dotProduct] using this
  have hsum : ∑ i, ∑ j, B i j • Real.negMulLog (x j) = ∑ j, Real.negMulLog (x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hB j, one_smul]
  have heqrow : ∀ i, Real.negMulLog (B.mulVec x i) = ∑ j, B i j • Real.negMulLog (x j) := by
    have h0 : ∑ i, (Real.negMulLog (B.mulVec x i) - ∑ j, B i j • Real.negMulLog (x j)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]; unfold G at heq; rw [heq, sub_self]
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hrow i))).1 h0 i
      (Finset.mem_univ _)
    linarith
  intro i j hij
  have h := (Real.strictConcaveOn_negMulLog.map_sum_eq_iff' (t := Finset.univ)
    (w := fun j => B i j) (p := x) (fun j _ => nonneg_of_mem_doublyStochastic hB)
    (sum_row_of_mem_doublyStochastic hB i) (fun j _ => Set.mem_Ici.2 (hx j))).1
    (by simpa [Matrix.mulVec, dotProduct] using heqrow i) j (Finset.mem_univ _) hij
  simpa [Matrix.mulVec, dotProduct] using h

def Bm {m : ℕ} (F : Fin m → Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  fun i j => ∑ k, Complex.normSq (F k i j)

lemma Bm_ds {m : ℕ} (F : Fin m → Matrix ι ι ℂ) (h1 : ∑ k, (F k)ᴴ * F k = 1)
    (h2 : ∑ k, F k * (F k)ᴴ = 1) : Bm F ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic]
  refine ⟨fun i j => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _, ?_, ?_⟩
  · funext i
    have := congrFun (congrFun h2 i) i
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.mul_conj] at this
    simp only [Matrix.mulVec, dotProduct, Bm, Pi.one_apply, mul_one]
    rw [Finset.sum_comm]
    exact_mod_cast this
  · funext j
    have := congrFun (congrFun h1 j) j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def] at this
    simp only [Matrix.vecMul, dotProduct, Bm, Pi.one_apply, one_mul]
    rw [Finset.sum_comm]
    have h' : ∀ k i, (starRingEnd ℂ) (F k i j) * F k i j = (Complex.normSq (F k i j) : ℂ) := by
      intro k i; rw [mul_comm, Complex.mul_conj]
    simp only [h'] at this
    exact_mod_cast this

lemma Bm_mulVec {m : ℕ} (F : Fin m → Matrix ι ι ℂ) (p q : ι → ℝ)
    (hq : Matrix.diagonal (fun i => (q i : ℂ)) =
      ∑ k, F k * Matrix.diagonal (fun j => (p j : ℂ)) * (F k)ᴴ) :
    q = (Bm F).mulVec p := by
  funext i
  have := congrFun (congrFun hq i) i
  simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.star_def, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  simp only [Matrix.mulVec, dotProduct, Bm, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h' : ∀ k j, F k i j * (p j : ℂ) * (starRingEnd ℂ) (F k i j) =
      ((Complex.normSq (F k i j) * p j : ℝ) : ℂ) := by
    intro k j; push_cast; rw [mul_right_comm, Complex.mul_conj]
  simp only [h'] at this
  exact_mod_cast this

lemma adj_entry {m : ℕ} (F : Fin m → Matrix ι ι ℂ) (q : ι → ℝ) (a b : ι) :
    (∑ k, (F k)ᴴ * Matrix.diagonal (fun i => (q i : ℂ)) * F k) a b =
      ∑ k, ∑ y, (starRingEnd ℂ) (F k y a) * (q y : ℂ) * F k y b := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Bm_zero {m : ℕ} (F : Fin m → Matrix ι ι ℂ) (i j : ι) (h : Bm F i j = 0) (k : Fin m) :
    F k i j = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (F k i j))).1 h k
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.1 this

theorem core {m : ℕ} (F : Fin m → Matrix ι ι ℂ) (h1 : ∑ k, (F k)ᴴ * F k = 1)
    (h2 : ∑ k, F k * (F k)ᴴ = 1) (p q : ι → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hq : Matrix.diagonal (fun i => (q i : ℂ)) =
      ∑ k, F k * Matrix.diagonal (fun j => (p j : ℂ)) * (F k)ᴴ) :
    G p ≤ G q ∧ (G q = G p ↔
      ∑ k, (F k)ᴴ * Matrix.diagonal (fun i => (q i : ℂ)) * F k =
        Matrix.diagonal (fun j => (p j : ℂ))) := by
  have hB := Bm_ds F h1 h2
  have hqB := Bm_mulVec F p q hq
  have hq0 : ∀ i, 0 ≤ q i := fun i => by
    rw [hqB]; simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (nonneg_of_mem_doublyStochastic hB) (hp j)
  have hle : G p ≤ G q := by rw [hqB]; exact mono _ hB p hp
  refine ⟨hle, ⟨fun heq => ?_, fun hrec => ?_⟩⟩
  · have hk := eq_case _ hB p hp (by rw [← hqB]; exact heq)
    rw [← hqB] at hk
    ext a b
    rw [adj_entry]
    have hterm : ∀ k y, (starRingEnd ℂ) (F k y a) * (q y : ℂ) * F k y b =
        (p a : ℂ) * ((starRingEnd ℂ) (F k y a) * F k y b) := by
      intro k y
      by_cases h0 : Bm F y a = 0
      · simp [Bm_zero F y a h0 k]
      · rw [← hk y a h0]; ring
    simp only [hterm, ← Finset.mul_sum]
    have := congrFun (congrFun h1 a) b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def] at this
    rw [this, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  · have hpB : p = (Bm F).transpose.mulVec q := by
      funext a
      have := congrFun (congrFun hrec a) a
      rw [adj_entry, Matrix.diagonal_apply_eq] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bm, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h' : ∀ k y, (starRingEnd ℂ) (F k y a) * (q y : ℂ) * F k y a =
          ((Complex.normSq (F k y a) * q y : ℝ) : ℂ) := by
        intro k y; push_cast; rw [mul_right_comm, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj]
      simp only [h'] at this
      exact_mod_cast this.symm
    apply le_antisymm _ hle
    have := mono _ (transpose_mem_doublyStochastic_iff.2 hB) q hq0
    rwa [← hpB] at this





lemma trace_cfc_herm (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ A).trace).re = ∑ i, φ (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Matrix.trace_diagonal]

lemma vn_eq (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    vnEntropy A = (∑ i, Real.negMulLog (hA.eigenvalues i)) / Real.log 2 := by
  unfold vnEntropy
  rw [trace_cfc_herm A hA, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.negMulLog, Real.logb]
  ring

lemma spec (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl


lemma unit_facts (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 ∧
    (hA.eigenvectorUnitary : Matrix ι ι ℂ) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact ⟨Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩

lemma spec' (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [← Matrix.star_eq_conjTranspose]; exact spec A hA

theorem wrap {m : ℕ} (E : Fin m → Matrix ι ι ℂ) (h1 : ∑ k, (E k)ᴴ * E k = 1)
    (h2 : ∑ k, E k * (E k)ᴴ = 1) (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) :
    vnEntropy ρ ≤ vnEntropy (krausApply E ρ) ∧
      (vnEntropy (krausApply E ρ) = vnEntropy ρ ↔
        ∑ k, (E k)ᴴ * krausApply E ρ * E k = ρ) := by
  have hσ : (krausApply E ρ).PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ => hρ.mul_mul_conjTranspose_same (E k)
  set σ := krausApply E ρ with hσdef
  have hH := hρ.isHermitian
  have hK := hσ.isHermitian
  obtain ⟨hU1, hU2⟩ := unit_facts ρ hH
  obtain ⟨hV1, hV2⟩ := unit_facts σ hK
  have hρs := spec' ρ hH
  have hσs := spec' σ hK
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set V : Matrix ι ι ℂ := (hK.eigenvectorUnitary : Matrix ι ι ℂ)
  set p := hH.eigenvalues
  set q := hK.eigenvalues
  have hp : ∀ j, 0 ≤ p j := hρ.eigenvalues_nonneg
  set F : Fin m → Matrix ι ι ℂ := fun k => Vᴴ * E k * U with hF
  have h1' : ∑ k, (F k)ᴴ * F k = 1 := by
    have : ∀ k, (F k)ᴴ * F k = Uᴴ * ((E k)ᴴ * E k) * U := by
      intro k
      simp only [hF, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ, hV2, Matrix.one_mul]
    simp only [this, ← Finset.sum_mul, ← Finset.mul_sum, h1, Matrix.mul_one, hU1]
  have h2' : ∑ k, F k * (F k)ᴴ = 1 := by
    have : ∀ k, F k * (F k)ᴴ = Vᴴ * (E k * (E k)ᴴ) * V := by
      intro k
      simp only [hF, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
    simp only [this, ← Finset.sum_mul, ← Finset.mul_sum, h2, Matrix.mul_one, hV1]
  have hq : Matrix.diagonal (fun i => (q i : ℂ)) =
      ∑ k, F k * Matrix.diagonal (fun j => (p j : ℂ)) * (F k)ᴴ := by
    have e1 : Matrix.diagonal (fun i => (q i : ℂ)) = Vᴴ * σ * V := by
      conv_rhs => rw [hσs]
      simp only [Matrix.mul_assoc, hV2, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hV1, Matrix.one_mul, Matrix.mul_one]
    have : ∀ k, F k * Matrix.diagonal (fun j => (p j : ℂ)) * (F k)ᴴ =
        Vᴴ * (E k * (U * Matrix.diagonal (fun j => (p j : ℂ)) * Uᴴ) * (E k)ᴴ) * V := by
      intro k
      simp only [hF, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e1, Finset.sum_congr rfl fun k _ => this k, ← Finset.sum_mul, ← Finset.mul_sum, ← hρs]
    rfl
  have hrec : ∑ k, (F k)ᴴ * Matrix.diagonal (fun i => (q i : ℂ)) * F k =
      Uᴴ * (∑ k, (E k)ᴴ * σ * E k) * U := by
    have : ∀ k, (F k)ᴴ * Matrix.diagonal (fun i => (q i : ℂ)) * F k =
        Uᴴ * ((E k)ᴴ * (V * Matrix.diagonal (fun i => (q i : ℂ)) * Vᴴ) * E k) * U := by
      intro k
      simp only [hF, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.sum_mul, ← Finset.mul_sum, ← hσs]
  have hdp : Matrix.diagonal (fun j => (p j : ℂ)) = Uᴴ * ρ * U := by
    conv_rhs => rw [hρs]
    simp only [Matrix.mul_assoc, hU2, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨hle, hiff⟩ := core F h1' h2' p q hp hq
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ev1 : vnEntropy ρ = G p / Real.log 2 := vn_eq ρ hH
  have ev2 : vnEntropy σ = G q / Real.log 2 := vn_eq σ hK
  refine ⟨?_, ?_⟩
  · rw [ev1, ev2]; exact div_le_div_of_nonneg_right hle hl.le
  · rw [ev1, ev2, div_left_inj' hl.ne', hiff, hrec, hdp]
    constructor
    · intro h
      have := congrArg (fun X => U * X * Uᴴ) h
      simp only [Matrix.mul_assoc, hU2, Matrix.mul_one] at this
      simpa [← Matrix.mul_assoc, hU2] using this
    · intro h; rw [h]

end P30Ent

namespace P30Ent

lemma kraus_single {N m : ℕ} (E : Fin m → Matrix (Fin N) (Fin N) ℂ) (a b y z : Fin N) :
    krausApply E (Matrix.single a b 1) y z = ∑ k, E k y a * (starRingEnd ℂ) (E k z b) := by
  simp only [krausApply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, Complex.star_def,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma hsa_eq {N m : ℕ} (Phi : Lin N N) (E : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (hE : ∀ ρ, Phi ρ = krausApply E ρ) (Y : M N) :
    hilbertSchmidtAdjoint Phi Y = ∑ k, (E k)ᴴ * Y * E k := by
  ext a b
  simp only [hilbertSchmidtAdjoint, hE, kraus_single, map_sum, map_mul, Complex.conj_conj]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Finset.sum_mul]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma bist_data {N : ℕ} (Phi : Lin N N) (hPhi : IsBistochastic Phi) :
    ∃ (m : ℕ) (E : Fin m → Matrix (Fin N) (Fin N) ℂ), (∑ k, (E k)ᴴ * E k = 1) ∧
      (∑ k, E k * (E k)ᴴ = 1) ∧ ∀ ρ, Phi ρ = krausApply E ρ := by
  obtain ⟨⟨m, E, hK, hE⟩, h1⟩ := hPhi
  refine ⟨m, E, hK, ?_, hE⟩
  have := hE 1
  rw [h1] at this
  simpa [krausApply] using this.symm

end P30Ent

namespace P30Map

open P30Ent

/-- `E ⊗ I` on output × input. -/
def ext {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fun p q => if p.2 = q.2 then A p.1 q.1 else 0

lemma ext_ct {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : (ext A)ᴴ = ext Aᴴ := by
  ext p q
  simp only [ext, Matrix.conjTranspose_apply]
  by_cases h : p.2 = q.2
  · simp [h]
  · simp [h, Ne.symm h]

lemma ext_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : ext A * ext B = ext (A * B) := by
  ext p q
  simp only [ext, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero]
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  by_cases h : p2 = q2
  · subst h; simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp only [h, if_false]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h2.trans h1) h

lemma ext_sum {N m : ℕ} (A : Fin m → Matrix (Fin N) (Fin N) ℂ) : ∑ k, ext (A k) = ext (∑ k, A k) := by
  ext p q
  simp only [ext, Matrix.sum_apply]
  split_ifs <;> simp

lemma ext_one {N : ℕ} : ext (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  ext p q
  simp only [ext, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- block (x,w) of a matrix on output × input -/
def blk {N : ℕ} (Y : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (x w : Fin N) : M N :=
  fun y z => Y (y, x) (z, w)

lemma kraus_ext {N m : ℕ} (E : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (y x z w : Fin N) :
    (∑ k, ext (E k) * Y * (ext (E k))ᴴ) (y, x) (z, w) = krausApply E (blk Y x w) y z := by
  simp only [ext_ct]
  simp only [krausApply, Matrix.sum_apply, blk, ext, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma adj_ext {N m : ℕ} (E : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (y x z w : Fin N) :
    (∑ k, (ext (E k))ᴴ * Y * ext (E k)) (y, x) (z, w) =
      (∑ k, (E k)ᴴ * blk Y x w * E k) y z := by
  rw [Finset.sum_congr rfl fun k _ => by rw [ext_ct]]
  simp only [Matrix.sum_apply, blk, ext, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma blk_choi {N : ℕ} (Psi : Lin N N) (x w : Fin N) :
    blk (choiMatrix Psi) x w = Psi (Matrix.single x w 1) := rfl

lemma choi_comp {N m : ℕ} (Phi Psi : Lin N N) (E : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (hE : ∀ ρ, Phi ρ = krausApply E ρ) :
    choiMatrix (Phi.comp Psi) = ∑ k, ext (E k) * choiMatrix Psi * (ext (E k))ᴴ := by
  ext ⟨y, x⟩ ⟨z, w⟩
  rw [kraus_ext, blk_choi, ← hE]
  rfl

lemma choi_psd {N : ℕ} (Psi : Lin N N) (hPsi : IsChannel Psi) : (choiMatrix Psi).PosSemidef := by
  obtain ⟨m, G, _, hG⟩ := hPsi
  let K : Matrix (Fin N × Fin N) (Fin m) ℂ := Matrix.of fun p l => G l p.1 p.2
  have : choiMatrix Psi = K * Kᴴ := by
    ext ⟨y, x⟩ ⟨z, w⟩
    show Psi _ y z = _
    rw [hG]
    simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and, K]
  rw [this]
  exact Matrix.posSemidef_self_mul_conjTranspose _

end P30Map

open P30Ent P30Map in
theorem solution
    {N : ℕ} (hN : 0 < N) (Phi Psi : Lin N N)
    (hPhi : IsBistochastic Phi) (hPsi : IsChannel Psi) :
    mapEntropy (Phi.comp Psi) = mapEntropy Psi ↔
      (fun X => hilbertSchmidtAdjoint Phi (Phi (Psi X))) = Psi.toFun := by
  obtain ⟨m, E, h1, h2, hE⟩ := bist_data Phi hPhi
  set c : ℂ := ((N : ℂ))⁻¹ with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact inv_ne_zero (by exact_mod_cast hN.ne')
  have hcnn : 0 ≤ c := by
    rw [hc, show ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (by positivity)
  have hJ : (c • choiMatrix Psi).PosSemidef := (choi_psd Psi hPsi).smul hcnn
  have h1' : ∑ k, (ext (E k))ᴴ * ext (E k) = 1 := by
    simp only [ext_ct, ext_mul, ext_sum, h1, ext_one]
  have h2' : ∑ k, ext (E k) * (ext (E k))ᴴ = 1 := by
    simp only [ext_ct, ext_mul, ext_sum, h2, ext_one]
  have hW := (wrap (fun k => ext (E k)) h1' h2' (c • choiMatrix Psi) hJ).2
  have hka : krausApply (fun k => ext (E k)) (c • choiMatrix Psi) = c • choiMatrix (Phi.comp Psi) := by
    rw [choi_comp Phi Psi E hE, krausApply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.mul_smul, Matrix.smul_mul]
  unfold mapEntropy
  rw [← hc, ← hka, hW, hka]
  rw [show (∑ k, (ext (E k))ᴴ * (c • choiMatrix (Phi.comp Psi)) * ext (E k)) =
      c • ∑ k, (ext (E k))ᴴ * choiMatrix (Phi.comp Psi) * ext (E k) by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.mul_smul, Matrix.smul_mul]]
  rw [smul_right_injective _ hc0 |>.eq_iff]
  have hent : ∀ x w y z, (∑ k, (ext (E k))ᴴ * choiMatrix (Phi.comp Psi) * ext (E k)) (y, x) (z, w)
      = hilbertSchmidtAdjoint Phi (Phi (Psi (Matrix.single x w 1))) y z := by
    intro x w y z
    rw [adj_ext, hsa_eq Phi E hE]
    rfl
  constructor
  · intro h
    have hb : ∀ x w, hilbertSchmidtAdjoint Phi (Phi (Psi (Matrix.single x w 1))) =
        Psi (Matrix.single x w 1) := by
      intro x w; ext y z
      rw [← hent, h]; rfl
    funext X
    have hlin : ∀ Y : M N, hilbertSchmidtAdjoint Phi (Phi (Psi Y)) =
        ∑ k, (E k)ᴴ * Phi (Psi Y) * E k := fun Y => hsa_eq Phi E hE _
    let L : M N →ₗ[ℂ] M N :=
      { toFun := fun Y => ∑ k, (E k)ᴴ * Y * E k
        map_add' := by intro a b; simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        map_smul' := by intro a b; simp [Finset.smul_sum] }
    have hL : ∀ Y, hilbertSchmidtAdjoint Phi (Phi (Psi Y)) = (L.comp (Phi.comp Psi)) Y := by
      intro Y; rw [hlin]; rfl
    show hilbertSchmidtAdjoint Phi (Phi (Psi X)) = Psi X
    rw [hL]
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    conv_rhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
    rw [show Matrix.single x w (X x w) = X x w • Matrix.single x w (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]]
    rw [map_smul, map_smul]
    congr 1
    rw [← hL, hb]
  · intro h
    ext ⟨y, x⟩ ⟨z, w⟩
    rw [hent]
    have := congrFun h (Matrix.single x w 1)
    exact congrFun (congrFun this y) z
