-- Prove2me | solution 1 for SharpQCap.corollary_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:03:37.369183+00:00
-- url     : https://prove2.me/submissions/6bac5d78-8f3f-44c6-8eb1-bc87516dc1f5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples
import Definitions.hex_59.hex_7f.Def_SharpQCap_CoherentInfo
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight
import Theorems.hex_65.hex_c9.Thm_SharpQCap_theorem_1
import Theorems.hex_d9.hex_ef.Thm_SharpQCap_theorem_4
import Theorems.hex_ab.hex_88.Thm_SharpQCap_theorem_8
import Theorems.hex_34.hex_07.Thm_SharpQCap_eq_14
import Theorems.hex_00.hex_5e.Thm_SharpQCap_eq_41

open Matrix Filter
open scoped Kronecker ComplexOrder

namespace SharpQCap
namespace C6R
open WildeQIT

variable {d : ℕ}

/-- `(1 - q) X ⊕ q Tr(X) |e⟩⟨e|`, the output of `E_{q,d}`. -/
noncomputable def ersOut (q : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℂ :=
  Matrix.of fun b b' => match b, b' with
    | some i, some j => ((1 - q : ℝ) : ℂ) * X i j
    | none, none => (q : ℂ) * X.trace
    | _, _ => 0

lemma erasure_apply (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (X : Matrix (Fin d) (Fin d) ℂ) :
    (erasure d p h0 h1).apply X = ersOut p X := by
  have hs1 : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) :=
    cSqrt_mul_self (by linarith)
  have hs2 : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := cSqrt_mul_self h0
  ext b b'
  show (∑ s : Option (Fin d), erasureKraus d p s * X * (erasureKraus d p s)ᴴ) b b' = _
  rcases b with _ | i <;> rcases b' with _ | j <;>
    simp [Fintype.sum_option, Matrix.sum_apply, Matrix.mul_apply, erasureKraus, ersOut,
      Complex.conj_ofReal, Matrix.trace, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq,
      Finset.sum_ite_eq']
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hs2]
    ring
  · rw [show (1 : ℂ) - (p : ℂ) = ((1 - p : ℝ) : ℂ) by push_cast; ring, ← hs1]
    ring

lemma compl_erasure (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (X : Matrix (Fin d) (Fin d) ℂ) :
    compl (erasure d p h0 h1) X = ersOut (1 - p) X := by
  have hs1 : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) :=
    cSqrt_mul_self (by linarith)
  have hs2 : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := cSqrt_mul_self h0
  ext b b'
  change (erasureKraus d p b * X * (erasureKraus d p b')ᴴ).trace = _
  rcases b with _ | i <;> rcases b' with _ | j <;>
    simp [Fintype.sum_option, Matrix.sum_apply, Matrix.mul_apply, erasureKraus, ersOut,
      Complex.conj_ofReal, Matrix.trace, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq,
      Finset.sum_ite_eq']
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show (1 : ℂ) - (p : ℂ) = ((1 - p : ℝ) : ℂ) by push_cast; ring, ← hs1]
    ring
  · rw [← hs2]
    ring

/-- Kraus operators of the flag-keeping channel `F_r`: keep the data block with weight `r`,
send it to the flag with weight `1 - r`, keep the flag. -/
noncomputable def FKkraus (r : ℝ) :
    Option (Option (Fin d)) → Matrix (Option (Fin d)) (Option (Fin d)) ℂ
  | none => Matrix.of fun b b' => if b = b' ∧ b ≠ none then (Real.sqrt r : ℂ) else 0
  | some none => Matrix.of fun b b' => if b = none ∧ b' = none then 1 else 0
  | some (some i) => Matrix.of fun b b' =>
      if b = none ∧ b' = some i then (Real.sqrt (1 - r) : ℂ) else 0

lemma FKkraus_complete (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ k, (FKkraus (d := d) r k)ᴴ * FKkraus r k = 1 := by
  have hs1 : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := cSqrt_mul_self hr0
  have hs2 : (Real.sqrt (1 - r) : ℂ) * (Real.sqrt (1 - r) : ℂ) = ((1 - r : ℝ) : ℂ) :=
    cSqrt_mul_self (by linarith)
  ext c c'
  rw [Fintype.sum_option, Fintype.sum_option]
  rcases c with _ | i <;> rcases c' with _ | j <;>
    simp [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, FKkraus, Fintype.sum_option,
      Complex.conj_ofReal, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq, Finset.sum_ite_eq',
      Matrix.one_apply]
  · by_cases hij : i = j
    · subst hij
      simp [hs1, hs2]
    · simp [hij]
      intro h
      exact absurd h.symm hij

/-- The flag-keeping channel. -/
noncomputable def FK (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    [inst : DecidableEq (Option (Fin d))] : QChannel (Option (Fin d)) (Option (Fin d)) where
  ι := Option (Option (Fin d))
  K := FKkraus r
  complete := by
    convert FKkraus_complete (d := d) r hr0 hr1

lemma FK_apply (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) [inst : DecidableEq (Option (Fin d))]
    (q : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (FK r hr0 hr1).apply (ersOut q X) = ersOut (1 - r * (1 - q)) X := by
  have hs1 : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := cSqrt_mul_self hr0
  have hs2 : (Real.sqrt (1 - r) : ℂ) * (Real.sqrt (1 - r) : ℂ) = ((1 - r : ℝ) : ℂ) :=
    cSqrt_mul_self (by linarith)
  ext b b'
  show (∑ k : Option (Option (Fin d)), FKkraus r k * ersOut q X * (FKkraus r k)ᴴ) b b' = _
  rw [Fintype.sum_option, Fintype.sum_option]
  rcases b with _ | i <;> rcases b' with _ | j <;>
    simp [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, FKkraus, Fintype.sum_option,
      Complex.conj_ofReal, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq, Finset.sum_ite_eq',
      ersOut, Matrix.trace]
  · have h : ∀ i, (Real.sqrt (1 - r) : ℂ) * ((1 - (q : ℂ)) * X i i) * (Real.sqrt (1 - r) : ℂ) =
        ((1 - r : ℝ) : ℂ) * ((1 - (q : ℂ)) * X i i) := by
      intro i; rw [← hs2]; ring
    simp only [h]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    push_cast
    ring
  · rw [← hs1]
    ring

/-! ### Degradability and antidegradability of `E_{p,d}` -/

theorem erasure_ad (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hp : 1 / 2 ≤ p) :
    IsAntidegradable (erasure d p h0 h1) := by
  unfold IsAntidegradable
  have hpp : 0 < p := by linarith
  have hr0 : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hpp.le
  have hr1 : (1 - p) / p ≤ 1 := by rw [div_le_one hpp]; linarith
  have key : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      @QChannel.apply (Option (Fin d)) (Option (Fin d)) _ _ (Classical.decEq _)
        (FK ((1 - p) / p) hr0 hr1 (inst := Classical.decEq _)) (ersOut (1 - p) X) =
      (erasure d p h0 h1).apply X := by
    intro X
    rw [FK_apply, erasure_apply]
    congr 1
    field_simp
    ring
  refine ⟨FK ((1 - p) / p) hr0 hr1 (inst := Classical.decEq _), fun X => ?_⟩
  have hc : compl (erasure d p h0 h1) X = ersOut (1 - p) X := compl_erasure p h0 h1 X
  exact (key X).symm.trans (congrArg _ hc.symm)

theorem erasure_deg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hp : p ≤ 1 / 2) :
    IsDegradable (erasure d p h0 h1) := by
  have hpp : 0 < 1 - p := by linarith
  have hr0 : 0 ≤ p / (1 - p) := div_nonneg h0 hpp.le
  have hr1 : p / (1 - p) ≤ 1 := by rw [div_le_one hpp]; linarith
  have key : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      (FK (p / (1 - p)) hr0 hr1).apply ((erasure d p h0 h1).apply X) = ersOut (1 - p) X := by
    intro X
    rw [erasure_apply, FK_apply]
    congr 1
    field_simp
  refine ⟨FK (p / (1 - p)) hr0 hr1, fun X => ?_⟩
  have hc : compl (erasure d p h0 h1) X = ersOut (1 - p) X := compl_erasure p h0 h1 X
  exact hc.trans (key X).symm

/-- The isometric embedding `ρ ↦ ρ ⊕ 0`. -/
def embK (d : ℕ) : Matrix (Option (Fin d)) (Fin d) ℂ :=
  Matrix.of fun b a => if b = some a then 1 else 0

def embCh (d : ℕ) : QChannel (Fin d) (Option (Fin d)) where
  ι := Unit
  K _ := embK d
  complete := by
    ext a a'
    by_cases h : a = a' <;>
      simp [embK, Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply, h, eq_comm]

lemma embCh_apply (X : Matrix (Fin d) (Fin d) ℂ) : (embCh d).apply X = ersOut 0 X := by
  ext b b'
  show (∑ _u : Unit, embK d * X * (embK d)ᴴ) b b' = _
  rcases b with _ | i <;> rcases b' with _ | j <;>
    simp [embK, Matrix.mul_apply, ersOut, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq,
      Finset.sum_ite_eq']

lemma ersOut_affine (p : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    ((2 * p : ℝ) : ℂ) • ersOut (1 / 2) X + ((1 - 2 * p : ℝ) : ℂ) • ersOut 0 X = ersOut p X := by
  ext b b'
  rcases b with _ | i <;> rcases b' with _ | j <;> simp [ersOut] <;> ring

/-! ### Entropies at the maximally mixed input -/

lemma vnEntropy_inst {n : Type} [Fintype n] (i1 i2 : DecidableEq n) (ρ : Matrix n n ℂ) :
    @ShadowTomography.QuantumLB.vnEntropy n _ i1 ρ = @ShadowTomography.QuantumLB.vnEntropy n _ i2 ρ := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl

lemma vnEntropy_diag {n : Type} [Fintype n] [DecidableEq n] (f : n → ℝ) :
    ShadowTomography.QuantumLB.vnEntropy (Matrix.diagonal (fun i => (f i : ℂ))) =
      -∑ i, f i * Real.logb 2 (f i) := by
  have hH : (Matrix.diagonal (fun i => (f i : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [Complex.conj_ofReal]
  unfold ShadowTomography.QuantumLB.vnEntropy
  rw [dif_pos hH]
  congr 1
  have h1 := hH.roots_charpoly_eq_eigenvalues
  have h2 : (Matrix.diagonal (fun i => (f i : ℂ))).charpoly.roots =
      Multiset.map (fun i => (f i : ℂ)) Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h3 := congrArg (fun m : Multiset ℂ => (m.map (fun z => z.re * Real.logb 2 z.re)).sum)
    (h1.symm.trans h2)
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re, Complex.ofReal_re] at h3
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  exact h3

/-- The maximally mixed input. -/
noncomputable def rho0 (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := ((1 / d : ℝ) : ℂ) • 1

lemma rho0_density (hd : 1 ≤ d) : IsDensityOperator (rho0 d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity)), ?_⟩
  simp only [rho0, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  field_simp

/-- `ersOut q (I/d)` is diagonal with entries `q` (flag) and `(1-q)/d` (data). -/
noncomputable def gq (d : ℕ) (q : ℝ) : Option (Fin d) → ℝ
  | none => q
  | some _ => (1 - q) / d

lemma ersOut_rho0 (hd : 1 ≤ d) (q : ℝ) :
    ersOut q (rho0 d) = Matrix.diagonal (fun b => (gq d q b : ℂ)) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  ext b b'
  rcases b with _ | i <;> rcases b' with _ | j
  · simp [ersOut, rho0, gq, Matrix.trace_smul]
    field_simp
  · simp [ersOut, gq]
  · simp [ersOut, gq]
  · by_cases hij : i = j
    · subst hij
      simp [ersOut, rho0, gq]
      ring
    · simp [ersOut, rho0, gq, hij, Matrix.one_apply_ne hij]

lemma xlogb_div (x c : ℝ) (hc : 0 < c) :
    x * Real.logb 2 (x / c) = x * Real.logb 2 x - x * Real.logb 2 c := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.logb_div hx hc.ne']
    ring

lemma entropy_ersOut (hd : 1 ≤ d) (q : ℝ) :
    ShadowTomography.QuantumLB.vnEntropy (ersOut q (rho0 d)) =
      -(q * Real.logb 2 q + ((1 - q) * Real.logb 2 (1 - q) - (1 - q) * Real.logb 2 d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [ersOut_rho0 hd, vnEntropy_diag, Fintype.sum_option]
  simp only [gq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (d : ℝ) * ((1 - q) / d * Real.logb 2 ((1 - q) / d)) =
    (1 - q) * Real.logb 2 ((1 - q) / d) by field_simp, xlogb_div _ _ hd0]

lemma coherentInfo_erasure (hd : 1 ≤ d) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    coherentInfo (erasure d p h0 h1) (rho0 d) = (1 - 2 * p) * Real.logb 2 d := by
  unfold coherentInfo
  rw [erasure_apply, entropy_ersOut hd]
  have hc := congrArg (@ShadowTomography.QuantumLB.vnEntropy (Option (Fin d)) _ (Classical.decEq _))
    (compl_erasure p h0 h1 (rho0 d))
  rw [show ∀ x : Matrix (Option (Fin d)) (Option (Fin d)) ℂ,
      @ShadowTomography.QuantumLB.vnEntropy (Option (Fin d)) _ (Classical.decEq _) x =
        ShadowTomography.QuantumLB.vnEntropy x from fun x => vnEntropy_inst _ _ x] at hc
  erw [hc, entropy_ersOut hd]
  ring

/-! ### The trivial code: `Q ≥ 0` -/

section Triv

/-- Trace preservation of a Kraus family acting on the right factor. -/
lemma trace_kraus {R Y Xs ι : Type} [Fintype R] [DecidableEq R] [Fintype Y] [Fintype Xs]
    [DecidableEq Xs] [Fintype ι] (P : ι → Matrix Y Xs ℂ) (hP : ∑ k, (P k)ᴴ * P k = 1)
    (X : Matrix (R × Xs) (R × Xs) ℂ) :
    (∑ k, ((1 : Matrix R R ℂ) ⊗ₖ P k) * X * ((1 : Matrix R R ℂ) ⊗ₖ P k)ᴴ).trace =
      X.trace := by
  rw [Matrix.trace_sum]
  have h : ∀ k, (((1 : Matrix R R ℂ) ⊗ₖ P k) * X * ((1 : Matrix R R ℂ) ⊗ₖ P k)ᴴ).trace =
      (((1 : Matrix R R ℂ) ⊗ₖ ((P k)ᴴ * P k)) * X).trace := by
    intro k
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul]
  simp only [h, ← Matrix.trace_sum, ← Matrix.sum_mul]
  have h2 : ∑ k, (1 : Matrix R R ℂ) ⊗ₖ ((P k)ᴴ * P k) =
      (1 : Matrix R R ℂ) ⊗ₖ (1 : Matrix Xs Xs ℂ) := by
    rw [← hP]
    ext ⟨a, b⟩ ⟨c, e⟩
    simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
  rw [h2, one_kronecker_one, Matrix.one_mul]

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma powKraus_complete (R : QChannel A' B) (n : ℕ) :
    ∑ k : Fin n → R.ι, (powKraus R n k)ᴴ * powKraus R n k = 1 := by
  ext x x'
  have h1 : ∀ a a' : A', ∑ i, ∑ b, star (R.K i b a) * R.K i b a' =
      (1 : Matrix A' A' ℂ) a a' := by
    intro a a'
    rw [← R.complete]
    simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  have h2 : ∑ k : Fin n → R.ι, ((powKraus R n k)ᴴ * powKraus R n k) x x' =
      ∏ j, ∑ i, ∑ b, star (R.K i b (x j)) * R.K i b (x' j) := by
    rw [Fintype.prod_sum (fun j (i : R.ι) => ∑ b, star (R.K i b (x j)) * R.K i b (x' j))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Matrix.mul_apply, conjTranspose_apply, powKraus, Matrix.of_apply, star_prod]
    rw [Fintype.prod_sum (fun j (b : B) => star (R.K (k j) b (x j)) * R.K (k j) b (x' j))]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.prod_mul_distrib]
  rw [Matrix.sum_apply, h2]
  simp only [h1, Matrix.one_apply]
  by_cases hxx : x = x'
  · subst hxx
    simp
  · rw [if_neg hxx]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma trace_refApply (N : QChannel A' B) (R : Type) [Fintype R] [DecidableEq R]
    (X : Matrix (R × A') (R × A') ℂ) : (refApply N R X).trace = X.trace :=
  trace_kraus N.K N.complete X

lemma trace_refPowApply (N : QChannel A' B) (n : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (X : Matrix (R × (Fin n → A')) (R × (Fin n → A')) ℂ) :
    (refPowApply N n R X).trace = X.trace :=
  trace_kraus (powKraus N n) (powKraus_complete N n) X

lemma trace_bellState (M : ℕ) (hM : 1 ≤ M) : (bellState M).trace = 1 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [bellState, bellVec, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type]
  have h : ∀ i : Fin M, ∑ j : Fin M,
      (if (i, j).1 = (i, j).2 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0) *
        star (if (i, j).1 = (i, j).2 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0) =
      (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [if_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt hM0.le]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

lemma bellState_posSemidef (M : ℕ) : (bellState M).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

lemma refApply_posSemidef (N : QChannel A' B) (R : Type) [Fintype R] [DecidableEq R]
    {X : Matrix (R × A') (R × A') ℂ} (hX : X.PosSemidef) : (refApply N R X).PosSemidef := by
  unfold refApply
  exact Matrix.posSemidef_sum _ (fun i _ => hX.mul_mul_conjTranspose_same _)

lemma code_input_density {n M : ℕ} (hM : 1 ≤ M) (E : QChannel (Fin M) (Fin n → A')) :
    IsDensityOperator (refApply E (Fin M) (bellState M)) :=
  ⟨refApply_posSemidef E (Fin M) (bellState_posSemidef M), by
    rw [trace_refApply, trace_bellState M hM]⟩

/-- For `M = 1` the Bell overlap is the (real part of the) trace. -/
lemma bellOverlap_one (ω : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
    bellOverlap 1 ω = (ω.trace).re := by
  simp [bellOverlap, bellVec, dotProduct, Matrix.mulVec, Matrix.trace, Fintype.sum_prod_type]

/-- The trivial encoder `Fin 1 → A'^n` preparing a fixed basis state. -/
noncomputable def trivEnc [Nonempty A'] (n : ℕ) : QChannel (Fin 1) (Fin n → A') where
  ι := Unit
  K _ := Matrix.of fun a _ => if a = (fun _ => Classical.arbitrary A') then 1 else 0
  complete := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j]

/-- The trivial decoder `B^n → Fin 1` (the trace). -/
noncomputable def trivDec (n : ℕ) : QChannel (Fin n → B) (Fin 1) where
  ι := Fin n → B
  K b := Matrix.of fun _ c => if c = b then 1 else 0
  complete := by
    ext c c'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases h : c = c'
    · subst h
      simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro s _
      by_cases hb : c = b
      · subst hb
        simp [Ne.symm h]
      · simp [hb]

/-- The trivial code sequence (`M_n = 1`). -/
noncomputable def trivSeq [Nonempty A'] (N : QChannel A' B) : CodeSeq N :=
  ⟨fun _ => 1, fun n => ⟨trivEnc n, trivDec n⟩⟩

lemma trivSeq_fidelity [Nonempty A'] (N : QChannel A' B) (n : ℕ) :
    (trivSeq N).fidelity n = 1 := by
  show schemeFidelity N n 1 (refApply (trivEnc n) (Fin 1) (bellState 1)) (trivDec n) = 1
  unfold schemeFidelity
  rw [bellOverlap_one, trace_refApply, trace_refPowApply, trace_refApply,
    trace_bellState 1 le_rfl]
  simp

lemma trivSeq_rate [Nonempty A'] (N : QChannel A' B) : (trivSeq N).liminfRate = 0 := by
  have h : ∀ n, (trivSeq N).rate n = 0 := by
    intro n
    simp [CodeSeq.rate, trivSeq]
  simp only [CodeSeq.liminfRate, h]
  exact liminf_const _


lemma Qcap_nonneg [Nonempty A'] (N : QChannel A' B) : (0 : EReal) ≤ Qcap N := by
  have herr : (trivSeq N).limsupError ≤ ((0 : ℝ) : EReal) := by
    unfold CodeSeq.limsupError
    have h : ∀ n, (((trivSeq N).error n : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
      intro n
      simp [CodeSeq.error, trivSeq_fidelity N n]
    simp only [h, limsup_const, le_refl]
  have := le_sSup (s := {x : EReal | ∃ c : CodeSeq N, c.limsupError ≤ ((0 : ℝ) : EReal) ∧
    x = c.liminfRate}) ⟨trivSeq N, herr, rfl⟩
  rw [trivSeq_rate] at this
  exact this

end Triv

/-! ### Corollary 6 -/

theorem main (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Qexp (erasure d p h0 h1) = ((max (1 - 2 * p) 0 * Real.logb 2 d : ℝ) : EReal) ∧
      Qcap (erasure d p h0 h1) = ((max (1 - 2 * p) 0 * Real.logb 2 d : ℝ) : EReal) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hlogd : 0 ≤ Real.logb 2 d := Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
  have h14 := eq_14 (erasure d p h0 h1)
  by_cases hp : p < 1 / 2
  · rw [max_eq_left (by linarith)]
    have h4 := theorem_4 (erasure d p h0 h1) (erasure_deg (d := d) p h0 h1 hp.le)
    have hQ1 : (((1 - 2 * p) * Real.logb 2 d : ℝ) : EReal) ≤ Q1 (erasure d p h0 h1) := by
      apply le_sSup
      exact ⟨rho0 d, rho0_density hd, by rw [coherentInfo_erasure hd p h0 h1]⟩
    have hmem : 2 * p ∈ adWeightSet (erasure d p h0 h1) := by
      refine ⟨by linarith, by linarith, erasure d (1 / 2) (by norm_num) (by norm_num), embCh d,
        erasure_ad (1 / 2) (by norm_num) (by norm_num) le_rfl, fun X => ?_⟩
      rw [erasure_apply, erasure_apply, embCh_apply, ersOut_affine]
    have hw : 2 * p ≤ wAD (erasure d p h0 h1) := (eq_41 (erasure d p h0 h1)).2.2 hmem
    have h8 := theorem_8 (erasure d p h0 h1)
    have hU : UAD (erasure d p h0 h1) ≤ (1 - 2 * p) * Real.logb 2 d := by
      unfold UAD
      have hmin : min ((Fintype.card (Fin d) : ℝ)) (Fintype.card (Option (Fin d))) = d := by
        simp
      rw [hmin]
      exact mul_le_mul_of_nonneg_right (by linarith) hlogd
    have hup : Qexp (erasure d p h0 h1) ≤ (((1 - 2 * p) * Real.logb 2 d : ℝ) : EReal) :=
      h8.trans (EReal.coe_le_coe_iff.mpr hU)
    have hlow : (((1 - 2 * p) * Real.logb 2 d : ℝ) : EReal) ≤ Qexp (erasure d p h0 h1) := by
      rw [h4.2.1, h4.2.2.1, h4.2.2.2]
      exact hQ1
    have hE : Qexp (erasure d p h0 h1) = (((1 - 2 * p) * Real.logb 2 d : ℝ) : EReal) :=
      le_antisymm hup hlow
    refine ⟨hE, ?_⟩
    rw [← h4.2.2.1, ← h4.2.1, hE]
  · push_neg at hp
    rw [max_eq_right (by linarith), zero_mul]
    have hq := (theorem_1 (erasure d p h0 h1) (erasure_ad p h0 h1 hp)).2
    refine ⟨by rw [hq]; rfl, ?_⟩
    apply le_antisymm
    · have := h14.1.trans h14.2
      rw [hq] at this
      exact this
    · exact Qcap_nonneg _

end C6R
end SharpQCap

open SharpQCap

/-- **Corollary 6** (erasure channel): exponential strong converse at the capacity
`max{1 − 2p, 0} log d` for every `p ∈ [0, 1]` and every dimension `d ≥ 1`. -/
theorem solution (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Qexp (erasure d p h0 h1) = ((max (1 - 2 * p) 0 * Real.logb 2 d : ℝ) : EReal) ∧
      Qcap (erasure d p h0 h1) = ((max (1 - 2 * p) 0 * Real.logb 2 d : ℝ) : EReal) :=
  C6R.main d hd p h0 h1
