-- Prove2me | solution 1 for PDPCPolar.eq_38_heralded_average
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:17:53.327487+00:00
-- url     : https://prove2.me/submissions/e6daf41c-23e9-46ca-b99c-538a95851dd1

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_dc.hex_19.Def_PDPCPolar_CQ

open Matrix
open scoped ComplexOrder Kronecker

open PDPCPolar
namespace E38Aux

section gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma msqrt_sa (A : Matrix ι ι ℂ) : IsSelfAdjoint (msqrt A) := cfc_predicate _ _

lemma msqrt_ct (A : Matrix ι ι ℂ) : (msqrt A)ᴴ = msqrt A := (msqrt_sa A).star_eq

lemma spec_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∀ x ∈ spectrum ℝ A, 0 ≤ x := by
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma msqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : msqrt A * msqrt A = A := by
  unfold msqrt
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  have hsa : IsSelfAdjoint A := hA.isHermitian
  conv_rhs => rw [← cfc_id' ℝ A hsa]
  apply cfc_congr
  intro x hx
  exact Real.mul_self_sqrt (spec_nonneg hA x hx)

/-- uniqueness of the positive square root -/
lemma msqrt_unique {A B : Matrix ι ι ℂ} (hB : B.PosSemidef) (hBA : B * B = A) : msqrt A = B := by
  subst hBA
  unfold msqrt
  have hsa : IsSelfAdjoint B := hB.isHermitian
  have h1 : B * B = cfc (fun x : ℝ => x * x) B := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) B, cfc_id' ℝ B hsa]
  rw [h1, ← cfc_comp Real.sqrt (fun x : ℝ => x * x) B]
  conv_rhs => rw [← cfc_id' ℝ B hsa]
  apply cfc_congr
  intro x hx
  simp only [Function.comp]
  exact Real.sqrt_mul_self (spec_nonneg hB x hx)

lemma trace_mul_psd_nonneg {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  have h1 : P * Q = msqrt P * (msqrt P * Q) := by rw [← mul_assoc, msqrt_mul_self hP]
  rw [h1, Matrix.trace_mul_comm]
  have hpsd : (msqrt P * Q * msqrt P).PosSemidef := by
    have := hQ.mul_mul_conjTranspose_same (msqrt P)
    rwa [msqrt_ct] at this
  have := hpsd.trace_nonneg
  have h2 := (Complex.le_def.mp this).1
  simpa using h2

end gen

lemma kron_psd {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  have hA' : msqrt A * msqrt A = A := msqrt_mul_self hA
  have hB' : msqrt B * msqrt B = B := msqrt_mul_self hB
  have : A ⊗ₖ B = (msqrt A ⊗ₖ msqrt B)ᴴ * (msqrt A ⊗ₖ msqrt B) := by
    rw [Matrix.conjTranspose_kronecker, msqrt_ct, msqrt_ct, ← Matrix.mul_kronecker_mul, hA', hB']
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

section herald

variable {d : ℕ} {η : Type} [Fintype η] [DecidableEq η]

def blk (h : η) (X : Matrix (ZMod d × η) (ZMod d × η) ℂ) : Matrix (ZMod d) (ZMod d) ℂ :=
  fun a b => X (a, h) (b, h)

lemma E_apply (h a b : η) :
    pureDens (Pi.single h (1 : ℂ)) a b = if a = h ∧ b = h then 1 else 0 := by
  simp only [pureDens, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
  by_cases ha : a = h <;> by_cases hb : b = h <;> simp [ha, hb]

variable [Fact d.Prime]

lemma trace_kron_E (X : Matrix (ZMod d × η) (ZMod d × η) ℂ) (A : Matrix (ZMod d) (ZMod d) ℂ)
    (h : η) : (X * (A ⊗ₖ pureDens (Pi.single h (1 : ℂ)))).trace = (blk h X * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply, E_apply, blk]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single h]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single h]
    · apply Finset.sum_congr rfl
      intro b _
      simp
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro b _
      simp [hy]
    · intro hh; exact absurd (Finset.mem_univ h) hh
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro j _
    simp [hx]
  · intro hh; exact absurd (Finset.mem_univ h) hh

lemma blk_sub_one (h : η) (X : Matrix (ZMod d × η) (ZMod d × η) ℂ) :
    blk h (1 - X) = 1 - blk h X := by
  ext a b
  simp [blk, Matrix.one_apply, Matrix.sub_apply]

end herald

section perrs

variable {d : ℕ} [Fact d.Prime] {η : Type} [Fintype η] [DecidableEq η]

lemma pd_psd {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) : (pureDens v).PosSemidef := by
  have : pureDens v = (Matrix.replicateRow Unit (star v))ᴴ * Matrix.replicateRow Unit (star v) := by
    ext i j
    simp [pureDens, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma value_eq (q : η → ℝ) (θ : η → ZMod d → ℂ)
    (M : ZMod d → Matrix (ZMod d × η) (ZMod d × η) ℂ) :
    ∑ u, (((1 - M u) * cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ) u).trace).re =
      ∑ h, q h * ∑ u, (((1 - blk h (M u)) *
        cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h)) u).trace).re := by
  simp only [cqBranches, heralded, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum, trace_kron_E, blk_sub_one, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro h _
  apply Finset.sum_congr rfl; intro u _
  ring

lemma povm_compl_psd {ι : Type} [Fintype ι] [DecidableEq ι] {N : ZMod d → Matrix ι ι ℂ}
    (hN : IsPOVM N) (u : ZMod d) : (1 - N u).PosSemidef := by
  have h1 : 1 - N u = ∑ u' ∈ Finset.univ.erase u, N u' := by
    rw [← hN.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    abel
  rw [h1]
  exact Matrix.posSemidef_sum _ (fun u' _ => hN.1 u')

lemma value_h_nonneg (θ : ZMod d → ℂ) (N : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (hN : IsPOVM N) :
    0 ≤ ∑ u, (((1 - N u) * cqBranches (fun _ => 1 / (d : ℝ)) (pscState θ) u).trace).re := by
  apply Finset.sum_nonneg
  intro u _
  apply trace_mul_psd_nonneg (povm_compl_psd hN u)
  simp only [cqBranches, pscState]
  exact (pd_psd _).smul (by positivity)

lemma blk_povm (h : η) {M : ZMod d → Matrix (ZMod d × η) (ZMod d × η) ℂ} (hM : IsPOVM M) :
    IsPOVM (fun u => blk h (M u)) := by
  refine ⟨fun u => ?_, ?_⟩
  · have := (hM.1 u).submatrix (fun a : ZMod d => (a, h))
    exact this
  · ext a b
    have := congrFun (congrFun hM.2 (a, h)) (b, h)
    simp only [Matrix.sum_apply] at this
    simp only [Matrix.sum_apply, blk, this, Matrix.one_apply, Prod.mk.injEq, and_true]

lemma povm_nonempty {ι : Type} [Fintype ι] [DecidableEq ι] :
    Nonempty {M : ZMod d → Matrix ι ι ℂ // IsPOVM M} := by
  refine ⟨⟨fun u => if u = 0 then 1 else 0, fun u => ?_, ?_⟩⟩
  · by_cases hu : u = 0
    · simp only [hu, if_true]; exact Matrix.PosSemidef.one
    · simp only [hu, if_false]; exact Matrix.PosSemidef.zero
  · simp [Finset.sum_ite_eq']

lemma perr_eq (q : η → ℝ) (hq : IsProbVec q) (θ : η → ZMod d → ℂ) :
    perr (cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ)) =
      ∑ h, q h * perr (cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h))) := by
  have := povm_nonempty (d := d) (ι := ZMod d × η)
  have := povm_nonempty (d := d) (ι := ZMod d)
  have hbdd : ∀ h, BddBelow (Set.range fun N : {N : ZMod d → Matrix (ZMod d) (ZMod d) ℂ // IsPOVM N} =>
      ∑ u, (((1 - N.1 u) * cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h)) u).trace).re) := by
    intro h
    exact ⟨0, by rintro _ ⟨N, rfl⟩; exact value_h_nonneg _ N.1 N.2⟩
  have hbddJ : BddBelow (Set.range fun M : {M : ZMod d → Matrix (ZMod d × η) (ZMod d × η) ℂ // IsPOVM M} =>
      ∑ u, (((1 - M.1 u) * cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ) u).trace).re) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨M, rfl⟩
    simp only
    rw [value_eq]
    exact Finset.sum_nonneg (fun h _ => mul_nonneg (hq.1 h) (value_h_nonneg _ _ (blk_povm h M.2)))
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hex : ∀ h, ∃ N : {N : ZMod d → Matrix (ZMod d) (ZMod d) ℂ // IsPOVM N},
        ∑ u, (((1 - N.1 u) * cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h)) u).trace).re <
          perr (cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h))) + ε := by
      intro h
      exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)
    choose N hN using hex
    set M : ZMod d → Matrix (ZMod d × η) (ZMod d × η) ℂ :=
      fun u => ∑ h, (N h).1 u ⊗ₖ pureDens (Pi.single h (1 : ℂ)) with hM
    have hblk : ∀ h u, blk h (M u) = (N h).1 u := by
      intro h u; ext a b
      simp only [blk, hM, Matrix.sum_apply, Matrix.kroneckerMap_apply, E_apply]
      rw [Finset.sum_eq_single h]
      · simp
      · intro h' _ hh'; simp [Ne.symm hh']
      · intro hh; exact absurd (Finset.mem_univ h) hh
    have hMpovm : IsPOVM M := by
      refine ⟨fun u => ?_, ?_⟩
      · exact Matrix.posSemidef_sum _ (fun h _ => kron_psd ((N h).2.1 u) (pd_psd _))
      · ext ⟨a, x⟩ ⟨b, y⟩
        simp only [hM, Matrix.sum_apply, Matrix.kroneckerMap_apply, E_apply]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single x]
        · have := congrFun (congrFun (N x).2.2 a) b
          simp only [Matrix.sum_apply] at this
          by_cases hxy : x = y
          · subst hxy
            simp only [and_self, if_true, mul_one]
            rw [this]
            simp [Matrix.one_apply]
          · have hyx : ¬ y = x := fun e => hxy e.symm
            simp [hxy, hyx, Matrix.one_apply]
        · intro h' _ hh'; simp [Ne.symm hh']
        · intro hh; exact absurd (Finset.mem_univ x) hh
    calc perr (cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ))
        ≤ ∑ u, (((1 - M u) * cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ) u).trace).re :=
          ciInf_le hbddJ ⟨M, hMpovm⟩
      _ = ∑ h, q h * ∑ u, (((1 - (N h).1 u) *
            cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h)) u).trace).re := by
          rw [value_eq]; simp only [hblk]
      _ ≤ ∑ h, q h * (perr (cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h))) + ε) := by
          apply Finset.sum_le_sum; intro h _
          exact mul_le_mul_of_nonneg_left (hN h).le (hq.1 h)
      _ = ∑ h, q h * perr (cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h))) + ε := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq.2, one_mul]
  · apply le_ciInf
    intro M
    rw [value_eq]
    apply Finset.sum_le_sum
    intro h _
    exact mul_le_mul_of_nonneg_left (ciInf_le (hbdd h) ⟨_, blk_povm h M.2⟩) (hq.1 h)

end perrs

section fid

variable {d : ℕ} [Fact d.Prime] {η : Type} [Fintype η] [DecidableEq η]

/-- the herald projector -/
abbrev Eh (h : η) : Matrix η η ℂ := pureDens (Pi.single h (1 : ℂ))

lemma E_mul (h h' : η) : Eh h * Eh h' = if h = h' then Eh h else 0 := by
  ext a b
  simp only [Eh, Matrix.mul_apply, E_apply]
  by_cases hh : h = h'
  · subst hh
    rw [if_pos rfl, Finset.sum_eq_single h]
    · simp only [E_apply]
      by_cases ha : a = h <;> by_cases hb : b = h <;> simp [ha, hb]
    · intro c _ hc; simp [hc]
    · intro hn; exact absurd (Finset.mem_univ h) hn
  · rw [if_neg hh]
    simp only [Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c = h
    · subst hc; simp [hh]
    · simp [hc]

lemma E_ct (h : η) : (Eh h)ᴴ = Eh h := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Eh, E_apply]
  by_cases ha : a = h <;> by_cases hb : b = h <;> simp [ha, hb]

lemma E_trace (h : η) : (Eh h).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Eh, E_apply]
  rw [Finset.sum_eq_single h]
  · simp
  · intro c _ hc; simp [hc]
  · intro hn; exact absurd (Finset.mem_univ h) hn

lemma block_mul (A B : η → Matrix (ZMod d) (ZMod d) ℂ) :
    (∑ h, A h ⊗ₖ Eh h) * (∑ h, B h ⊗ₖ Eh h) = ∑ h, (A h * B h) ⊗ₖ Eh h := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]
  simp only [← Matrix.mul_kronecker_mul, E_mul]
  rw [Finset.sum_eq_single h]
  · simp
  · intro h' _ hh'; simp [Ne.symm hh']
  · intro hn; exact absurd (Finset.mem_univ h) hn

lemma block_ct (A : η → Matrix (ZMod d) (ZMod d) ℂ) :
    (∑ h, A h ⊗ₖ Eh h)ᴴ = ∑ h, (A h)ᴴ ⊗ₖ Eh h := by
  rw [Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_kronecker, E_ct]

lemma block_psd (A : η → Matrix (ZMod d) (ZMod d) ℂ) (hA : ∀ h, (A h).PosSemidef) :
    (∑ h, A h ⊗ₖ Eh h).PosSemidef :=
  Matrix.posSemidef_sum _ (fun h _ => kron_psd (hA h) (pd_psd _))

lemma block_trace (A : η → Matrix (ZMod d) (ZMod d) ℂ) :
    (∑ h, A h ⊗ₖ Eh h).trace = ∑ h, (A h).trace := by
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_kronecker, E_trace, mul_one]

lemma block_msqrt (A S : η → Matrix (ZMod d) (ZMod d) ℂ) (hS : ∀ h, (S h).PosSemidef)
    (hSA : ∀ h, S h * S h = A h) : msqrt (∑ h, A h ⊗ₖ Eh h) = ∑ h, S h ⊗ₖ Eh h := by
  apply msqrt_unique (block_psd S hS)
  rw [block_mul]
  simp only [hSA]

end fid

section rank1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma r1_mul (v w x y : ι → ℂ) :
    vecMulVec v (star w) * vecMulVec x (star y) = (star w ⬝ᵥ x) • vecMulVec v (star y) := by
  rw [Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma r1_ct (v w : ι → ℂ) : (vecMulVec v (star w))ᴴ = vecMulVec w (star v) := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]

lemma pd_mul_self {v : ι → ℂ} (hv : IsUnitVec v) : pureDens v * pureDens v = pureDens v := by
  unfold pureDens
  rw [r1_mul]
  have : star v ⬝ᵥ v = 1 := hv
  rw [this, one_smul]

lemma pd_trace {v : ι → ℂ} (hv : IsUnitVec v) : (pureDens v).trace = 1 := by
  unfold pureDens
  rw [Matrix.trace_vecMulVec]
  have : star v ⬝ᵥ v = 1 := hv
  rw [dotProduct_comm]
  exact this

lemma msqrt_smul_pd {v : ι → ℂ} (hv : IsUnitVec v) (c : ℝ) (hc : 0 ≤ c) :
    msqrt ((c : ℂ) • pureDens v) = (Real.sqrt c : ℂ) • pureDens v := by
  apply msqrt_unique
  · exact (pd_psd v).smul (by exact_mod_cast Real.sqrt_nonneg c)
  · rw [smul_mul_smul_comm, pd_mul_self hv, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

lemma trNorm_r1 {v w : ι → ℂ} (hv : IsUnitVec v) (hw : IsUnitVec w) (z : ℂ) :
    trNorm (z • vecMulVec v (star w)) = ‖z‖ := by
  unfold trNorm
  have h1 : (z • vecMulVec v (star w))ᴴ * (z • vecMulVec v (star w)) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) • pureDens w := by
    rw [Matrix.conjTranspose_smul, r1_ct, smul_mul_smul_comm, r1_mul]
    have : star v ⬝ᵥ v = 1 := hv
    rw [this, one_smul]
    congr 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [h1, msqrt_smul_pd hw _ (by positivity), Real.sqrt_sq (norm_nonneg z), Matrix.trace_smul,
    pd_trace hw]
  simp

end rank1

section fid2

variable {d : ℕ} [Fact d.Prime] {η : Type} [Fintype η] [DecidableEq η]

lemma r1_gram {v w : ZMod d → ℂ} (hv : IsUnitVec v) (z : ℂ) :
    (z • vecMulVec v (star w))ᴴ * (z • vecMulVec v (star w)) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) • pureDens w := by
  rw [Matrix.conjTranspose_smul, r1_ct, smul_mul_smul_comm, r1_mul]
  have : star v ⬝ᵥ v = 1 := hv
  rw [this, one_smul]
  congr 1
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

lemma trNorm_block (z : η → ℂ) (v w : η → ZMod d → ℂ) (hv : ∀ h, IsUnitVec (v h))
    (hw : ∀ h, IsUnitVec (w h)) :
    trNorm (∑ h, (z h • vecMulVec (v h) (star (w h))) ⊗ₖ Eh h) = ∑ h, ‖z h‖ := by
  unfold trNorm
  rw [block_ct, block_mul]
  simp only [r1_gram (hv _)]
  rw [block_msqrt _ (fun h => ((‖z h‖ : ℝ) : ℂ) • pureDens (w h))
    (fun h => (pd_psd _).smul (by exact_mod_cast norm_nonneg (z h)))
    (fun h => by rw [smul_mul_smul_comm, pd_mul_self (hw h), ← Complex.ofReal_mul, sq])]
  rw [block_trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Matrix.trace_smul, pd_trace (hw h)]
  simp

end fid2

section om

variable {d : ℕ} [hd : Fact d.Prime]

lemma prim : IsPrimitiveRoot (omega d) d := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp d hd.out.ne_zero

lemma omega_pow_mod (n : ℕ) : omega d ^ (n % d) = omega d ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n d]
  rw [pow_add, pow_mul, prim.pow_eq_one, one_pow, mul_one]

lemma omegaPow_add (x y : ZMod d) : omegaPow (x + y) = omegaPow x * omegaPow y := by
  have : NeZero d := ⟨hd.out.ne_zero⟩
  unfold omegaPow
  rw [ZMod.val_add, omega_pow_mod, pow_add]

lemma omegaPow_zero : omegaPow (0 : ZMod d) = 1 := by
  unfold omegaPow; simp

lemma omegaPow_neg (x : ZMod d) : omegaPow (-x) * omegaPow x = 1 := by
  rw [← omegaPow_add, neg_add_cancel, omegaPow_zero]

lemma omegaPow_norm (x : ZMod d) : ‖omegaPow x‖ = 1 := by
  unfold omegaPow
  rw [norm_pow, prim.norm'_eq_one hd.out.ne_zero, one_pow]

lemma omegaPow_star (x : ZMod d) : star (omegaPow x) = omegaPow (-x) := by
  have h1 := omegaPow_neg x
  have h2 : star (omegaPow x) * omegaPow x = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    have := omegaPow_norm x
    rw [Complex.normSq_eq_norm_sq, this]; simp
  have hne : omegaPow x ≠ 0 := by
    intro h; have := omegaPow_norm x; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hne (h2.trans h1.symm)


lemma psi_unit {θ : ZMod d → ℂ} (hθ : IsUnitVec θ) (u : ZMod d) : IsUnitVec (zPow u *ᵥ θ) := by
  unfold IsUnitVec at hθ ⊢
  rw [← hθ]
  simp only [zPow, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, star_mul']
  apply Finset.sum_congr rfl
  intro k _
  have h1 : star (omegaPow (u * k)) * omegaPow (u * k) = 1 := by
    rw [omegaPow_star, omegaPow_neg]
  calc star (omegaPow (u * k)) * star (θ k) * (omegaPow (u * k) * θ k)
      = (star (omegaPow (u * k)) * omegaPow (u * k)) * (star (θ k) * θ k) := by ring
    _ = star (θ k) * θ k := by rw [h1, one_mul]

end om

section fid3

variable {d : ℕ} [Fact d.Prime] {η : Type} [Fintype η] [DecidableEq η]

lemma rootFid_single (θ : ZMod d → ℂ) (hθ : IsUnitVec θ) (u u' : ZMod d) :
    rootFid (cqBranches (fun _ => 1 / (d : ℝ)) (pscState θ) u)
        (cqBranches (fun _ => 1 / (d : ℝ)) (pscState θ) u') =
      (1 / (d : ℝ)) * ‖star (zPow u *ᵥ θ) ⬝ᵥ (zPow u' *ᵥ θ)‖ := by
  unfold rootFid
  simp only [cqBranches, pscState]
  rw [msqrt_smul_pd (psi_unit hθ u) _ (by positivity),
    msqrt_smul_pd (psi_unit hθ u') _ (by positivity), smul_mul_smul_comm]
  unfold pureDens
  rw [r1_mul, smul_smul, trNorm_r1 (psi_unit hθ u) (psi_unit hθ u'), norm_mul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma heralded_eq (q : η → ℝ) (θ : η → ZMod d → ℂ) (u : ZMod d) :
    cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ) u =
      ∑ h, ((((1 / (d : ℝ)) * q h : ℝ) : ℂ) • pscState (θ h) u) ⊗ₖ Eh h := by
  simp only [cqBranches, heralded, Finset.smul_sum, smul_smul, Matrix.smul_kronecker]
  apply Finset.sum_congr rfl
  intro h _
  push_cast
  rfl

lemma rootFid_heralded (q : η → ℝ) (hq : IsProbVec q) (θ : η → ZMod d → ℂ)
    (hθ : ∀ h, IsUnitVec (θ h)) (u u' : ZMod d) :
    rootFid (cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ) u)
        (cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ) u') =
      ∑ h, ((1 / (d : ℝ)) * q h) * ‖star (zPow u *ᵥ θ h) ⬝ᵥ (zPow u' *ᵥ θ h)‖ := by
  have ha : ∀ h, 0 ≤ (1 / (d : ℝ)) * q h := fun h => mul_nonneg (by positivity) (hq.1 h)
  have hsq : ∀ (w : ZMod d) , msqrt (cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ) w) =
      ∑ h, (((Real.sqrt ((1 / (d : ℝ)) * q h) : ℝ) : ℂ) • pscState (θ h) w) ⊗ₖ Eh h := by
    intro w
    rw [heralded_eq]
    apply block_msqrt
    · intro h
      exact (pd_psd _).smul (by exact_mod_cast Real.sqrt_nonneg _)
    · intro h
      rw [smul_mul_smul_comm]
      unfold pscState
      rw [pd_mul_self (psi_unit (hθ h) w), ← Complex.ofReal_mul, Real.mul_self_sqrt (ha h)]
  unfold rootFid
  rw [hsq, hsq, block_mul]
  have e : ∀ h, ((((Real.sqrt ((1 / (d : ℝ)) * q h) : ℝ) : ℂ) • pscState (θ h) u) *
      (((Real.sqrt ((1 / (d : ℝ)) * q h) : ℝ) : ℂ) • pscState (θ h) u')) =
      ((((1 / (d : ℝ)) * q h : ℝ) : ℂ) * (star (zPow u *ᵥ θ h) ⬝ᵥ (zPow u' *ᵥ θ h))) •
        vecMulVec (zPow u *ᵥ θ h) (star (zPow u' *ᵥ θ h)) := by
    intro h
    rw [smul_mul_smul_comm]
    unfold pscState pureDens
    rw [r1_mul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (ha h)]
  simp only [e]
  rw [trNorm_block _ _ _ (fun h => psi_unit (hθ h) u) (fun h => psi_unit (hθ h) u')]
  apply Finset.sum_congr rfl
  intro h _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha h)]

end fid3

end E38Aux

/-- arXiv:2610.03674v1, Eq. (38), p. 10.
Let `W` be a heralded mixture of symmetric `d`-ary PSCs with uniform input distribution:
`W(u) = ∑_h q_h W_h(u) ⊗ |h⟩⟨h|` with each `W_h : u ↦ |ψ^h_u⟩⟨ψ^h_u|`, `ψ^h_u = Z^u θ_h`, a
symmetric `d`-ary PSC (`θ_h` unit vectors, `q` a probability vector on the finite herald set).
Then `P_err(W) = ∑_h q_h P_err(W_h)` and `F(W) = ∑_h q_h F(W_h)` (every `W_h` with uniform input). -/
theorem solution (d : ℕ) [Fact d.Prime] {η : Type} [Fintype η] [DecidableEq η]
    (q : η → ℝ) (hq : IsProbVec q) (θ : η → ZMod d → ℂ) (hθ : ∀ h, IsUnitVec (θ h)) :
    perr (cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ)) =
        ∑ h, q h * perr (cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h))) ∧
      pairFid (cqBranches (fun _ => 1 / (d : ℝ)) (heralded q θ)) =
        ∑ h, q h * pairFid (cqBranches (fun _ => 1 / (d : ℝ)) (pscState (θ h))) := by
  refine ⟨E38Aux.perr_eq q hq θ, ?_⟩
  unfold pairFid
  simp only [E38Aux.rootFid_heralded q hq θ hθ, E38Aux.rootFid_single (θ _) (hθ _)]
  simp only [Finset.mul_sum]
  have hc : ∀ u : ZMod d, ∑ u' ∈ Finset.univ.erase u, ∑ h, 1 / ((d : ℝ) - 1) *
      (1 / (d : ℝ) * q h * ‖star (zPow u *ᵥ θ h) ⬝ᵥ (zPow u' *ᵥ θ h)‖) =
      ∑ h, ∑ u' ∈ Finset.univ.erase u, 1 / ((d : ℝ) - 1) *
      (1 / (d : ℝ) * q h * ‖star (zPow u *ᵥ θ h) ⬝ᵥ (zPow u' *ᵥ θ h)‖) := fun u => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun u _ => hc u), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro h _
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro u' _
  ring
