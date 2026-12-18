-- Prove2me | solution 1 for DimFreeShadow.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:37:30.469377+00:00
-- url     : https://prove2.me/submissions/bf557513-2c08-4c64-9bc1-f6c06b6a1489

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_76.hex_65.Def_DimFreeShadow_IsShadowStrategy
import Definitions.hex_dc.hex_6f.Def_DimFreeShadow_gridValue
import Definitions.hex_b9.hex_63.Def_DimFreeShadow_traceDistance
import Definitions.hex_f0.hex_d4.Def_PrettyGoodShadow_obs
import Theorems.hex_42.hex_db.Thm_CliffordCert_Optimal_Tools_hermitian_norm_facts
import Theorems.hex_e6.hex_9e.Thm_PosSemidefEntry_norm_sq_le_diag_mul_diag
import Theorems.hex_27.hex_22.Thm_DimFreeShadow_lemma_5_1
import Theorems.hex_5a.hex_2c.Thm_DimFreeShadow_Supplement_theorem_5_4
import Theorems.hex_48.hex_9d.Thm_PrettyGoodShadow_theorem_4_2
import Definitions.hex_21.hex_2b.Def_DimFreeShadow_outputKernel
import Definitions.hex_b5.hex_a7.Def_DimFreeShadow_recoveryEffect
import Theorems.hex_6a.hex_b9.Thm_DimFreeShadow_lemma_4_3
import Theorems.hex_ba.hex_f4.Thm_DimFreeShadow_lemma_4_1
import Theorems.hex_73.hex_5c.Thm_DimFreeShadow_lemma_5_3
import Theorems.hex_71.hex_58.Thm_DimFreeShadow_lemma_b_1

set_option autoImplicit false
set_option linter.unusedSectionVars false

open DimFreeShadow Matrix
open ShadowTomography.UpperBound (tensorPow)
open scoped MatrixOrder ComplexOrder

namespace W46

section effect

open scoped Matrix.Norms.L2Operator in
theorem effect_norm_le_one {n : Type} [Fintype n] [DecidableEq n] (E : Matrix n n ℂ)
    (hE : QAlgorithms.IsEffect E) : ‖E‖ ≤ 1 := by
  have h0 : 0 ≤ E := Matrix.nonneg_iff_posSemidef.mpr hE.1
  have h1 : E ≤ 1 := Matrix.le_iff.mpr hE.2
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg E h0).2 h1

end effect

/-! ### Tensor powers -/

section tensor

variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

def tprod (A : Fin T → Matrix d d ℂ) : Matrix (Fin T → d) (Fin T → d) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tprod_mul (A B : Fin T → Matrix d d ℂ) :
    tprod A * tprod B = tprod (fun i => A i * B i) := by
  ext x z
  simp only [tprod, mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : d) => A i (x i) b * B i b (z i))]

theorem tprod_conjTranspose (A : Fin T → Matrix d d ℂ) :
    (tprod A)ᴴ = tprod (fun i => (A i)ᴴ) := by
  ext x y
  simp [tprod, conjTranspose_apply, star_prod]

theorem tprod_posSemidef (A : Fin T → Matrix d d ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (tprod A).PosSemidef := by
  have hB : ∀ i, ∃ B : Matrix d d ℂ, A i = Bᴴ * B := fun i => by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨B, hB⟩
  choose B hB using hB
  have : tprod A = (tprod B)ᴴ * tprod B := by
    rw [tprod_conjTranspose, tprod_mul]
    congr 1
    funext i
    exact hB i
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_tprod (A : Fin T → Matrix d d ℂ) : (tprod A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, tprod]
  exact (Fintype.prod_sum (fun i (a : d) => A i a a)).symm

theorem tensorPow_eq_tprod (ρ : Matrix d d ℂ) : tensorPow ρ T = tprod (fun _ => ρ) := rfl

theorem trace_mul_posSemidef_nonneg {m : Type} [Fintype m] [DecidableEq m]
    (M P : Matrix m m ℂ) (hM : M.PosSemidef) (hP : P.PosSemidef) : 0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem prob_nonneg (ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (N : Matrix (Fin T → d) (Fin T → d) ℂ) (hN : N.PosSemidef) :
    0 ≤ (N * tensorPow ρ T).trace.re := by
  have h := trace_mul_posSemidef_nonneg N (tensorPow ρ T) hN (tprod_posSemidef _ (fun _ => hρ.1))
  exact (Complex.nonneg_iff.mp h).1

theorem trace_tensorPow (ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (tensorPow ρ T).trace = 1 := by
  rw [tensorPow_eq_tprod, trace_tprod]
  simp [hρ.2]

/-- The outcome probabilities of a POVM sum to one. -/
theorem sum_prob_eq_one {Z : Type} [Fintype Z] (ρ : Matrix d d ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (N : Z → Matrix (Fin T → d) (Fin T → d) ℂ)
    (hN : QAlgorithms.IsPOVM N) : ∑ z, (N z * tensorPow ρ T).trace.re = 1 := by
  have h1 : ∑ z, (N z * tensorPow ρ T).trace = ((∑ z, N z) * tensorPow ρ T).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
  rw [← Complex.re_sum, h1, hN.2, Matrix.one_mul, trace_tensorPow ρ hρ]
  simp

end tensor

/-! ### Rounding to the grid -/

section grid

theorem gridSize_pos (ϵ : ℝ) (hϵ : 0 < ϵ) : (0 : ℝ) < (gridSize ϵ : ℝ) := by
  unfold gridSize
  exact_mod_cast Nat.ceil_pos.mpr (by positivity)

theorem inv_gridSize_le (ϵ : ℝ) (hϵ : 0 < ϵ) : 1 / (gridSize ϵ : ℝ) ≤ ϵ / 2 := by
  have hK := gridSize_pos ϵ hϵ
  have h2 : 2 / ϵ ≤ (gridSize ϵ : ℝ) := by unfold gridSize; exact Nat.le_ceil _
  rw [div_le_iff₀ hK]
  have : 2 ≤ ϵ * (gridSize ϵ : ℝ) := by
    rw [div_le_iff₀ hϵ] at h2; linarith
  linarith

/-- Rounding a real number down to the grid `{k / K}` and clamping into `[0, 1]`. -/
noncomputable def rnd (ϵ : ℝ) (u : ℝ) : Fin (gridSize ϵ + 1) :=
  ⟨min (gridSize ϵ) ⌊u * (gridSize ϵ : ℝ)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem rnd_spec (ϵ : ℝ) (hϵ : 0 < ϵ) (u t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |((rnd ϵ u : ℕ) : ℝ) / (gridSize ϵ : ℝ) - t| ≤ |u - t| + 1 / (gridSize ϵ : ℝ) := by
  have hK := gridSize_pos ϵ hϵ
  set K := gridSize ϵ with hKdef
  have hval : ((rnd ϵ u : ℕ) : ℝ) = ((min K ⌊u * (K : ℝ)⌋₊ : ℕ) : ℝ) := rfl
  rw [hval]
  have hinv : 0 < 1 / (K : ℝ) := by positivity
  rcases le_or_gt u 0 with hu | hu
  · have hfl : ⌊u * (K : ℝ)⌋₊ = 0 := Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hu hK.le)
    rw [hfl]
    simp only [Nat.zero_le, min_eq_right, Nat.cast_zero, zero_div, zero_sub, abs_neg]
    rw [abs_of_nonneg ht0, abs_of_nonpos (by linarith)]
    linarith
  rcases le_or_gt 1 u with hu1 | hu1
  · have hfl : K ≤ ⌊u * (K : ℝ)⌋₊ := by
      apply Nat.le_floor
      nlinarith
    rw [min_eq_left hfl, div_self hK.ne']
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have hle : (⌊u * (K : ℝ)⌋₊ : ℝ) ≤ u * K := Nat.floor_le (by positivity)
    have hlt : u * K < (⌊u * (K : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl : ⌊u * (K : ℝ)⌋₊ ≤ K := by
      have : (⌊u * (K : ℝ)⌋₊ : ℝ) ≤ K := by nlinarith
      exact_mod_cast this
    rw [min_eq_right hfl]
    have h1 : (⌊u * (K : ℝ)⌋₊ : ℝ) / K ≤ u := by rw [div_le_iff₀ hK]; linarith
    have h2 : u - 1 / K < (⌊u * (K : ℝ)⌋₊ : ℝ) / K := by
      have e : u - 1 / (K : ℝ) = (u * K - 1) / K := by field_simp
      rw [e, div_lt_div_iff_of_pos_right hK]; linarith
    have := abs_sub_le ((⌊u * (K : ℝ)⌋₊ : ℝ) / K) u t
    have h3 : |(⌊u * (K : ℝ)⌋₊ : ℝ) / K - u| ≤ 1 / K := by
      rw [abs_le]; constructor <;> linarith
    linarith

/-- Rounding a vector to a grid point. -/
noncomputable def rndGrid {M : ℕ} (ϵ : ℝ) (v : Fin M → ℝ) : Grid M ϵ := fun j => rnd ϵ (v j)

theorem rndGrid_spec {M : ℕ} (ϵ : ℝ) (hϵ : 0 < ϵ) (v : Fin M → ℝ) (j : Fin M) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : |v j - t| ≤ ϵ / 2) :
    |gridValue (rndGrid ϵ v) j - t| ≤ ϵ := by
  have := rnd_spec ϵ hϵ (v j) t ht0 ht1
  have h2 := inv_gridSize_le ϵ hϵ
  unfold gridValue rndGrid
  linarith

theorem gridValue_mem {M : ℕ} {ϵ : ℝ} (hϵ : 0 < ϵ) (z : Grid M ϵ) (j : Fin M) :
    0 ≤ gridValue z j ∧ gridValue z j ≤ 1 := by
  have hK := gridSize_pos ϵ hϵ
  unfold gridValue
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hK]
  have := (z j).isLt
  exact_mod_cast Nat.lt_succ_iff.mp this

end grid

end W46

/-! ### Push-forward of a POVM along a map of outcomes -/

namespace W46

section push

variable {d : Type} [Fintype d] [DecidableEq d] {T : ℕ}

noncomputable def push {Z W : Type} [Fintype Z] [DecidableEq W] {m : Type}
    (N : Z → Matrix m m ℂ) (r : Z → W) : W → Matrix m m ℂ :=
  fun w => ∑ z ∈ Finset.univ.filter (fun z => r z = w), N z

theorem push_povm {Z W : Type} [Fintype Z] [Fintype W] [DecidableEq W] {m : Type} [Fintype m]
    [DecidableEq m] (N : Z → Matrix m m ℂ) (r : Z → W) (hN : QAlgorithms.IsPOVM N) :
    QAlgorithms.IsPOVM (push N r) := by
  refine ⟨fun w => ?_, ?_⟩
  · exact posSemidef_sum _ (fun z _ => hN.1 z)
  · unfold push
    rw [Finset.sum_fiberwise Finset.univ r N]
    exact hN.2

theorem effect_trace_mem (E σ : Matrix d d ℂ) (hE : QAlgorithms.IsEffect E)
    (hσ : WildeQIT.IsDensityOperator σ) : 0 ≤ (E * σ).trace.re ∧ (E * σ).trace.re ≤ 1 := by
  have h1 := trace_mul_posSemidef_nonneg E σ hE.1 hσ.1
  have h2 := trace_mul_posSemidef_nonneg (1 - E) σ hE.2 hσ.1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.2] at h2
  have h1' := (Complex.nonneg_iff.mp h1).1
  have h2' := (Complex.nonneg_iff.mp h2).1
  simp only [Complex.sub_re, Complex.one_re] at h2'
  exact ⟨h1', by linarith⟩

theorem push_failure {Z : Type} [Fintype Z] {M : ℕ} (E : Fin M → Matrix d d ℂ)
    (hE : ∀ j, QAlgorithms.IsEffect (E j)) (ϵ : ℝ) (hϵ : 0 < ϵ)
    (N : Z → Matrix (Fin T → d) (Fin T → d) ℂ) (hN : QAlgorithms.IsPOVM N) (g : Z → Fin M → ℝ)
    (σ : Matrix d d ℂ) (hσ : WildeQIT.IsDensityOperator σ)
    {_ : DecidablePred fun z => ∀ i, |g z i - PrettyGoodShadow.obs (E i) σ| ≤ ϵ / 2} :
    failureProb E (push N (fun z => rndGrid ϵ (g z))) gridValue ϵ σ ≤
      1 - ∑ z ∈ Finset.univ.filter (fun z => ∀ i, |g z i - PrettyGoodShadow.obs (E i) σ| ≤ ϵ / 2),
        (N z * tensorPow σ T).trace.re := by
  classical
  set f : Z → ℝ := fun z => (N z * tensorPow σ T).trace.re with hf
  have hf0 : ∀ z, 0 ≤ f z := fun z => prob_nonneg σ hσ (N z) (hN.1 z)
  have hf1 : ∑ z, f z = 1 := sum_prob_eq_one σ hσ N hN
  unfold failureProb
  set Wf := Finset.univ.filter
    (fun w : Grid M ϵ => ∃ j, ϵ < |gridValue w j - (Matrix.trace (E j * σ)).re|) with hWf
  set r : Z → Grid M ϵ := fun z => rndGrid ϵ (g z) with hr
  have hexp : ∀ w, (push N r w * tensorPow σ T).trace.re =
      ∑ z ∈ Finset.univ.filter (fun z => r z = w), f z := by
    intro w
    unfold push
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hsum : ∑ w ∈ Wf, (push N r w * tensorPow σ T).trace.re =
      ∑ z ∈ Finset.univ.filter (fun z => r z ∈ Wf), f z := by
    simp_rw [hexp, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_ite_eq]
  rw [hsum]
  set S := Finset.univ.filter
    (fun z => ∀ i, |g z i - PrettyGoodShadow.obs (E i) σ| ≤ ϵ / 2) with hS
  have hsub : Finset.univ.filter (fun z => r z ∈ Wf) ⊆ Finset.univ.filter (fun z => z ∉ S) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro hzS
    rw [hS, Finset.mem_filter] at hzS
    rw [hWf, Finset.mem_filter] at hz
    obtain ⟨j, hj⟩ := hz.2
    have ht := effect_trace_mem (E j) σ (hE j) hσ
    have := rndGrid_spec ϵ hϵ (g z) j _ ht.1 ht.2 (hzS.2 j)
    linarith
  have h1 : ∑ z ∈ Finset.univ.filter (fun z => r z ∈ Wf), f z ≤
      ∑ z ∈ Finset.univ.filter (fun z => z ∉ S), f z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hf0 z)
  have h2 : ∑ z ∈ Finset.univ.filter (fun z => z ∈ S), f z +
      ∑ z ∈ Finset.univ.filter (fun z => z ∉ S), f z = ∑ z, f z :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have h3 : ∑ z ∈ Finset.univ.filter (fun z => z ∈ S), f z = ∑ z ∈ S, f z := by
    congr 1
    ext z
    simp
  linarith

end push

/-! ### The convex compact set of grid POVMs -/

section povmset

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The real vector space carrying grid POVMs on `T` copies. -/
abbrev Vsp (M : ℕ) (ϵ : ℝ) (T : ℕ) (d : Type) : Type :=
  Grid M ϵ → (Fin T → d) → (Fin T → d) → ℂ

def toPOVM {M : ℕ} {ϵ : ℝ} {T : ℕ} (N : Vsp M ϵ T d) :
    Grid M ϵ → Matrix (Fin T → d) (Fin T → d) ℂ := fun w => Matrix.of (N w)

def Lset (M : ℕ) (ϵ : ℝ) (T : ℕ) (d : Type) [Fintype d] [DecidableEq d] : Set (Vsp M ϵ T d) :=
  {N | QAlgorithms.IsPOVM (toPOVM N)}

theorem Lset_nonempty (M : ℕ) (ϵ : ℝ) (T : ℕ) : (Lset M ϵ T d).Nonempty := by
  classical
  let w₀ : Grid M ϵ := fun _ => 0
  refine ⟨fun w => if w = w₀ then (1 : Matrix (Fin T → d) (Fin T → d) ℂ) else 0, ?_, ?_⟩
  · intro w
    unfold toPOVM
    by_cases hw : w = w₀
    · simp only [hw]; exact PosSemidef.one
    · simp only [hw]; exact PosSemidef.zero
  · show ∑ x, (if x = w₀ then (1 : Matrix (Fin T → d) (Fin T → d) ℂ) else 0) = 1
    rw [Finset.sum_ite_eq']
    simp

theorem Lset_convex (M : ℕ) (ϵ : ℝ) (T : ℕ) : Convex ℝ (Lset M ϵ T d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun w => ?_, ?_⟩
  · have e : toPOVM (a • x + b • y) w = (a : ℂ) • toPOVM x w + (b : ℂ) • toPOVM y w := by
      ext i j
      simp [toPOVM, Complex.real_smul]
    rw [e]
    exact ((hx.1 w).smul (by exact_mod_cast ha)).add ((hy.1 w).smul (by exact_mod_cast hb))
  · have e : ∀ w, toPOVM (a • x + b • y) w = (a : ℂ) • toPOVM x w + (b : ℂ) • toPOVM y w := by
      intro w
      ext i j
      simp [toPOVM, Complex.real_smul]
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hx.2, hy.2, ← add_smul]
    have : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [this, one_smul]

theorem posSemidef_isClosed {m : Type} [Fintype m] [DecidableEq m] :
    IsClosed {A : Matrix m m ℂ | A.PosSemidef} := by
  have e : {A : Matrix m m ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ x : m → ℂ, {A | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [posSemidef_iff_dotProduct_mulVec]
    rfl
  rw [e]
  refine IsClosed.inter (isClosed_eq continuous_id.matrix_conjTranspose continuous_id) ?_
  refine isClosed_iInter (fun x => ?_)
  exact isClosed_le continuous_const
    (Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const))

theorem povm_entry_le {M : ℕ} {ϵ : ℝ} {T : ℕ} (N : Vsp M ϵ T d) (hN : N ∈ Lset M ϵ T d)
    (w : Grid M ϵ) (x y : Fin T → d) : ‖N w x y‖ ≤ 1 := by
  have hdiag : ∀ x, (N w x x).re ≤ 1 := by
    intro x
    have hs : ∑ w', (toPOVM N w') x x = 1 := by
      have h := congrArg (fun A : Matrix (Fin T → d) (Fin T → d) ℂ => A x x) hN.2
      simp only [Matrix.sum_apply, Matrix.one_apply_eq] at h
      exact h
    have hs' : ∑ w', ((toPOVM N w') x x).re = 1 := by
      rw [← Complex.re_sum, hs, Complex.one_re]
    have hnn : ∀ w', 0 ≤ ((toPOVM N w') x x).re := fun w' =>
      (Complex.nonneg_iff.mp ((hN.1 w').diag_nonneg)).1
    have := Finset.single_le_sum (fun w' _ => hnn w') (Finset.mem_univ w)
    rw [hs'] at this
    exact this
  have hcs := PosSemidefEntry.norm_sq_le_diag_mul_diag (hN.1 w) x y
  have hx0 : 0 ≤ (N w x x).re := (Complex.nonneg_iff.mp ((hN.1 w).diag_nonneg (i := x))).1
  have hy0 : 0 ≤ (N w y y).re := (Complex.nonneg_iff.mp ((hN.1 w).diag_nonneg (i := y))).1
  have hprod : (N w x x).re * (N w y y).re ≤ 1 := by
    have := mul_le_mul (hdiag x) (hdiag y) hy0 zero_le_one
    linarith
  have hsq : ‖N w x y‖ ^ 2 ≤ 1 := le_trans hcs hprod
  nlinarith [norm_nonneg (N w x y)]

theorem Lset_isCompact (M : ℕ) (ϵ : ℝ) (T : ℕ) : IsCompact (Lset M ϵ T d) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have e : Lset M ϵ T d = (⋂ w, {N : Vsp M ϵ T d | (toPOVM N w).PosSemidef}) ∩
        {N | ∑ w, toPOVM N w = 1} := by
      ext N
      simp only [Lset, QAlgorithms.IsPOVM, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    have hc : ∀ w, Continuous (fun N : Vsp M ϵ T d => toPOVM N w) := fun w =>
      continuous_matrix (fun i j => (continuous_apply j).comp
        ((continuous_apply i).comp (continuous_apply w)))
    refine IsClosed.inter (isClosed_iInter (fun w => ?_)) ?_
    · exact posSemidef_isClosed.preimage (hc w)
    · exact isClosed_eq (continuous_finsetSum _ (fun w _ => hc w)) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun N hN => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun w => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun x => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun y => ?_)
    exact povm_entry_le N hN w x y

/-- A linear functional of a grid POVM. -/
theorem lin_cont {M : ℕ} {ϵ : ℝ} {T : ℕ} (S : Finset (Grid M ϵ))
    (P : Matrix (Fin T → d) (Fin T → d) ℂ) :
    Continuous (fun N : Vsp M ϵ T d => ∑ w ∈ S, (toPOVM N w * P).trace.re) := by
  refine continuous_finsetSum _ (fun w _ => ?_)
  simp only [toPOVM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Complex.re_sum]
  fun_prop

theorem lin_affine {M : ℕ} {ϵ : ℝ} {T : ℕ} (S : Finset (Grid M ϵ))
    (P : Matrix (Fin T → d) (Fin T → d) ℂ) (x y : Vsp M ϵ T d) (a b : ℝ) :
    ∑ w ∈ S, (toPOVM (a • x + b • y) w * P).trace.re =
      a * ∑ w ∈ S, (toPOVM x w * P).trace.re + b * ∑ w ∈ S, (toPOVM y w * P).trace.re := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have e : toPOVM (a • x + b • y) w = (a : ℂ) • toPOVM x w + (b : ℂ) • toPOVM y w := by
    ext i j
    simp [toPOVM, Complex.real_smul]
  rw [e, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

end povmset

/-! ### Finite trace-distance nets of states -/

section net

theorem density_entry_le {n : Type} [Fintype n] (ρ : Matrix n n ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (i j : n) : ‖ρ i j‖ ≤ 1 := by
  have hdiag : ∀ x, (ρ x x).re ≤ 1 := by
    intro x
    have hs' : ∑ x', (ρ x' x').re = 1 := by
      have := hρ.2
      rw [Matrix.trace] at this
      rw [← Complex.re_sum]
      simp only [Matrix.diag] at this
      rw [this, Complex.one_re]
    have hnn : ∀ x', 0 ≤ (ρ x' x').re := fun x' =>
      (Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := x'))).1
    have := Finset.single_le_sum (fun x' _ => hnn x') (Finset.mem_univ x)
    rw [hs'] at this
    exact this
  have hcs := PosSemidefEntry.norm_sq_le_diag_mul_diag hρ.1 i j
  have hx0 : 0 ≤ (ρ i i).re := (Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := i))).1
  have hy0 : 0 ≤ (ρ j j).re := (Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := j))).1
  have hprod : (ρ i i).re * (ρ j j).re ≤ 1 := by
    have := mul_le_mul (hdiag i) (hdiag j) hy0 zero_le_one
    linarith
  have hsq : ‖ρ i j‖ ^ 2 ≤ 1 := le_trans hcs hprod
  nlinarith [norm_nonneg (ρ i j)]

theorem hsSq_le {n : Type} [Fintype n] (X : Matrix n n ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hX : ∀ i j, ‖X i j‖ ≤ r) : CliffordCert.Optimal.hsSq X ≤ (Fintype.card n : ℝ) ^ 2 * r ^ 2 := by
  have e : CliffordCert.Optimal.hsSq X = ∑ i, ∑ j, ‖X j i‖ ^ 2 := by
    unfold CliffordCert.Optimal.hsSq
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [e]
  have hb : ∀ i j, ‖X j i‖ ^ 2 ≤ r ^ 2 := fun i j =>
    pow_le_pow_left₀ (norm_nonneg _) (hX j i) 2
  calc ∑ i, ∑ j, ‖X j i‖ ^ 2 ≤ ∑ _i : n, ∑ _j : n, r ^ 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j))
    _ = (Fintype.card n : ℝ) ^ 2 * r ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]; ring

theorem exists_net {n : Type} [Fintype n] [DecidableEq n] (s : ℝ) (hs : 0 < s) :
    ∃ Fs : Finset (Matrix n n ℂ), (∀ σ ∈ Fs, WildeQIT.IsDensityOperator σ) ∧
      ∀ ρ : Matrix n n ℂ, WildeQIT.IsDensityOperator ρ → ∃ σ ∈ Fs, traceDistance ρ σ ≤ s := by
  classical
  set c : ℝ := (Fintype.card n : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set S : Set (n → n → ℂ) := {A | WildeQIT.IsDensityOperator (Matrix.of A)} with hS
  have hSb : S ⊆ Metric.closedBall 0 1 := by
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j => ?_)
    exact density_entry_le (Matrix.of A) hA i j
  have hTB : TotallyBounded S :=
    (isCompact_closedBall (0 : n → n → ℂ) 1).totallyBounded.subset hSb
  set r : ℝ := s / (c ^ 2 + 1) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨t, htS, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded hTB r hr0
  refine ⟨htf.toFinset.image Matrix.of, ?_, ?_⟩
  · intro σ hσ
    rw [Finset.mem_image] at hσ
    obtain ⟨A, hA, rfl⟩ := hσ
    rw [Set.Finite.mem_toFinset] at hA
    exact htS hA
  · intro ρ hρ
    have hρS : (Matrix.of.symm ρ) ∈ S := hρ
    have := hcov hρS
    rw [Set.mem_iUnion₂] at this
    obtain ⟨y, hyt, hy⟩ := this
    refine ⟨Matrix.of y, Finset.mem_image.mpr ⟨y, (Set.Finite.mem_toFinset htf).mpr hyt, rfl⟩, ?_⟩
    have hyS : WildeQIT.IsDensityOperator (Matrix.of y) := htS hyt
    rw [Metric.mem_ball] at hy
    have hent : ∀ i j, ‖(ρ - Matrix.of y) i j‖ ≤ r := by
      intro i j
      have h1 : dist (Matrix.of.symm ρ i j) (y i j) ≤ dist (Matrix.of.symm ρ) y :=
        (dist_le_pi_dist (Matrix.of.symm ρ i) (y i) j).trans (dist_le_pi_dist _ _ i)
      rw [Matrix.sub_apply, ← dist_eq_norm]
      exact le_trans h1 hy.le
    have hherm : (ρ - Matrix.of y).IsHermitian := hρ.1.isHermitian.sub hyS.1.isHermitian
    have hfacts := (CliffordCert.Optimal.Tools.hermitian_norm_facts (ρ - Matrix.of y) hherm).2.2.1
    have hhs := hsSq_le (ρ - Matrix.of y) r hr0.le hent
    have hhsn : CliffordCert.Optimal.hsNorm (ρ - Matrix.of y) ≤ c * r := by
      unfold CliffordCert.Optimal.hsNorm
      rw [Real.sqrt_le_left (by positivity)]
      calc CliffordCert.Optimal.hsSq (ρ - Matrix.of y) ≤ c ^ 2 * r ^ 2 := hhs
        _ = (c * r) ^ 2 := by ring
    have hsqrt : Real.sqrt c ≤ c + 1 := by
      have := Real.sqrt_le_sqrt (show c ≤ (c + 1) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    unfold traceDistance
    have hstep : WildeQIT.traceNorm (ρ - Matrix.of y) ≤ (c + 1) * (c * r) := by
      calc WildeQIT.traceNorm (ρ - Matrix.of y)
          ≤ Real.sqrt c * CliffordCert.Optimal.hsNorm (ρ - Matrix.of y) := hfacts
        _ ≤ (c + 1) * (c * r) := by
          have hn0 : 0 ≤ CliffordCert.Optimal.hsNorm (ρ - Matrix.of y) := by
            unfold CliffordCert.Optimal.hsNorm; exact Real.sqrt_nonneg _
          exact mul_le_mul hsqrt hhsn hn0 (by linarith)
    have hfin : (c + 1) * (c * r) ≤ 2 * s := by
      have e : (c + 1) * (c * r) = (c ^ 2 + c) * r := by ring
      rw [e, hr]
      rw [mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      have h1 : c ^ 2 + c ≤ 2 * (c ^ 2 + 1) := by nlinarith [sq_nonneg (c - 1 / 2)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hs.le]
    linarith

end net

end W46

namespace W46G

open DimFreeShadow
open ShadowTomography.UpperBound (tensorPow)
open scoped Kronecker

section ext

variable {d : Type} [Fintype d] [DecidableEq d]

theorem kron_psd {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hL' : A = Lᴴ * L := hL
  have hM' : B = Mᴴ * M := hM
  rw [hL', hM', Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem trace_submatrix_equiv {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix Y Y ℂ)
    (e : X ≃ Y) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun y => M y y)

/-- Splitting `n` copies into the first `t` and the remaining `n - t`. -/
def eSplit (n t : ℕ) (h : t ≤ n) : (Fin n → d) ≃ (Fin t → d) × (Fin (n - t) → d) :=
  (Equiv.arrowCongr (finCongr (show t + (n - t) = n by omega)).symm (Equiv.refl d)).trans
    ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl d)).trans
      (Equiv.sumArrowEquivProdArrow (Fin t) (Fin (n - t)) d))

/-- `D ⊗ I` on `n` copies, `D` acting on the first `t`. -/
noncomputable def Ext (n t : ℕ) (h : t ≤ n) (D : Matrix (Fin t → d) (Fin t → d) ℂ) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  (D ⊗ₖ (1 : Matrix (Fin (n - t) → d) (Fin (n - t) → d) ℂ)).submatrix (eSplit n t h) (eSplit n t h)

theorem Ext_psd (n t : ℕ) (h : t ≤ n) (D : Matrix (Fin t → d) (Fin t → d) ℂ) (hD : D.PosSemidef) :
    (Ext n t h D).PosSemidef := by
  unfold Ext
  exact (kron_psd D 1 hD Matrix.PosSemidef.one).submatrix _

theorem Ext_sum {Y : Type} [Fintype Y] (n t : ℕ) (h : t ≤ n)
    (D : Y → Matrix (Fin t → d) (Fin t → d) ℂ) :
    ∑ y, Ext n t h (D y) = Ext n t h (∑ y, D y) := by
  unfold Ext
  ext z z'
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]

theorem Ext_one (n t : ℕ) (h : t ≤ n) : Ext n t h (1 : Matrix (Fin t → d) (Fin t → d) ℂ) = 1 := by
  unfold Ext
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem tensorPow_split (n t : ℕ) (h : t ≤ n) (ρ : Matrix d d ℂ) :
    (tensorPow ρ n).submatrix (eSplit n t h).symm (eSplit n t h).symm =
      tensorPow ρ t ⊗ₖ tensorPow ρ (n - t) := by
  ext ⟨q, w⟩ ⟨q', w'⟩
  simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, tensorPow]
  set e := finCongr (show t + (n - t) = n by omega) with he
  rw [← Equiv.prod_comp (finSumFinEquiv.trans e), Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl; intro i _
    simp [eSplit, he]
  · apply Finset.prod_congr rfl; intro j _
    simp [eSplit, he]

theorem trace_Ext (n t : ℕ) (h : t ≤ n) (D : Matrix (Fin t → d) (Fin t → d) ℂ)
    (ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (Ext n t h D * tensorPow ρ n).trace = (D * tensorPow ρ t).trace := by
  unfold Ext
  have e1 : (D ⊗ₖ (1 : Matrix (Fin (n - t) → d) (Fin (n - t) → d) ℂ)).submatrix (eSplit n t h)
      (eSplit n t h) * tensorPow ρ n =
      ((D ⊗ₖ (1 : Matrix (Fin (n - t) → d) (Fin (n - t) → d) ℂ)) *
        (tensorPow ρ n).submatrix (eSplit n t h).symm (eSplit n t h).symm).submatrix
          (eSplit n t h) (eSplit n t h) := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (eSplit n t h)]
    congr 1
    ext z z'
    simp
  rw [e1, trace_submatrix_equiv, tensorPow_split, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.one_mul, W46.trace_tensorPow ρ hρ, mul_one]

end ext

end W46G

namespace W46G

open DimFreeShadow
open ShadowTomography.UpperBound (tensorPow)
open scoped Kronecker

section dn

variable {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]

/-- The recovery measurement on `n` copies: draw `t < n` uniformly, measure `D_{·,t}` on the
first `t` copies. -/
noncomputable def Dn (p : X → ℝ) (ρ : X → Matrix d d ℂ) (n : ℕ) (y : X) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  ((1 / (n : ℝ) : ℝ) : ℂ) • ∑ t : Fin n, Ext n t.val t.isLt.le (recoveryEffect p ρ t.val y)

theorem Dn_povm (p : X → ℝ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1) (ρ : X → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (n : ℕ) (hn : 1 ≤ n) :
    QAlgorithms.IsPOVM (Dn p ρ n) := by
  have hL := (DimFreeShadow.lemma_4_1 p ρ hp hsum hρ n hn).1
  refine ⟨fun y => ?_, ?_⟩
  · unfold Dn
    have hs : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have := Matrix.posSemidef_sum Finset.univ
      (fun (t : Fin n) _ => Ext_psd n t.val t.isLt.le _ ((hL t.val t.isLt).1 y))
    rw [show (((1 / (n : ℝ) : ℝ) : ℂ)) = ((1 / (n : ℝ) : ℝ) : ℂ) from rfl]
    exact this.smul (by exact_mod_cast hs)
  · unfold Dn
    rw [← Finset.smul_sum, Finset.sum_comm]
    have e : ∀ t : Fin n, ∑ y, Ext n t.val t.isLt.le (recoveryEffect p ρ t.val y) = 1 := by
      intro t
      rw [Ext_sum, (hL t.val t.isLt).2, Ext_one]
    simp_rw [e]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [show ((1 / (n : ℝ) : ℝ) : ℂ) * (n : ℂ) = 1 by
      push_cast; field_simp]
    exact one_smul _ _

theorem trace_Dn (p : X → ℝ) (ρ : X → Matrix d d ℂ) (n : ℕ) (y : X) (σ : Matrix d d ℂ)
    (hσ : WildeQIT.IsDensityOperator σ) :
    (Dn p ρ n y * tensorPow σ n).trace.re =
      (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (recoveryEffect p ρ t y * tensorPow σ t).trace.re := by
  unfold Dn
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Finset.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun t => (recoveryEffect p ρ t y * tensorPow σ t).trace.re) n]
  apply Finset.sum_congr rfl
  intro t _
  rw [trace_Ext n t.val t.isLt.le _ σ hσ]

theorem trace_Dn_kernel (p : X → ℝ) (ρ : X → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (n : ℕ) (y x : X) :
    (Dn p ρ n y * tensorPow (ρ x) n).trace.re = outputKernel p ρ n y x := by
  rw [trace_Dn p ρ n y (ρ x) (hρ x)]
  rfl

end dn

end W46G

namespace W46G

open DimFreeShadow
open ShadowTomography.UpperBound (tensorPow)
open scoped Kronecker

section prior

variable {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]

/-- Label `a ∈ Fin (M + M)` is a pair `(j, ±)`. -/
def jA {M : ℕ} (a : Fin (M + M)) : Fin M := (finSumFinEquiv.symm a).elim id id

def sgnA {M : ℕ} (a : Fin (M + M)) : ℝ := (finSumFinEquiv.symm a).elim (fun _ => 1) (fun _ => -1)

noncomputable def Aop {M : ℕ} (E : Fin M → Matrix d d ℂ) (a : Fin (M + M)) : Matrix d d ℂ :=
  (finSumFinEquiv.symm a).elim E (fun j => 1 - E j)

theorem Aop_effect {M : ℕ} (E : Fin M → Matrix d d ℂ) (hE : ∀ j, QAlgorithms.IsEffect (E j))
    (a : Fin (M + M)) : QAlgorithms.IsEffect (Aop E a) := by
  unfold Aop
  cases finSumFinEquiv.symm a with
  | inl j => exact hE j
  | inr j =>
    show QAlgorithms.IsEffect (1 - E j)
    refine ⟨(hE j).2, ?_⟩
    rw [sub_sub_cancel]
    exact (hE j).1

theorem sgnA_abs {M : ℕ} (a : Fin (M + M)) : |sgnA a| = 1 := by
  unfold sgnA
  cases finSumFinEquiv.symm a <;> simp

/-- `±(θ_j(σ) - Σ_y K θ_j(ρ_y))` is the reward difference of `A_{(j,±)}`. -/
theorem Aop_reward {M : ℕ} (E : Fin M → Matrix d d ℂ) (a : Fin (M + M)) (σ : Matrix d d ℂ)
    (hσ : WildeQIT.IsDensityOperator σ) (ρ : X → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (K : X → ℝ) (hK : ∑ y, K y = 1) :
    sgnA a * ((E (jA a) * σ).trace.re - ∑ y, K y * (E (jA a) * ρ y).trace.re) =
      (Aop E a * σ).trace.re - ∑ y, K y * (Aop E a * ρ y).trace.re := by
  unfold sgnA jA Aop
  cases finSumFinEquiv.symm a with
  | inl j =>
    show 1 * ((E j * σ).trace.re - ∑ y, K y * (E j * ρ y).trace.re) =
      (E j * σ).trace.re - ∑ y, K y * (E j * ρ y).trace.re
    rw [one_mul]
  | inr j =>
    show -1 * ((E j * σ).trace.re - ∑ y, K y * (E j * ρ y).trace.re) =
      ((1 - E j) * σ).trace.re - ∑ y, K y * ((1 - E j) * ρ y).trace.re
    have e : ∀ τ : Matrix d d ℂ, WildeQIT.IsDensityOperator τ →
        ((1 - E j) * τ).trace.re = 1 - (E j * τ).trace.re := by
      intro τ hτ
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hτ.2, Complex.one_re]
    rw [e σ hσ]
    simp_rw [e _ (hρ _)]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hK]
    ring

theorem db_rewrite {k : ℕ} (p : X → ℝ) (K : X → X → ℝ) (hDB : ∀ x y, p x * K y x = p y * K x y)
    (W : X → Fin k → ℝ) (r : Fin k → X → ℝ) :
    ∑ x, ∑ y, ∑ a, p x * K y x * W y a * r a x = ∑ x, ∑ a, p x * W x a * ∑ y, K y x * r a y := by
  have e1 : ∀ x y, ∑ a, p x * K y x * W y a * r a x = ∑ a, p y * K x y * W y a * r a x := by
    intro x y; rw [hDB x y]
  rw [show (∑ x, ∑ y, ∑ a, p x * K y x * W y a * r a x) =
      ∑ x, ∑ y, ∑ a, p y * K x y * W y a * r a x from
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => e1 x y))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem prior_bound (p : X → ℝ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1)
    (ρ : X → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (n : ℕ) (hn : 1 ≤ n)
    (M : ℕ) (E : Fin M → Matrix d d ℂ) (hE : ∀ j, QAlgorithms.IsEffect (E j))
    (W : X → Fin (M + M) → ℝ) (hW0 : ∀ x a, 0 ≤ W x a) (hW1 : ∀ x, ∑ a, W x a = 1)
    (g : X → Fin M → ℝ) (ϵ : ℝ) (hg : ∀ y j, |g y j - (E j * ρ y).trace.re| ≤ ϵ / 2) :
    ∑ x, ∑ a, p x * W x a * (sgnA a * ((E (jA a) * ρ x).trace.re -
      ∑ y, outputKernel p ρ n y x * g y (jA a))) ≤
      Real.sqrt (Real.log ((M + M : ℕ) : ℝ) / n) + ϵ / 2 := by
  have hL41 := DimFreeShadow.lemma_4_1 p ρ hp hsum hρ n hn
  have hKsum : ∀ x, ∑ y, outputKernel p ρ n y x = 1 := hL41.2.2.2.2.2.1
  have hDB : ∀ x y, p x * outputKernel p ρ n y x = p y * outputKernel p ρ n x y :=
    hL41.2.2.2.2.2.2.2
  have hK0 : ∀ y x, 0 ≤ outputKernel p ρ n y x := by
    intro y x
    rw [← trace_Dn_kernel p ρ hρ n y x]
    have h0 := W46.trace_mul_posSemidef_nonneg _ _ ((Dn_povm p hp hsum ρ hρ n hn).1 y)
      (show (tensorPow (ρ x) n).PosSemidef by
        rw [W46.tensorPow_eq_tprod]; exact W46.tprod_posSemidef _ (fun _ => (hρ x).1))
    exact (Complex.nonneg_iff.mp h0).1
  have h43 := DimFreeShadow.lemma_4_3 p ρ hp hsum hρ n hn (M + M) W hW0 hW1 (Aop E)
    (Aop_effect E hE)
  -- split off the rounding error
  have hsplit : ∀ x a, p x * W x a * (sgnA a * ((E (jA a) * ρ x).trace.re -
      ∑ y, outputKernel p ρ n y x * g y (jA a))) ≤
      p x * W x a * ((Aop E a * ρ x).trace.re -
        ∑ y, outputKernel p ρ n y x * (Aop E a * ρ y).trace.re) + p x * W x a * (ϵ / 2) := by
    intro x a
    rw [← Aop_reward E a (ρ x) (hρ x) ρ hρ _ (hKsum x), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp x).le (hW0 x a))
    have hdiff : |∑ y, outputKernel p ρ n y x * (E (jA a) * ρ y).trace.re -
        ∑ y, outputKernel p ρ n y x * g y (jA a)| ≤ ϵ / 2 := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ y, (outputKernel p ρ n y x * (E (jA a) * ρ y).trace.re -
            outputKernel p ρ n y x * g y (jA a))|
          ≤ ∑ y, |outputKernel p ρ n y x * (E (jA a) * ρ y).trace.re -
            outputKernel p ρ n y x * g y (jA a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, outputKernel p ρ n y x * (ϵ / 2) := by
            apply Finset.sum_le_sum
            intro y _
            rw [← mul_sub, abs_mul, abs_of_nonneg (hK0 y x)]
            apply mul_le_mul_of_nonneg_left _ (hK0 y x)
            rw [abs_sub_comm]
            exact hg y (jA a)
        _ = ϵ / 2 := by rw [← Finset.sum_mul, hKsum x, one_mul]
    have hs := sgnA_abs a
    have key : sgnA a * ((E (jA a) * ρ x).trace.re - ∑ y, outputKernel p ρ n y x * g y (jA a)) =
        sgnA a * ((E (jA a) * ρ x).trace.re -
          ∑ y, outputKernel p ρ n y x * (E (jA a) * ρ y).trace.re) +
        sgnA a * (∑ y, outputKernel p ρ n y x * (E (jA a) * ρ y).trace.re -
          ∑ y, outputKernel p ρ n y x * g y (jA a)) := by ring
    rw [key]
    have : sgnA a * (∑ y, outputKernel p ρ n y x * (E (jA a) * ρ y).trace.re -
        ∑ y, outputKernel p ρ n y x * g y (jA a)) ≤ ϵ / 2 := by
      calc _ ≤ |sgnA a * (∑ y, outputKernel p ρ n y x * (E (jA a) * ρ y).trace.re -
            ∑ y, outputKernel p ρ n y x * g y (jA a))| := le_abs_self _
        _ = |∑ y, outputKernel p ρ n y x * (E (jA a) * ρ y).trace.re -
            ∑ y, outputKernel p ρ n y x * g y (jA a)| := by rw [abs_mul, hs, one_mul]
        _ ≤ ϵ / 2 := hdiff
    linarith
  calc ∑ x, ∑ a, p x * W x a * (sgnA a * ((E (jA a) * ρ x).trace.re -
        ∑ y, outputKernel p ρ n y x * g y (jA a)))
      ≤ ∑ x, ∑ a, (p x * W x a * ((Aop E a * ρ x).trace.re -
        ∑ y, outputKernel p ρ n y x * (Aop E a * ρ y).trace.re) + p x * W x a * (ϵ / 2)) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun a _ => hsplit x a))
    _ = (∑ x, ∑ a, p x * W x a * (Aop E a * ρ x).trace.re -
        ∑ x, ∑ y, ∑ a, p x * outputKernel p ρ n y x * W y a * (Aop E a * ρ x).trace.re) +
        ϵ / 2 := by
        rw [db_rewrite p (outputKernel p ρ n) hDB W (fun a x => (Aop E a * ρ x).trace.re)]
        have e2 : ∑ x, ∑ a, p x * W x a * (ϵ / 2) = ϵ / 2 := by
          simp_rw [mul_assoc]
          rw [show (∑ x, ∑ a, p x * (W x a * (ϵ / 2))) = ∑ x, p x * ((∑ a, W x a) * (ϵ / 2)) by
            apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_mul, Finset.mul_sum]]
          simp_rw [hW1, one_mul]
          rw [← Finset.sum_mul, hsum, one_mul]
        simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e2]
    _ ≤ Real.sqrt (Real.log ((M + M : ℕ) : ℝ) / n) + ϵ / 2 := by
        have := (le_abs_self _).trans h43
        linarith

end prior

end W46G

namespace W46G

open DimFreeShadow
open ShadowTomography.UpperBound (tensorPow)
open scoped Kronecker

section resp

variable {I d : Type} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d]

/-- The signed bias payoff of a grid POVM against the state `σ` and the signed label `a`. -/
noncomputable def payoff {M : ℕ} (E : Fin M → Matrix d d ℂ) (ϵ : ℝ) (n : ℕ) (σ : Matrix d d ℂ)
    (a : Fin (M + M)) (Nz : Grid M ϵ → Matrix (Fin n → d) (Fin n → d) ℂ) : ℝ :=
  sgnA a * ((E (jA a) * σ).trace.re -
    ∑ z, gridValue z (jA a) * (Nz z * tensorPow σ n).trace.re)

theorem push_expand {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Z] {m : Type} [Fintype m]
    (N : Y → Matrix m m ℂ) (r : Y → Z) (c : Z → ℝ) (P : Matrix m m ℂ) :
    ∑ z, c z * (W46.push N r z * P).trace.re = ∑ y, c (r y) * (N y * P).trace.re := by
  unfold W46.push
  have e : ∀ z, c z * ((∑ y ∈ Finset.univ.filter (fun y => r y = z), N y) * P).trace.re =
      ∑ y ∈ Finset.univ.filter (fun y => r y = z), c (r y) * (N y * P).trace.re := by
    intro z
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [(Finset.mem_filter.mp hy).2]
  simp_rw [e]
  exact Finset.sum_fiberwise Finset.univ r (fun y => c (r y) * (N y * P).trace.re)

theorem response (σs : I → Matrix d d ℂ) (hσ : ∀ i, WildeQIT.IsDensityOperator (σs i)) (n : ℕ)
    (hn : 1 ≤ n) (M : ℕ) (E : Fin M → Matrix d d ℂ) (hE : ∀ j, QAlgorithms.IsEffect (E j))
    (ϵ : ℝ) (hϵ : 0 < ϵ) (π : I × Fin (M + M) → ℝ) (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) :
    ∃ Nz : Grid M ϵ → Matrix (Fin n → d) (Fin n → d) ℂ, QAlgorithms.IsPOVM Nz ∧
      ∑ i, π i * payoff E ϵ n (σs i.1) i.2 Nz ≤
        Real.sqrt (Real.log ((M + M : ℕ) : ℝ) / n) + ϵ / 2 := by
  classical
  set p : I → ℝ := fun σ => ∑ a, π (σ, a) with hpdef
  have hp0 : ∀ σ, 0 ≤ p σ := fun σ => Finset.sum_nonneg (fun a _ => hπ0 _)
  have hπz : ∀ σ a, ¬ 0 < p σ → π (σ, a) = 0 := by
    intro σ a hσp
    have hp : p σ = 0 := le_antisymm (not_lt.mp hσp) (hp0 σ)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hπ0 (σ, a))).mp hp a (Finset.mem_univ _)
    exact this
  set S := {σ : I // 0 < p σ}
  have hsubtype : ∀ f : I → ℝ, (∀ σ, ¬ 0 < p σ → f σ = 0) → ∑ σ, f σ = ∑ s : S, f s.1 := by
    intro f hf
    rw [← Finset.sum_filter_of_ne (p := fun σ => 0 < p σ) (fun σ _ hne => by
      by_contra h; exact hne (hf σ h))]
    exact Finset.sum_subtype _ (fun σ => by simp) f
  set p' : S → ℝ := fun s => p s.1 with hp'
  have hp'pos : ∀ s, 0 < p' s := fun s => s.2
  have hp'sum : ∑ s, p' s = 1 := by
    rw [← hsubtype p (fun σ h => le_antisymm (not_lt.mp h) (hp0 σ)), ← hπ1, Fintype.sum_prod_type]
  set ρ' : S → Matrix d d ℂ := fun s => σs s.1 with hρ'
  have hρ'd : ∀ s, WildeQIT.IsDensityOperator (ρ' s) := fun s => hσ s.1
  set W' : S → Fin (M + M) → ℝ := fun s a => π (s.1, a) / p s.1 with hW'
  have hW'0 : ∀ s a, 0 ≤ W' s a := fun s a => div_nonneg (hπ0 _) (hp0 _)
  have hW'1 : ∀ s, ∑ a, W' s a = 1 := by
    intro s
    simp only [hW']
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt s.2)
  set ϑ : S → Fin M → ℝ := fun y j => (E j * ρ' y).trace.re with hϑ
  set g : S → Fin M → ℝ := fun y j => gridValue (W46.rndGrid ϵ (ϑ y)) j with hg
  have hgb : ∀ y j, |g y j - (E j * ρ' y).trace.re| ≤ ϵ / 2 := by
    intro y j
    have hm := W46.effect_trace_mem (E j) (ρ' y) (hE j) (hρ'd y)
    have := W46.rnd_spec ϵ hϵ (ϑ y j) (ϑ y j) hm.1 hm.2
    have h2 := W46.inv_gridSize_le ϵ hϵ
    simp only [sub_self, abs_zero, zero_add] at this
    simp only [hg, gridValue, W46.rndGrid]
    linarith
  set Nz := W46.push (Dn p' ρ' n) (fun y => W46.rndGrid ϵ (ϑ y)) with hNz
  refine ⟨Nz, W46.push_povm _ _ (Dn_povm p' hp'pos hp'sum ρ' hρ'd n hn), ?_⟩
  have hpb := prior_bound p' hp'pos hp'sum ρ' hρ'd n hn M E hE W' hW'0 hW'1 g ϵ hgb
  refine le_trans (le_of_eq ?_) hpb
  rw [Fintype.sum_prod_type]
  rw [hsubtype (fun σ => ∑ a, π (σ, a) * payoff E ϵ n (σs σ) a Nz) (fun σ h => by
    apply Finset.sum_eq_zero; intro a _; rw [hπz σ a h, zero_mul])]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  have hpx : π (x.1, a) = p' x * W' x a := by
    simp only [hp', hW']
    field_simp [ne_of_gt x.2]
  rw [hpx]
  unfold payoff
  rw [push_expand]
  congr 2
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [trace_Dn_kernel p' ρ' hρ'd n y x, mul_comm]

end resp

end W46G

namespace W46G

open DimFreeShadow
open ShadowTomography.UpperBound (tensorPow)
open scoped Kronecker

section mainsec

variable {d : Type} [Fintype d] [DecidableEq d]

theorem lin_cont_w {M : ℕ} {ϵ : ℝ} {T : ℕ} (c : Grid M ϵ → ℝ)
    (P : Matrix (Fin T → d) (Fin T → d) ℂ) :
    Continuous (fun N : W46.Vsp M ϵ T d => ∑ w, c w * (W46.toPOVM N w * P).trace.re) := by
  refine continuous_finsetSum _ (fun w _ => continuous_const.mul ?_)
  simp only [W46.toPOVM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    Complex.re_sum]
  fun_prop

theorem lin_affine_w {M : ℕ} {ϵ : ℝ} {T : ℕ} (c : Grid M ϵ → ℝ)
    (P : Matrix (Fin T → d) (Fin T → d) ℂ) (x y : W46.Vsp M ϵ T d) (a b : ℝ) :
    ∑ w, c w * (W46.toPOVM (a • x + b • y) w * P).trace.re =
      a * ∑ w, c w * (W46.toPOVM x w * P).trace.re +
        b * ∑ w, c w * (W46.toPOVM y w * P).trace.re := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have e : W46.toPOVM (a • x + b • y) w = (a : ℂ) • W46.toPOVM x w + (b : ℂ) • W46.toPOVM y w := by
    ext i j
    simp [W46.toPOVM, Complex.real_smul]
  rw [e, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  ring

theorem tensorPow_density (ρ : Matrix d d ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (n : ℕ) :
    WildeQIT.IsDensityOperator (tensorPow ρ n) := by
  refine ⟨?_, W46.trace_tensorPow ρ hρ⟩
  rw [W46.tensorPow_eq_tprod]
  exact W46.tprod_posSemidef _ (fun _ => hρ.1)

theorem Bj_effect {M : ℕ} {ϵ : ℝ} (hϵ : 0 < ϵ) {n : ℕ}
    (Nz : Grid M ϵ → Matrix (Fin n → d) (Fin n → d) ℂ) (hN : QAlgorithms.IsPOVM Nz) (j : Fin M) :
    QAlgorithms.IsEffect (∑ z, ((gridValue z j : ℝ) : ℂ) • Nz z) := by
  refine ⟨Matrix.posSemidef_sum _ (fun z _ => (hN.1 z).smul ?_), ?_⟩
  · exact_mod_cast (W46.gridValue_mem hϵ z j).1
  · have e : (1 : Matrix (Fin n → d) (Fin n → d) ℂ) - ∑ z, ((gridValue z j : ℝ) : ℂ) • Nz z =
        ∑ z, ((1 - gridValue z j : ℝ) : ℂ) • Nz z := by
      conv_lhs => rw [← hN.2]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z _
      rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    rw [e]
    refine Matrix.posSemidef_sum _ (fun z _ => (hN.1 z).smul ?_)
    have := (W46.gridValue_mem hϵ z j).2
    exact_mod_cast (show (0 : ℝ) ≤ 1 - gridValue z j by linarith)

theorem Bj_trace {M : ℕ} {ϵ : ℝ} {n : ℕ} (Nz : Grid M ϵ → Matrix (Fin n → d) (Fin n → d) ℂ)
    (j : Fin M) (P : Matrix (Fin n → d) (Fin n → d) ℂ) :
    ((∑ z, ((gridValue z j : ℝ) : ℂ) • Nz z) * P).trace.re =
      ∑ z, gridValue z j * (Nz z * P).trace.re := by
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem jA_inl {M : ℕ} (j : Fin M) : jA (finSumFinEquiv (Sum.inl j) : Fin (M + M)) = j := by
  simp [jA]

theorem jA_inr {M : ℕ} (j : Fin M) : jA (finSumFinEquiv (Sum.inr j) : Fin (M + M)) = j := by
  unfold jA; rw [Equiv.symm_apply_apply]; rfl

theorem sgnA_inl {M : ℕ} (j : Fin M) : sgnA (finSumFinEquiv (Sum.inl j) : Fin (M + M)) = 1 := by
  simp [sgnA]

theorem sgnA_inr {M : ℕ} (j : Fin M) : sgnA (finSumFinEquiv (Sum.inr j) : Fin (M + M)) = -1 := by
  unfold sgnA; rw [Equiv.symm_apply_apply]; rfl

end mainsec

end W46G

namespace W46G

open DimFreeShadow
open ShadowTomography.UpperBound (tensorPow)
open scoped Kronecker

section final

variable {d : Type} [Fintype d] [DecidableEq d]

theorem main56 (M : ℕ) (hM : 1 ≤ M) (E : Fin M → Matrix d d ℂ)
    (hE : ∀ j, QAlgorithms.IsEffect (E j)) (ϵ : ℝ) (hϵ : 0 < ϵ) (n : ℕ) (hn : 1 ≤ n)
    (hb : Real.sqrt (Real.log ((M + M : ℕ) : ℝ) / n) ≤ ϵ / 4) :
    ∃ Nz : Grid M ϵ → Matrix (Fin n → d) (Fin n → d) ℂ, QAlgorithms.IsPOVM Nz ∧
      ∀ ρ : Matrix d d ℂ, WildeQIT.IsDensityOperator ρ → ∀ j : Fin M,
        |(E j * ρ).trace.re - ∑ z, gridValue z j * (Nz z * tensorPow ρ n).trace.re| ≤ ϵ := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set r : ℝ := ϵ / (4 * (n + 1)) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨Fs, hFs, hnet⟩ := W46.exists_net (n := d) r hr0
  have hgood : ∃ N ∈ W46.Lset M ϵ n d, ∀ σ ∈ Fs, ∀ a : Fin (M + M),
      payoff E ϵ n σ a (W46.toPOVM N) ≤ 3 * ϵ / 4 := by
    by_cases hne : Fs.Nonempty
    · let I := {σ // σ ∈ Fs}
      haveI : Nonempty I := ⟨⟨hne.choose, hne.choose_spec⟩⟩
      haveI : Nonempty (Fin (M + M)) := ⟨⟨0, by omega⟩⟩
      let f : I × Fin (M + M) → W46.Vsp M ϵ n d → ℝ := fun i N =>
        payoff E ϵ n i.1.1 i.2 (W46.toPOVM N)
      have hfc : ∀ i, ContinuousOn (f i) (W46.Lset M ϵ n d) := by
        intro i
        simp only [f, payoff]
        exact (continuous_const.mul (continuous_const.sub
          (lin_cont_w (fun z => gridValue z (jA i.2)) _))).continuousOn
      have hfa : ∀ i, ∀ x ∈ W46.Lset M ϵ n d, ∀ y ∈ W46.Lset M ϵ n d, ∀ a b : ℝ, 0 ≤ a →
          0 ≤ b → a + b = 1 → f i (a • x + b • y) = a * f i x + b * f i y := by
        intro i x _ y _ a b _ _ hab
        simp only [f, payoff]
        rw [lin_affine_w]
        linear_combination (-(sgnA i.2 * (E (jA i.2) * i.1.1).trace.re)) * hab
      have hmm := (DimFreeShadow.lemma_5_1 (W46.Lset M ϵ n d) (W46.Lset_nonempty M ϵ n)
        (W46.Lset_isCompact M ϵ n) (W46.Lset_convex M ϵ n) f hfc hfa).2 (3 * ϵ / 4)
      obtain ⟨N, hNL, hNf⟩ := hmm (by
        intro π hπ
        obtain ⟨Nz, hNz, hbd⟩ := response (fun i : I => i.1) (fun i => hFs i.1 i.2) n hn M E hE
          ϵ hϵ π hπ.1 hπ.2
        refine ⟨fun w => Nz w, hNz, ?_⟩
        have e : ∀ i : I × Fin (M + M), f i (fun w => Nz w) = payoff E ϵ n i.1.1 i.2 Nz :=
          fun i => rfl
        simp_rw [e]
        linarith)
      exact ⟨N, hNL, fun σ hσ a => hNf (⟨σ, hσ⟩, a)⟩
    · obtain ⟨N, hN⟩ := W46.Lset_nonempty (d := d) M ϵ n
      exact ⟨N, hN, fun σ hσ => absurd ⟨σ, hσ⟩ hne⟩
  obtain ⟨N, hNL, hNβ⟩ := hgood
  have hPOVM : QAlgorithms.IsPOVM (W46.toPOVM N) := hNL
  refine ⟨W46.toPOVM N, hPOVM, ?_⟩
  intro ρ hρ j
  obtain ⟨σ, hσF, hσd⟩ := hnet ρ hρ
  have hσ := hFs σ hσF
  -- bias on the net state
  set e : ℝ → ℝ := fun _ => 0
  have hnetb : |(E j * σ).trace.re -
      ∑ z, gridValue z j * (W46.toPOVM N z * tensorPow σ n).trace.re| ≤ 3 * ϵ / 4 := by
    have h1 := hNβ σ hσF (finSumFinEquiv (Sum.inl j))
    have h2 := hNβ σ hσF (finSumFinEquiv (Sum.inr j))
    unfold payoff at h1 h2
    rw [jA_inl, sgnA_inl, one_mul] at h1
    rw [jA_inr, sgnA_inr] at h2
    rw [abs_le]
    constructor <;> linarith
  -- stability
  have h53 := DimFreeShadow.lemma_5_3 ρ σ hρ hσ r hσd M E hE
  have hθ := h53.1 j
  have htd := h53.2.1 n hn
  have hB := Bj_effect hϵ (W46.toPOVM N) hPOVM j
  have hLB := (DimFreeShadow.lemma_b_1 (U := Unit) (V := Unit) (n := Fin n → d)
    (m := Unit)).2.1 (tensorPow ρ n) (tensorPow σ n) (tensorPow_density ρ hρ n)
    (tensorPow_density σ hσ n)
  have hBb := hLB.1 _ hB
  have hdiff : |∑ z, gridValue z j * (W46.toPOVM N z * tensorPow ρ n).trace.re -
      ∑ z, gridValue z j * (W46.toPOVM N z * tensorPow σ n).trace.re| ≤ n * r := by
    rw [← Bj_trace, ← Bj_trace, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
    exact (Complex.abs_re_le_norm _).trans (hBb.trans htd)
  have hnr : r + n * r = ϵ / 4 := by
    rw [hr]; field_simp; ring
  have := abs_sub_le ((E j * ρ).trace.re)
    ((E j * σ).trace.re - ∑ z, gridValue z j * (W46.toPOVM N z * tensorPow σ n).trace.re +
      ∑ z, gridValue z j * (W46.toPOVM N z * tensorPow ρ n).trace.re)
    (∑ z, gridValue z j * (W46.toPOVM N z * tensorPow ρ n).trace.re)
  rw [abs_le] at hθ hdiff hnetb ⊢
  constructor <;> nlinarith [hθ.1, hθ.2, hdiff.1, hdiff.2, hnetb.1, hnetb.2]

end final

end W46G

open DimFreeShadow
open ShadowTomography.UpperBound (tensorPow)

theorem solution :
    ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
      ∀ (d : Type) [Fintype d] [DecidableEq d] (M : ℕ), 1 ≤ M →
      ∀ E : Fin M → Matrix d d ℂ, (∀ j, QAlgorithms.IsEffect (E j)) →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 →
        ∃ Nz : Grid M ϵ → Matrix (Fin ⌈C * Real.log (2 * M) / ϵ ^ 2⌉₊ → d)
            (Fin ⌈C * Real.log (2 * M) / ϵ ^ 2⌉₊ → d) ℂ,
          QAlgorithms.IsPOVM Nz ∧
          ∀ ρ : Matrix d d ℂ, WildeQIT.IsDensityOperator ρ → ∀ j : Fin M,
            |(E j * ρ).trace.re -
              ∑ z, gridValue z j * (Nz z * tensorPow ρ ⌈C * Real.log (2 * M) / ϵ ^ 2⌉₊).trace.re|
              ≤ ϵ := by
  refine ⟨16, fun C hC d _ _ M hM E hE ϵ hϵ hϵ1 => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog : 0 < Real.log (2 * M) := Real.log_pos (by linarith)
  set n := ⌈C * Real.log (2 * M) / ϵ ^ 2⌉₊ with hn
  have hq : 0 < C * Real.log (2 * M) / ϵ ^ 2 := by
    apply div_pos (mul_pos (by linarith) hlog) (by positivity)
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    rw [hn]; exact (Nat.ceil_pos.mpr hq).ne')
  have hnge : C * Real.log (2 * M) / ϵ ^ 2 ≤ n := Nat.le_ceil _
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hq hnge
  have hcast : ((M + M : ℕ) : ℝ) = 2 * M := by push_cast; ring
  apply W46G.main56 M hM E hE ϵ hϵ n hn1
  rw [hcast]
  have h1 : Real.log (2 * M) / n ≤ (ϵ / 4) ^ 2 := by
    rw [div_le_iff₀ hn0]
    have h2 : 16 * Real.log (2 * M) ≤ ϵ ^ 2 * n := by
      have h3 : C * Real.log (2 * M) ≤ ϵ ^ 2 * n := by
        rw [div_le_iff₀ (by positivity)] at hnge; linarith
      nlinarith
    nlinarith
  calc Real.sqrt (Real.log (2 * M) / n) ≤ Real.sqrt ((ϵ / 4) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ϵ / 4 := Real.sqrt_sq (by positivity)
