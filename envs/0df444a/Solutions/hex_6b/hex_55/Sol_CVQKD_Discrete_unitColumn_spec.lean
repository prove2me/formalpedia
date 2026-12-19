-- Prove2me | solution 1 for CVQKD.Discrete.unitColumn_spec
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:30:49.388003+00:00
-- url     : https://prove2.me/submissions/fd01b178-a764-4405-ba8a-edae454ca63b

import Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
import Definitions.hex_6b.hex_d2.Def_CVQKD_Discrete_Covariance_Columns
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Theorems.hex_ee.hex_f6.Thm_CVQKD_TraceClass_HermitianTC_orthonormal_series_eigen
import Theorems.hex_55.hex_b3.Thm_CVQKD_TraceClass_HermitianTC_rankOneHermitian_smul_complex

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

theorem solution
    (p : I → ℝ) (v : I → H) (T : HermitianTC H) (hp : ∀ i, 0 ≤ p i)
    (hg : ∀ i j, inner ℂ (v i) (v j) = if i = j then (p i : ℂ) else 0)
    (hs : HasSum (fun i => rankOneHermitian (v i)) T) :
    let e := unitColumn p v
    Orthonormal ℂ e ∧
      (∀ i, operator T (e i) = (p i.val : ℂ) • e i) ∧
      HasSum (fun i => p i.val • rankOneHermitian (e i)) T := by
  have hv (i : I) : ‖v i‖ ^ 2 = p i := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hg, if_pos rfl]
    rfl
  have hc {q : ℝ} (hq : 0 < q) : ‖((Real.sqrt q)⁻¹ : ℂ)‖ ^ 2 = q⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
    rw [Real.sq_sqrt hq.le]
  let e : {i : I // 0 < p i} → H := fun i => ((Real.sqrt (p i.val))⁻¹ : ℂ) • v i.val
  have he (i : {i : I // 0 < p i}) : ‖e i‖ ^ 2 = 1 := by
    rw [show e i = ((Real.sqrt (p i.val))⁻¹ : ℂ) • v i.val from rfl,
      norm_smul, mul_pow, hc i.property, hv, inv_mul_cancel₀ i.property.ne']
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
      change (Complex.ofReal ‖e i‖) ^ 2 = Complex.ofReal 1
      rw [← Complex.ofReal_pow, he]
    · have hijv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      rw [if_neg hij]
      dsimp only [e]
      rw [inner_smul_left, inner_smul_right, hg, if_neg hijv]
      simp
  have hr (i : {i : I // 0 < p i}) : p i.val • rankOneHermitian (e i) = rankOneHermitian (v i.val) := by
    dsimp only [e]
    rw [rankOneHermitian_smul_complex, hc i.property, smul_smul,
      mul_inv_cancel₀ i.property.ne', one_smul]
  have hseries : HasSum (fun i : {i : I // 0 < p i} => p i.val • rankOneHermitian (e i)) T := by
    simp only [hr]
    apply (hasSum_subtype_iff_of_support_subset (s := {i : I | 0 < p i}) ?_).mpr hs
    intro i hi
    by_contra hip
    have hz : p i = 0 := le_antisymm (le_of_not_gt hip) (hp i)
    apply hi
    apply norm_eq_zero.mp
    rw [rankOneHermitian_norm, hv, hz]
  exact ⟨hon, orthonormal_series_eigen hon hseries, hseries⟩
