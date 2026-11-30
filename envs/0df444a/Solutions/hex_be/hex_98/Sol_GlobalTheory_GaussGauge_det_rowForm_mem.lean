-- Prove2me | solution 1 for GlobalTheory.GaussGauge.det_rowForm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:36.150623+00:00
-- url     : https://prove2.me/submissions/b11f8439-254e-4172-8f68-c4edb1c70a10

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero



set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.GaussGauge
open GlobalTheory.Harm
variable {T κ : Type*} {p q : ℕ} [Fintype T] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
omit [Fintype T]
namespace GlobalTheory.GaussGauge
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (t : T) (r : ι → Fin p ⊕ Fin q)
    (ε : ι → κ → ℂ) {v : ι → ℂ} (hv : v ≠ 0) {I : Ideal (Poly ℂ T p q κ)}
    (hI : ∀ k, ∑ a, v a • MvPolynomial.X (t, r a, k) ∈ I) :
    (Matrix.of fun a b => (rowForm t (r a) (ε b) : Poly ℂ T p q κ)).det ∈ I := by
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hv
  set A : Matrix ι ι (Poly ℂ T p q κ) := Matrix.of fun a b => rowForm t (r a) (ε b) with hA
  have h1 := Matrix.det_updateRow_sum A a₀ fun a => MvPolynomial.C (v a)
  have h2 : (A.updateRow a₀ (∑ a, (MvPolynomial.C (v a) : Poly ℂ T p q κ) • A a)).det ∈ I := by
    rw [Matrix.det_apply']
    refine I.sum_mem fun s _ => I.mul_mem_left _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (s.symm a₀))]
    refine I.mul_mem_right _ ?_
    rw [Equiv.apply_symm_apply, Matrix.updateRow_self, Finset.sum_apply]
    have h3 : ∑ a, ((MvPolynomial.C (v a) : Poly ℂ T p q κ) • A a) (s.symm a₀) =
        ∑ k, MvPolynomial.C (ε (s.symm a₀) k) * ∑ a, v a • MvPolynomial.X (t, r a, k) := by
      simp only [hA, Pi.smul_apply, Matrix.of_apply, rowForm_apply, smul_eq_mul, Finset.mul_sum,
        MvPolynomial.smul_eq_C_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h3]
    exact I.sum_mem fun k _ => I.mul_mem_left _ (hI k)
  rw [h1, smul_eq_mul] at h2
  have h4 := I.mul_mem_left (MvPolynomial.C (v a₀)⁻¹) h2
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha₀, map_one, one_mul] at h4
end GlobalTheory.GaussGauge
