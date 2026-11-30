-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_eq_span_7b6571a5e0c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:45:54.432743+00:00
-- url     : https://prove2.me/submissions/f997ddf2-d693-45a8-9742-4f547f377a95

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
theorem _root_.solution (y : (Σ k, ι k) → Ω) (d : K → ℕ) :
    vals F y d = Submodule.span F {z | ∃ a : (Σ k, ι k) →₀ ℕ,
      Finsupp.weight (NumbersDVR.blockWeight ι) a = d ∧ aeval y (monomial a (1 : F)) = z} := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule] at hg
    rw [AlgHom.toLinearMap_apply, g.as_sum, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hw := hg (mem_support_iff.mp ha)
    have hm : monomial a (coeff a g) = coeff a g • monomial a (1 : F) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, hw, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨monomial a 1, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr
      (isWeightedHomogeneous_monomial _ _ _ ha), rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
