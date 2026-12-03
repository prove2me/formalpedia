-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_old_eq_zero_690ffc109f46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:32:05.660644+00:00
-- url     : https://prove2.me/submissions/dd821562-087c-443c-a993-3ce6cc6fdc0c

import Mathlib
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Theorems.hex_b8.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_analyticAt_eval_8accfd5c1d4e
import Theorems.hex_a1.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eq_zero_of_tangent_5c53403a2a70
import Theorems.hex_65.hex_04.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eval_rename_old_49b8b8727d3f
import Theorems.hex_b4.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_rename_mem_559338839233

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution {y : (Σ k, ι k) → Ω} {N : ℕ} {v : Fin N → Ω} {z w : (Σ k, addIdx ι N k) → ℂ}
    (hw : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z w) {F : MRing ι}
    (hF : F ∈ mCoordIdeal y) :
    fderiv ℂ (fun x => eval x (map (Int.castRingHom ℂ) F)) (basePart₂ z) (basePart₂ w) = 0 := by
  have h := fderiv_eq_zero_of_tangent hw (rename_mem v hF)
  have hc : (fun y' : (Σ k, addIdx ι N k) → ℂ => eval y' (map (Int.castRingHom ℂ) (rename (oldEmb ι N) F))) =
      (fun x => eval x (map (Int.castRingHom ℂ) F)) ∘ oldL ι N := by
    funext y'
    rw [eval_rename_old]
    rfl
  rw [hc, fderiv_comp z ((analyticAt_eval _ _).differentiableAt) (oldL ι N).differentiableAt,
    (oldL ι N).fderiv] at h
  exact h
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
