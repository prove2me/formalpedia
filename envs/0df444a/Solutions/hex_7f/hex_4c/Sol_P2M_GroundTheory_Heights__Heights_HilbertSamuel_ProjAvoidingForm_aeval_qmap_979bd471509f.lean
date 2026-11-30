-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_aeval_qmap_979bd471509f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:35:04.703567+00:00
-- url     : https://prove2.me/submissions/4ad03574-79f7-40f7-a79e-7d2be051f13b

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
theorem _root_.solution {J : Type} (u : J → ℂ) (Q : MvPolynomial J ℤ) :
    aeval u (qmap Q) = eval u (map (Int.castRingHom ℂ) Q) := by
  show aeval u (map (Int.castRingHom ℚ) Q) = _
  rw [aeval_def, eval₂_map, eval_map]
  congr 1
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
