-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.stmtF_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:46:06.631808+00:00
-- url     : https://prove2.me/submissions/9e88e51f-1107-4d76-a2f9-b82ba7ee8528

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_90.hex_ce.Thm_Formalism_MainNotions_flipTwoThree_stmtFP_holds
import Theorems.hex_62.hex_48.Thm_Formalism_MainNotions_flipTwoThree_familyPropZ_first_of_admissible
import Theorems.hex_32.hex_66.Thm_Formalism_MainNotions_flipTwoThree_propZ_second_holds
import Theorems.hex_94.hex_0c.Thm_Formalism_MainNotions_flipTwoThree_familySlopeLower_of_open
import Theorems.hex_4e.hex_8a.Thm_Formalism_MainNotions_flipTwoThree_familySlopeMax_of_open
import Theorems.hex_6e.hex_7a.Thm_Formalism_MainNotions_flipTwoThree_familyMass_of_massCount
import Theorems.hex_1a.hex_7c.Thm_Formalism_MainNotions_flipTwoThree_familySupBound_holds
import Theorems.hex_2a.hex_66.Thm_Formalism_MainNotions_flipTwoThree_familyOpNorm_of_theta_mass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C₀ C5 : ℝ) (h2 : 2 ≤ C₀) (hO : OpenF Fm C₀ C5) : KudlaFamilyStatement Fm := by
  obtain ⟨oM, o3, oa, ob⟩ := hO
  intro ⟨a1, a2, _, _, a6, _⟩
  have p1 := familyMass_of_massCount Fm C₀ h2 oM
  have p2 := familyOpNorm_of_theta_mass Fm a2 p1
  exact ⟨p1, p2, o3, familyPropZ_first_of_admissible Fm a1 a2 p2 (stmtFP_holds Fm a6), familySlopeLower_of_open Fm oa, familySlopeMax_of_open Fm C5 ob, familySupBound_holds Fm,
    propZ_second_holds⟩
end Formalism.MainNotions.flipTwoThree
