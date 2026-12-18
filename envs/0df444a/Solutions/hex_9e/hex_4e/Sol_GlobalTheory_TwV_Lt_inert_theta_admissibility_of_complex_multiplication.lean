-- Prove2me | solution 1 for GlobalTheory.TwV.Lt.inert_theta_admissibility_of_complex_multiplication
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:34:53.802655+00:00
-- url     : https://prove2.me/submissions/44c63b9b-f6f3-4285-8b7d-6dd746b1b20f

import Mathlib
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_e0.hex_9b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleEntriesOfKernelLaw
import Definitions.hex_43.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertThetaAdmissibilityOfComplexMultiplication
import Theorems.hex_3c.hex_f1.Thm_Formalism_L2_KerInert_AdmLoc2_admissible_entries_small_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Lt
namespace GlobalTheory.TwV.Lt
theorem _root_.solution : Formalism.L2.Th1.CM.CM2 → GlobalTheory.TwV.Lt.AdmAtEnt2 := fun h => by
  haveI : Fact Formalism.L2.Th1.CM.CM2 := ⟨h⟩
  exact Formalism.L2.KerInert.AdmLoc2.admissible_entries_small_chain
end GlobalTheory.TwV.Lt
