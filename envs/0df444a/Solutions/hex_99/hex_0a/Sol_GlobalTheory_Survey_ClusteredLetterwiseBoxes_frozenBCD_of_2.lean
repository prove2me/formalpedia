-- Prove2me | solution 2 for GlobalTheory.Survey.ClusteredLetterwiseBoxes.frozenBCD_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:30:33.992461+00:00
-- url     : https://prove2.me/submissions/9f1c883d-1f97-49b0-ad3c-462ff3f162b9

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_4c.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ExtendedRepresentation
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
import Definitions.hex_18.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThickLetterWordHypothesesOfCommonConditions
import Definitions.hex_67.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordHypothesesEveryLatticeSurjection
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSign
import Definitions.hex_84.hex_ee.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_ClusteredLetterwiseBoxes
import Theorems.hex_37.hex_f0.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_frozenB_of
import Theorems.hex_6d.hex_49.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_frozenCD_of
import Theorems.hex_37.hex_d5.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_inert_iff
import Theorems.hex_43.hex_ac.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_order_eq
import Theorems.hex_47.hex_5e.Thm_GlobalTheory_HTW_Rec_InertUnr_not_dvd_condN
import Theorems.hex_ae.hex_1d.Thm_GlobalTheory_WordJumpsCompare_inert_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.ClusteredLetterwiseBoxes
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.HTW
  GlobalTheory.HTW.Rec
namespace GlobalTheory.Survey.ClusteredLetterwiseBoxes
theorem _root_.solution {D : D7} (L : SizeData₂ D) (HW : HWOf D.loc) (X : KillingConditions.HubData D) (R : KillingConditions.RowK)
    (hB : RecS.JointB L HW R.C₂) (hC : RecS.JointCD L HW)
    (hP : ∀ i, TwistedPlaces.TwLoc D i → TwistedPlaces.InertK D (D.nd.l i) → ∀ π ∈ D.nd.Zgood i, RecS.PtIn i (X.r i) (X.ρ i) π) :
    KillingConditions.JointParametersHubConditions L HW X R := by
  intro i h1 h2 π hπ
  have h3 := (inert_iff D _).2 h2
  refine ⟨fun hb => frozenB_of L HW i _ _ π _ hB h3 ⟨hb.1, ?_⟩ (hP i h1 h2 π hπ),
    fun _ => frozenCD_of L HW i _ _ π hC h3 (hP i h1 h2 π hπ)⟩
  rw [order_eq D _ (h3.not_dvd_condN Fact.out)]
  exact hb.2
end GlobalTheory.Survey.ClusteredLetterwiseBoxes
