-- Prove2me | solution 1 for GlobalTheory.Fc.sevenDuties_of_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:35:10.23545+00:00
-- url     : https://prove2.me/submissions/3493ce6e-ef75-41fb-aadc-84efbbf8ad25

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Theorems.hex_77.hex_db.Thm_GlobalTheory_EX_DQ_familyClass_sevenDuties_and_stableLattices


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
namespace GlobalTheory.Fc
theorem _root_.solution {QO : Par → ∀ D : D7, Obj D → Prop} {eps : ℝ} {Fm : FamP eps} (h : clsP QO Fm) :
    DQ.Duty7 Fm ∧ DQ.MtStableF Fm := let ⟨_, _, h⟩ := h; DQ.familyClass_sevenDuties_and_stableLattices _ Fm h
end GlobalTheory.Fc
