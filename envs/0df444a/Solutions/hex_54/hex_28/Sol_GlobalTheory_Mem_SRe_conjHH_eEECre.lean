-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.conjHH_eEECre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:08.21587+00:00
-- url     : https://prove2.me/submissions/4b083a57-75b0-4e25-b17f-542970447989

import Mathlib
import Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameDegreeZeroFormsSelf
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ECure
import Definitions.hex_09.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ColDictIsomReTr
import Definitions.hex_7b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinXSpectralRedivisionFullChoices
import Definitions.hex_ee.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameFOfDiv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.SG.RowDict Formalism.L2.Forms Formalism.L2.SG.TermOp Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : New D)
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.SRe
theorem _root_.solution {X : HidaSetting D} (G : GoodOp X) (x : EEC X G) :
    conjHH (reX Z X) (reG Z G) (eEECre Z G x) = eHHre Z X (conjHH X G x) := (by with_unfolding_all exact (Eq.refl (eHHre Z X (conjHH X G x)) :))
end GlobalTheory.Mem.SRe
