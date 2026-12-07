-- Prove2me | solution 1 for GlobalTheory.SphLineLoc.compFin_liftVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:20.67532+00:00
-- url     : https://prove2.me/submissions/253fa57b-29e9-4f14-901d-045d44f48ce3

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_6d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianColumnsLinearParametrisationFinitePlac
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIsoStabilizer
import Theorems.hex_4d.hex_f6.Thm_GlobalTheory_InertLagParam_compFin_lift
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_LeviAtPlace_compFin_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineLoc
open GlobalTheory.InertLagParam GlobalTheory.UnitaryInjAtPlace
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.KBridge
variable {n : ℕ}
namespace GlobalTheory.SphLineLoc
theorem _root_.solution (v : Pl F) (y : Fin n → Fv F v ⊗[F] E) :
    (fun i => compFin F E v (liftVec v y i)) = y := funext fun i => compFin_lift v (y i)
end GlobalTheory.SphLineLoc
