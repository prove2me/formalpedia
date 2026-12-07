-- Prove2me | solution 1 for GlobalTheory.T.vacuum_product_exists_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:15:29.853352+00:00
-- url     : https://prove2.me/submissions/cdb4402e-8f9e-4274-9f9c-4cd103c717be

import Mathlib
import Definitions.hex_2d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumProductExistsNonzero
import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_32.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumProductExistsNonzeroStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_5a.hex_37.Thm_GlobalTheory_VacLine_vacProd_ne_zero_somewhere


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} (vac : ∀ v : Pl F, (κ → Fv F v) → ℂ), (∀ v, vac v ≠ 0) →
    (∀ᶠ v in cofinite, vac v = indO v) → ∃ y : κ → Af F, vacProd vac y ≠ 0 := by
  first | exact @GlobalTheory.VacLine.vacProd_ne_zero_somewhere | exact GlobalTheory.VacLine.vacProd_ne_zero_somewhere | (intros; apply GlobalTheory.VacLine.vacProd_ne_zero_somewhere <;> assumption)
end _root_.GlobalTheory.T
