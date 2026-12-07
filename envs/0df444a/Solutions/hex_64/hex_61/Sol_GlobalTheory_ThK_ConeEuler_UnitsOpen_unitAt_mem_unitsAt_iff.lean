-- Prove2me | solution 1 for GlobalTheory.ThK.ConeEuler.UnitsOpen.unitAt_mem_unitsAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:47:19.479779+00:00
-- url     : https://prove2.me/submissions/70389dac-0a59-46f6-a785-152f1a953df0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpen
import Theorems.hex_98.hex_5b.Thm_GlobalTheory_ThK_ConeEuler_UnitsOpen_compFin_unitAt
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_ThK_ConeEuler_unitAt_mem
import Theorems.hex_51.hex_9d.Thm_GlobalTheory_ThK_mem_unitsAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler GlobalTheory.ThK.ConeEuler.UnitsOpen
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.ConeEuler.UnitsOpen
theorem _root_.solution (v : Pl F) (l : (AE F E)ˣ) :
    unitAt E v l ∈ unitsAt E v ↔ compFin F E v (l : AE F E) ∈ intLoc F E v ∧
      compFin F E v ((l⁻¹ : (AE F E)ˣ) : AE F E) ∈ intLoc F E v := by
  rw [mem_unitsAt, ← map_inv, compFin_unitAt, compFin_unitAt]
  exact and_iff_right (unitAt_mem v l)
end GlobalTheory.ThK.ConeEuler.UnitsOpen
