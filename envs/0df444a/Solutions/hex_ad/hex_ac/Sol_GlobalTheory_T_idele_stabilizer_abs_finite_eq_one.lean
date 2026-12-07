-- Prove2me | solution 1 for GlobalTheory.T.idele_stabilizer_abs_finite_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:08:32.715526+00:00
-- url     : https://prove2.me/submissions/e8b64183-7be8-4e6b-b988-a23df7a4bac1

import Mathlib
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerAbsFiniteEqOne
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_40.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerAbsFiniteEqOneStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_41.hex_be.Thm_GlobalTheory_IdeleTate_absFin_eq_one_of_mem_stab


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
    ∀ u ∈ GlobalTheory.IdeleTate.stab F E, GlobalTheory.IdeleTate.absFin F E u = 1 := by
  first | exact @GlobalTheory.IdeleTate.absFin_eq_one_of_mem_stab | exact GlobalTheory.IdeleTate.absFin_eq_one_of_mem_stab | (intros; apply GlobalTheory.IdeleTate.absFin_eq_one_of_mem_stab <;> assumption)
end _root_.GlobalTheory.T
