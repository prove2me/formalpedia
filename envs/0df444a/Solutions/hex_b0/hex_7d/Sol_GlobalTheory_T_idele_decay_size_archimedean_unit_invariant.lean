-- Prove2me | solution 1 for GlobalTheory.T.idele_decay_size_archimedean_unit_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:12:28.635151+00:00
-- url     : https://prove2.me/submissions/40f9590a-ff88-4c4e-90cf-28f1d3cb3498

import Mathlib
import Definitions.hex_2f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecaySizeArchimedeanUnitInvariant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_7e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecaySizeArchimedeanUnitInvariantStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f9.hex_ad.Thm_GlobalTheory_IdeleSizeUnit_size_mul_of_unitInf_eq_one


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (b h : (AE F E)ˣ),
    (∀ w, GlobalTheory.Doubling.unitInf F E w b = 1) → GlobalTheory.IdeleDecay.size F E (b * h : (AE F E)ˣ).1 = GlobalTheory.IdeleDecay.size F E h.1 := by
  first | exact @GlobalTheory.IdeleSizeUnit.size_mul_of_unitInf_eq_one | exact GlobalTheory.IdeleSizeUnit.size_mul_of_unitInf_eq_one | (intros; apply GlobalTheory.IdeleSizeUnit.size_mul_of_unitInf_eq_one <;> assumption)
end _root_.GlobalTheory.T
