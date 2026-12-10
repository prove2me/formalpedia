-- Prove2me | solution 1 for GlobalTheory.FinSepChar.algebraMap_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:14:32.499808+00:00
-- url     : https://prove2.me/submissions/e51f2852-7e4c-4cee-8753-27eeb391f2d3

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_97.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdeles
import Definitions.hex_fc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenSeparating
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Topology
open GlobalTheory GlobalTheory.FinSepChar
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.FinSepChar
theorem _root_.solution {a : F} (ha : a ≠ 0) :
    algebraMap F (FiniteAdeleRing (𝓞 F) F) a * algebraMap F (FiniteAdeleRing (𝓞 F) F) a⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ ha, map_one]
end GlobalTheory.FinSepChar
