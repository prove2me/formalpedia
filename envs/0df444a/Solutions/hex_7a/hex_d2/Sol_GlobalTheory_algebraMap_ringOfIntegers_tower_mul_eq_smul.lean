-- Prove2me | solution 1 for GlobalTheory.algebraMap_ringOfIntegers_tower_mul_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:19:12.546068+00:00
-- url     : https://prove2.me/submissions/bd4fa369-651d-4ae6-ba54-473376282063

import Mathlib
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsSat
import Definitions.hex_e4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealGeneratorAtPrimesOverStatement
import Definitions.hex_7c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularLiftOfUnimodularMod
import Definitions.hex_28.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealPrimitiveLocalGeneratorA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory
open Formalism.L2.SG.Pf.LatEx
namespace GlobalTheory
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (π : 𝓞 F) (z : E) :
    algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) π) * z = (algebraMap (𝓞 F) F π) • z := by
  rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
end GlobalTheory
