-- Prove2me | solution 1 for GlobalTheory.Obs.TenExt.mp_tenExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:17:04.165653+00:00
-- url     : https://prove2.me/submissions/c21f84cf-fd17-4fc6-bcb6-a4273d5338e9

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingH1InvertingMorphisms
import Definitions.hex_b8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitMpTenExtIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh
open scoped TensorProduct
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.TenExt
variable {R : Type} [CommRing R] (N : Type) [AddCommGroup N] [Module R N]
variable {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.Obs.TenExt
theorem _root_.solution {T T' : C} (φ : T ⟶ T') (c : (tenExt N F).obj T) :
    mp (tenExt N F) φ c = tenMap N F φ c := rfl
end GlobalTheory.Obs.TenExt
