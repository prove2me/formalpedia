-- Prove2me | solution 1 for GlobalTheory.Obs.TenExt.span_inl_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:15:01.192137+00:00
-- url     : https://prove2.me/submissions/a765a6cc-b364-4d8d-9b1b-0116ac891256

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
theorem _root_.solution {S : C} {n : ℕ} {b : Fin n → F.obj S} (hb : Ideal.span (Set.range b) = ⊤) :
    Ideal.span (Set.range fun i ↦ (TrivSqZeroExt.inl (b i) : (tenExt N F).obj S)) = ⊤ := by
  have := congrArg (Ideal.map (TrivSqZeroExt.inlHom (F.obj S) (F.obj S ⊗[R] N))) hb
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at this
  exact this
end GlobalTheory.Obs.TenExt
