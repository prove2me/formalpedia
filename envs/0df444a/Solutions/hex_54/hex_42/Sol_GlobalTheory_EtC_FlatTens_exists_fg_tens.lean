-- Prove2me | solution 1 for GlobalTheory.EtC.FlatTens.exists_fg_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:24:24.390164+00:00
-- url     : https://prove2.me/submissions/8c3489af-50b4-4002-a5f2-2e427bbcddef

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FlatTens
open TensorProduct LinearMap
namespace GlobalTheory.EtC.FlatTens
theorem _root_.solution {S A B : Type*} [CommRing S] [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    (y : A ⊗[S] B) : ∃ (A0 : Submodule S A) (B0 : Submodule S B) (y0 : A0 ⊗[S] B0), A0.FG ∧ B0.FG ∧
      TensorProduct.map A0.subtype B0.subtype y0 = y := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨⊥, ⊥, 0, Submodule.fg_bot, Submodule.fg_bot, map_zero _⟩
  | tmul a b =>
    exact ⟨S ∙ a, S ∙ b, ⟨a, Submodule.mem_span_singleton_self a⟩ ⊗ₜ ⟨b, Submodule.mem_span_singleton_self b⟩,
      Submodule.fg_span_singleton a, Submodule.fg_span_singleton b, rfl⟩
  | add x y hx hy =>
    obtain ⟨A1, B1, x1, hA1, hB1, rfl⟩ := hx
    obtain ⟨A2, B2, y2, hA2, hB2, rfl⟩ := hy
    refine ⟨A1 ⊔ A2, B1 ⊔ B2, TensorProduct.map (Submodule.inclusion le_sup_left) (Submodule.inclusion le_sup_left) x1 +
      TensorProduct.map (Submodule.inclusion le_sup_right) (Submodule.inclusion le_sup_right) y2, hA1.sup hA2, hB1.sup hB2, ?_⟩
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
      ← TensorProduct.map_comp]
    rfl
end GlobalTheory.EtC.FlatTens
