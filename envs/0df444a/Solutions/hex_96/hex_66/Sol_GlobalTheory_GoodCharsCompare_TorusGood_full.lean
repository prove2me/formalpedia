-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.TorusGood.full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:03:56.242591+00:00
-- url     : https://prove2.me/submissions/839f0a5c-7b58-4f09-b051-8303592c743e

import Mathlib
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFamilyOfRealised
import Theorems.hex_b0.hex_df.Thm_GlobalTheory_GoodCharsCompare_FullGood_change
import Theorems.hex_05.hex_81.Thm_GlobalTheory_GoodCharsCompare_exists_ext
import Theorems.hex_47.hex_ff.Thm_GlobalTheory_GoodCharsCompare_label_iff
import Theorems.hex_a6.hex_2a.Thm_GlobalTheory_GoodCharsCompare_label_inv
import Theorems.hex_23.hex_83.Thm_GlobalTheory_GoodCharsCompare_label_unique
import Theorems.hex_c1.hex_b1.Thm_GlobalTheory_GoodCharsCompare_typeChar_full_of_torus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues Formalism.MainNotions.PrimeDegreeVariant
variable {g : ℕ} [Fact g.Prime] {P : Type} {r m : ℕ}
namespace GlobalTheory.GoodCharsCompare
namespace TorusGood
theorem _root_.solution (H : CuspidalCharacterFormula) {ι : P → (Fbar g)ˣ →* ℂˣ} {ω : P → Fbar g →*₀ ℂ}
    (hι : ∀ v, Function.Injective (ι v))
    (hω : ∀ v, Function.Injective (ω v)) {η : P → Fin m → (ZMod g)ˣ → ℂ} {η' : P → Fin m × Bool → (ZMod g)ˣ → ℂ}
    (ht : ∀ v j, η' v (j, true) = η v j) (hf : ∀ v j, η' v (j, false) = fun z => (η v j z)⁻¹)
    {τ : P → GL (Fin r) (ZMod g) → ℂ} (h : TorusGood ι η' τ) : FullGood ω η τ := by
  choose ω' hω' he using fun v => exists_ext (hι v)
  obtain ⟨f, c, h1, h2, h3⟩ := h
  have a1 : ∀ v j, IsTameLabel (ω' v) (η v j) (c v (j, true)) := fun v j => ht v j ▸ (label_iff (he v) _ _).1 (h1 v _)
  refine FullGood.change hω hω' ⟨f, fun v j => c v (j, true), a1, ?_,
    fun v => typeChar_full_of_torus H (hω' v) (he v) (h3 v)⟩
  convert h2 using 3 with v js
  obtain ⟨j, _ | _⟩ := js
  · exact label_unique (hω' v) (label_inv (a1 v j)) (hf v j ▸ (label_iff (he v) _ _).1 (h1 v _))
  · rfl
end TorusGood
end GlobalTheory.GoodCharsCompare
