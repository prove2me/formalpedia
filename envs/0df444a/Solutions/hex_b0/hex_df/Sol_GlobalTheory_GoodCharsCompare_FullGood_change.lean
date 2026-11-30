-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.FullGood.change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:21:15.58924+00:00
-- url     : https://prove2.me/submissions/5fa9802f-dc09-4f63-a0fb-df39d7589a0c

import Mathlib
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFamilyOfRealised
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6d.hex_a2.Thm_GlobalTheory_GoodCharsCompare_exists_beta
import Theorems.hex_83.hex_f3.Thm_GlobalTheory_GoodCharsCompare_exists_tr
import Theorems.hex_78.hex_02.Thm_GlobalTheory_GoodCharsCompare_exists_unit_of_pow
import Theorems.hex_20.hex_d9.Thm_GlobalTheory_GoodCharsCompare_isGood_tr
import Theorems.hex_a4.hex_6d.Thm_GlobalTheory_GoodCharsCompare_isTypeChar_tr
import Theorems.hex_0e.hex_f0.Thm_GlobalTheory_GoodCharsCompare_unit_pow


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
namespace FullGood
theorem _root_.solution {ω ω' : P → Fbar g →*₀ ℂ} (hω : ∀ v, Function.Injective (ω v))
    (hω' : ∀ v, Function.Injective (ω' v)) {η : P → Fin m → (ZMod g)ˣ → ℂ} {τ : P → GL (Fin r) (ZMod g) → ℂ}
    (h : FullGood ω' η τ) : FullGood ω η τ := by
  obtain ⟨f, c, h1, h2, h3⟩ := h
  choose β hβ using fun v => exists_beta (hω v) (hω' v)
  choose f' hf' using fun v => exists_tr (β v) _ (f v) (h2.1 v).1 rfl
  choose c' hc' using fun v j => exists_unit_of_pow (y := β v (algebraMap (ZMod g) (Fbar g) (c v j)))
    (by rw [← map_pow, unit_pow, map_one])
  refine ⟨f', c', fun v j z => ?_, isGood_tr β hf' (fun v js => ?_) h2,
    fun v => isTypeChar_tr (hβ v) (h2.1 v).2.2 (hf' v) (h3 v)⟩
  · rw [h1 v j z, hβ v 1 one_pos _ _ (unit_pow _) (unit_pow _), hc']
  · split_ifs
    · exact hc' v js.1
    · rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, map_inv₀, hc']
end FullGood
end GlobalTheory.GoodCharsCompare
