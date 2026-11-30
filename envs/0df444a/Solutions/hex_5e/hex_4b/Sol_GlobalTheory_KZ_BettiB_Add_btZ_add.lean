-- Prove2me | solution 1 for GlobalTheory.KZ.BettiB.Add.btZ_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:26.267105+00:00
-- url     : https://prove2.me/submissions/ef4c88d1-102d-4aca-b627-98b730d00943

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_42.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicAdd
import Theorems.hex_f0.hex_23.Thm_GlobalTheory_KZ_BettiB_Add_mem_gamma_of_dvd
import Theorems.hex_35.hex_b6.Thm_GlobalTheory_KZ_BettiB_Add_kum_add
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB GlobalTheory.KZ.BettiB.Add
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.BettiB.Add
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime]
    (b b' : X.Fn l) (c c' : Gam N l → MvPolynomial (Fin 2) ℤ_[l]),
    BtZ X N l b c → BtZ X N l b' c' → BtZ X N l (b + b') (c + c') := by
  intro Ω _ _ ε X N l _ b b' c c' h h' n u
  obtain ⟨χ, hχ, M, hM, hδ⟩ := h n u
  obtain ⟨χ', hχ', M', hM', hδ'⟩ := h' n u
  refine ⟨χ + χ', kum_add X l n hχ hχ', M * M', Nat.mul_pos hM hM', fun δ hδM => ?_⟩
  have e1 := hδ δ (mem_gamma_of_dvd (dvd_mul_right M M') hδM)
  have e2 := hδ' δ (mem_gamma_of_dvd (dvd_mul_left M' M) hδM)
  simp only [Pi.add_apply, map_add]
  rw [e1, e2]
end GlobalTheory.KZ.BettiB.Add
