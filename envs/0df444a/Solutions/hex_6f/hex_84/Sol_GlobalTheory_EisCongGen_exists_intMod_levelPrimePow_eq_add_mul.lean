-- Prove2me | solution 1 for GlobalTheory.EisCongGen.exists_intMod_levelPrimePow_eq_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:09:53.208173+00:00
-- url     : https://prove2.me/submissions/5c612bb2-a5ae-4fc9-8223-269c4327d4c2

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
import Definitions.hex_3b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntModLevelPrimePowEqAddMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois GlobalTheory.EisCong
open GlobalTheory GlobalTheory.EisCongGen
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime]
namespace GlobalTheory.EisCongGen
theorem _root_.solution {N : ℕ} (n : ℕ) (a x : ℤ) (h : a ≡ N * x [ZMOD (p : ℤ) ^ (n + 1)]) :
    ∃ s : ℤ, a % ((N * p ^ (n + 1) : ℕ) : ℤ) = N * x + s * (p : ℤ) ^ (n + 1) := by
  have h1 : a % ((N * p ^ (n + 1) : ℕ) : ℤ) ≡ a [ZMOD (N : ℤ) * (p : ℤ) ^ (n + 1)] := by
    have := Int.mod_modEq a ((N * p ^ (n + 1) : ℕ) : ℤ)
    push_cast at this ⊢
    exact this
  have h2 := (h1.of_mul_left _).trans h
  obtain ⟨s, hs⟩ := h2.symm.dvd
  exact ⟨s, by linear_combination hs⟩
end GlobalTheory.EisCongGen
