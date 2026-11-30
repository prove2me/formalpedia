-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WittFrame.block_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T13:58:33.41902+00:00
-- url     : https://prove2.me/submissions/10114702-37c0-4d7c-9cc5-7ab353869d49

import Mathlib
import Definitions.hex_53.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryExtensionOfBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WittFrame
namespace GlobalTheory.CompanionTheory.WittFrame
theorem _root_.solution {D m : ℕ} (b b' : Matrix (Fin D) (Fin D) ℂ) (t : Matrix (Fin m) (Fin m) ℂ)
    (hb : b.BlockTriangular id) (ht : t.BlockTriangular id)
    (hb' : ∀ x y, x < y → b' x y = 0) (p q : FrameIdx D m) (hqp : q < p) :
    (fromBlocks b 0 0 (fromBlocks t 0 0 b')) (frameEquiv D m p) (frameEquiv D m q) = 0 := by
  obtain ⟨p, rfl⟩ := toLex.surjective p
  obtain ⟨q, rfl⟩ := toLex.surjective q
  rcases p with a | u <;> rcases q with c | v
  · have h : c < a := Sum.Lex.inl_lt_inl_iff.1 hqp
    simpa [frameEquiv] using hb h
  · exact absurd hqp Sum.Lex.not_inr_lt_inl
  · simp [frameEquiv]
  · have h : v < u := Sum.Lex.inr_lt_inr_iff.1 hqp
    obtain ⟨u, rfl⟩ := toLex.surjective u
    obtain ⟨v, rfl⟩ := toLex.surjective v
    rcases u with a | u <;> rcases v with c | v
    · have h' : c < a := Sum.Lex.inl_lt_inl_iff.1 h
      simpa [frameEquiv] using ht h'
    · exact absurd h Sum.Lex.not_inr_lt_inl
    · simp [frameEquiv]
    · have h' : v < u := Sum.Lex.inr_lt_inr_iff.1 h
      have h'' : OrderDual.ofDual u < OrderDual.ofDual v := h'
      simpa [frameEquiv] using hb' _ _ h''
end GlobalTheory.CompanionTheory.WittFrame
