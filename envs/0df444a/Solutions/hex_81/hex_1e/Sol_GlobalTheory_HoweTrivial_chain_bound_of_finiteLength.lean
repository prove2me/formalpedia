-- Prove2me | solution 1 for GlobalTheory.HoweTrivial.chain_bound_of_finiteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:12.130999+00:00
-- url     : https://prove2.me/submissions/73fcafc0-028e-4aea-bf2e-07bf60c66b85

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_49.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainBoundedAndSupProper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweTrivial
namespace GlobalTheory.HoweTrivial
theorem _root_.solution {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) :
    ∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule R M), StrictMono N → m ≤ L := by
  obtain ⟨h1, h2⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 h
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.1 (Module.length_ne_top (R := R) (M := M))
  refine ⟨l + 1, fun m N hN => ?_⟩
  rcases m with _ | m
  · omega
  have h3 := Order.LTSeries.length_le_krullDim (LTSeries.mk m N hN)
  rw [← Module.coe_length, ← hl] at h3
  have h4 : m ≤ l := by exact_mod_cast h3
  omega
end GlobalTheory.HoweTrivial
