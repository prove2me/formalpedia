-- Prove2me | solution 1 for UpperTheory.GalN.V.WinC.of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:19:14.176561+00:00
-- url     : https://prove2.me/submissions/b31af0cb-85f0-4fcc-9cef-0faf50b6fd04

import Mathlib
import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
namespace UpperTheory.GalN.V
namespace WinC
theorem _root_.solution {c s : ℝ} {B : Multiset ℂ} {f : ℕ} (hf : 1 ≤ f) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : WinC (c ^ f) (s ^ f) (B.map (· ^ f))) : WinC c s B := by
  obtain ⟨h1, h2⟩ := h
  have hf0 : f ≠ 0 := by omega
  refine ⟨fun b hb => ?_, ?_⟩
  · have key := h1 (b ^ f) (Multiset.mem_map_of_mem (· ^ f) hb)
    rw [norm_pow, ← mul_pow, ← mul_pow] at key
    exact ⟨lt_of_pow_lt_pow_left₀ f (mul_nonneg hs (norm_nonneg b)) key.1,
      lt_of_pow_lt_pow_left₀ f (mul_nonneg hs hc) key.2⟩
  · rw [Multiset.prod_map_pow, Multiset.map_id', norm_pow, Multiset.card_map, ← pow_mul,
      mul_comm, pow_mul] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg hc _) hf0).mp h2
end WinC
end UpperTheory.GalN.V
