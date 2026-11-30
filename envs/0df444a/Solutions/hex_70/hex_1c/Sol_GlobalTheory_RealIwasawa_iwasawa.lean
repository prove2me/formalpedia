-- Prove2me | solution 1 for GlobalTheory.RealIwasawa.iwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:42.455792+00:00
-- url     : https://prove2.me/submissions/feab249c-da1e-4da7-99f3-db1e179a2e5f

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Theorems.hex_ee.hex_48.Thm_GlobalTheory_RealIwasawa_exists_stab_mul_compact
import Theorems.hex_17.hex_b7.Thm_GlobalTheory_RealIwasawa_exists_unip_mul_levi
import Theorems.hex_69.hex_6b.Thm_GlobalTheory_RealIwasawa_eq_one_of_mul_mem_compact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.RealIwasawa
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ) (j : Fin a → ℕ)
    (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), IsIsoFlag ε j W →
    (∀ g : Formalism.REAL.UJ ε, ∃ u ∈ flagN ε W, ∃ m ∈ flagM ε W, ∃ k ∈ maxK ε, g = u * m * k) ∧
      ∀ u ∈ flagN ε W, ∀ m ∈ flagM ε W, u * m ∈ maxK ε → u = 1 := by
  intro n ε a j W hW
  refine ⟨fun g => ?_, eq_one_of_mul_mem_compact hW⟩
  obtain ⟨k, hk, hp⟩ := exists_stab_mul_compact hW g
  obtain ⟨m, hm, hu⟩ := exists_unip_mul_levi hW _ hp
  exact ⟨_, hu, m, hm, k, hk, by group⟩
end GlobalTheory.RealIwasawa
