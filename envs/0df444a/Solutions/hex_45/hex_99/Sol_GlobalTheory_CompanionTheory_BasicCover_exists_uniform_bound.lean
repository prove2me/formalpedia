-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BasicCover.exists_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:10:18.976123+00:00
-- url     : https://prove2.me/submissions/ea5b1ae6-9cda-40e9-8f7a-a6d01c5c926d

import Mathlib
import Definitions.hex_92.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModules

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasicCover
namespace GlobalTheory.CompanionTheory.BasicCover
theorem _root_.solution {J : Type} [Finite J] (P : J → ℕ → Prop)
    (mono : ∀ j n m, n ≤ m → P j n → P j m) (h : ∀ j, ∃ n, P j n) : ∃ N, ∀ j, P j N := by
  classical
  cases nonempty_fintype J
  choose n hn using h
  exact ⟨∑ j, n j, fun j => mono j _ _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (hn j)⟩
end GlobalTheory.CompanionTheory.BasicCover
