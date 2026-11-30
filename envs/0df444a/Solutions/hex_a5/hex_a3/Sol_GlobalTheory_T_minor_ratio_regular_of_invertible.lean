-- Prove2me | solution 1 for GlobalTheory.T.minor_ratio_regular_of_invertible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:45:43.546949+00:00
-- url     : https://prove2.me/submissions/bf1f5f4f-1d9c-4bb8-9cfe-ec3fa4351b39

import Mathlib
import Definitions.hex_83.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MinorRatioRegularOfInvertible
import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ea.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MinorRatioRegularOfInvertibleStatement
import Theorems.hex_e1.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_split_of_regular_ratios


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (R : Subring K) (n r : ℕ) (A : Matrix (Fin n) (Fin r) K) (B : Matrix (Fin r) (Fin n) K) (G : Matrix (Fin r) (Fin r) K) (a : K) (k : Fin r) (J : Fin ((k : ℕ) + 1) → Fin n), (∀ j l, A j l ∈ R) → (∀ l j, B l j ∈ R) → B * A = 1 → a ≠ 0 → ((a • (A * G)).submatrix J (Fin.castLE k.2)).det ≠ 0 → (∀ l j, ((a • (A * G)).submatrix (Function.update J l j) (Fin.castLE k.2)).det / ((a • (A * G)).submatrix J (Fin.castLE k.2)).det ∈ R) → ∃ D Ee : Fin ((k : ℕ) + 1) → Fin r → K, (∀ l i, D l i ∈ R) ∧ (∀ l i, Ee l i ∈ R) ∧ (∀ l l', ∑ i, Ee l i * D l' i = if l = l' then 1 else 0) ∧ ∀ l, D l ∈ flagStep K (fun c i => G i c) ((k : ℕ) + 1) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.FlagBun.split_of_regular_ratios | exact GlobalTheory.CompanionTheory.Ar.FlagBun.split_of_regular_ratios | (intros; apply GlobalTheory.CompanionTheory.Ar.FlagBun.split_of_regular_ratios <;> assumption)
end _root_.GlobalTheory.T
