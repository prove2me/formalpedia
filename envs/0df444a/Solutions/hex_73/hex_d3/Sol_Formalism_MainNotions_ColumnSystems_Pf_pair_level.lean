-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pair_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:20:02.769119+00:00
-- url     : https://prove2.me/submissions/46d042b6-3679-4bec-afb2-2103ac511ac8

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Theorems.hex_1b.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_top
import Theorems.hex_25.hex_8f.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_deg_E
import Theorems.hex_4a.hex_39.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_deg_U
import Theorems.hex_61.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_segment_chain_degree_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (p : ℕ) {s r : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ)
    (rz ry : Fin s → Fin (r + 1) → ℕ) (A : ℕ) (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ) (jp : ℕ)
    (hP : IsPair A (fun i => coarseA p S (digitBlock rz ry) i) (fun i => coarseC p S aTop (digitBlock rz ry) i) mu lam)
    (hjp : jp ≤ S.bPlus) :
    (blockData p S aTop aPlus m
        (pairBlock S rz ry (fun i => coarseA p S (digitBlock rz ry) i) mu lam jp)).LevelOK
        (pairLevel S (fun i => coarseA p S (digitBlock rz ry) i) mu) jp := by
  set Ai : Fin s → ℕ := fun i => coarseA p S (digitBlock rz ry) i with hAi
  set Ci : Fin s → ℕ := fun i => coarseC p S aTop (digitBlock rz ry) i with hCi
  set b := pairBlock S rz ry Ai mu lam jp with hb
  refine ⟨fun l => ?_, le_min ?_ hjp⟩
  · have hl : l.val < s - S.sigma := l.2
    obtain ⟨-, -, t3, -, t5, t6, -, -⟩ := pair_top hP.1 (uTop S l)
    have hσ : ¬ (uTop S l).val < S.sigma := by show ¬ S.sigma + l.val < S.sigma; omega
    have e1 := segment_chain_degree_even p S aTop b
      ((blockData p S aTop aPlus m b).letterAt ((blockData p S aTop aPlus m b).T.pos l)) (uTop S l)
      (by show min (2 * (S.sigma + l.val)) (2 * s + 1 - 1) = 2 * (S.sigma + l.val); omega)
    have e2 := chain_deg_E p S aTop b
      ((blockData p S aTop aPlus m b).letterAt ((blockData p S aTop aPlus m b).T.pos l + 1)) (uTop S l)
      (by show min (2 * (S.sigma + l.val) + 1) (2 * s + 1 - 1) = 2 * (S.sigma + l.val) + 1; omega)
    rw [if_neg hσ] at e1 e2
    have eO : pairO mu Ai (uTop S l) = pairW mu (uTop S l).val + pairSg mu Ai (uTop S l) := by unfold pairSg; ring
    have n5 := Int.toNat_of_nonneg t5
    have g1 : pairLevel S Ai mu l ≤ b.o (uTop S l) := by
      show (pairSg mu Ai (uTop S l)).toNat ≤ (if (uTop S l).val < S.sigma then 0 else (pairO mu Ai (uTop S l)).toNat)
      rw [if_neg hσ]
      have := Int.toNat_of_nonneg (show 0 ≤ pairO mu Ai (uTop S l) by rw [eO]; omega)
      omega
    have g2 : pairLevel S Ai mu l ≤ coarseC p S aTop b (uTop S l) := by
      show (pairSg mu Ai (uTop S l)).toNat ≤ Ci (uTop S l)
      omega
    exact ⟨le_of_le_of_eq g1 e1.symm, le_of_le_of_eq g2 e2.symm⟩
  · have e := chain_deg_U p S aTop b (blockData p S aTop aPlus m b).uPos rfl
    exact le_of_le_of_eq (Nat.le_add_left jp _) e.symm
end Formalism.MainNotions.ColumnSystems.Pf
