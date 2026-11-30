-- Prove2me | solution 1 for SPGT.crst_16_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:38.302037+00:00
-- url     : https://prove2.me/submissions/546c317c-6ce1-4764-a4a0-408b563d16cc

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Theorems.hex_aa.hex_d4.Thm_SPGT_S16_optimal_claim1
import Theorems.hex_91.hex_13.Thm_SPGT_S16_optimal_bsp

open StrongPerfectGraph.Main SPGT SPGT.S16

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (hW : ContainsOddWheel G) : AdmitsBalancedSkewPartition G := by
  classical
  have hle : ∀ Y : Set V, Y.ncard ≤ Fintype.card V := fun Y => by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ Y)
  obtain ⟨cl0, Y0, h0⟩ := hW
  have hex1 : ∃ d, ∃ cl Y, IsOddWheel G cl Y ∧ Fintype.card V - Y.ncard = d :=
    ⟨_, cl0, Y0, h0, rfl⟩
  set d0 := Nat.find hex1 with hd0
  have hex2 : ∃ e, ∃ cl Y, IsOddWheel G cl Y ∧ Fintype.card V - Y.ncard = d0 ∧
      arcCount G cl Y 0 cl.length = e := by
    obtain ⟨cl, Y, h, hY⟩ := Nat.find_spec hex1
    exact ⟨_, cl, Y, h, hY, rfl⟩
  obtain ⟨cl, Y, hcY, hYd, hYe⟩ := Nat.find_spec hex2
  have hopt : IsOddWheel G cl Y ∧ ∀ (cl' : List V) (Y' : Set V), IsOddWheel G cl' Y' →
      Y'.ncard ≤ Y.ncard ∧ (Y'.ncard = Y.ncard →
        arcCount G cl Y 0 cl.length ≤ arcCount G cl' Y' 0 cl'.length) := by
    refine ⟨hcY, fun cl' Y' h' => ?_⟩
    have h1 : d0 ≤ Fintype.card V - Y'.ncard := Nat.find_min' hex1 ⟨cl', Y', h', rfl⟩
    have hY' := hle Y'
    have hY := hle Y
    refine ⟨by omega, fun heq => ?_⟩
    rw [hYe]
    exact Nat.find_min' hex2 ⟨cl', Y', h', by omega, rfl⟩
  exact optimal_bsp G hG cl Y hopt (fun v hvC hvY hvc u hu w hw hvu hvw huw hnadj =>
    optimal_claim1 G hG cl Y hopt v hvC hvY hvc u w hu hw hvu hvw huw hnadj)
