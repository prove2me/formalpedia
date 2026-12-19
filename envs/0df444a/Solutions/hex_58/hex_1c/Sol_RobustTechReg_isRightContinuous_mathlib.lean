-- Prove2me | solution 1 for RobustTechReg.isRightContinuous_mathlib
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:14:42.516797+00:00
-- url     : https://prove2.me/submissions/15303ee2-aea0-4576-a13d-f298a141c717

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

namespace RC

variable {L : TechSpace}

/-- If no level lies in `(i, i + ε)`, then some level `u > i` has no level strictly between. -/
theorem exists_gap (i : L.Lvl) (ε : ℝ) (hε : 0 < ε)
    (hno : ∀ j : L.Lvl, i < j → i + ε ≤ (j : ℝ)) (hne : ∃ j : L.Lvl, i < j) :
    ∃ u : L.Lvl, i < u ∧ ∀ j : L.Lvl, i < j → u ≤ j := by
  obtain ⟨j0, hj0⟩ := hne
  set S : Set ℝ := L.carrier ∩ Ici ((i : ℝ) + ε) with hS
  have hSc : IsCompact S := L.isCompact.inter_right isClosed_Ici
  have hSne : S.Nonempty := ⟨j0, j0.2, hno j0 hj0⟩
  have hmem := hSc.sInf_mem hSne
  refine ⟨⟨sInf S, hmem.1⟩, ?_, fun j hj => ?_⟩
  · show (i : ℝ) < sInf S
    have : (i : ℝ) + ε ≤ sInf S := hmem.2
    linarith
  · show sInf S ≤ (j : ℝ)
    exact csInf_le hSc.bddBelow ⟨j.2, hno j hj⟩

end RC
end RobustTechReg

open RobustTechReg

theorem solution {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (hF : IsRightContinuous F) :
    F.IsRightContinuous := by
  letI : TopologicalSpace L.Lvl := Preorder.topology L.Lvl
  haveI : OrderTopology L.Lvl := ⟨rfl⟩
  refine ⟨fun i => ?_⟩
  rw [Filtration.rightCont_apply]
  split_ifs with hnb
  · refine le_trans ?_ (hF i)
    refine le_iInf₂ fun ε hε => ?_
    by_cases hex : ∃ j : L.Lvl, i < j ∧ (j : ℝ) < i + ε
    · obtain ⟨j, hij, hjε⟩ := hex
      exact (iInf₂_le j hij).trans (le_iSup₂_of_le j ⟨hij.le, hjε⟩ le_rfl)
    · exfalso
      push_neg at hex
      have hne : ∃ j : L.Lvl, i < j := by
        obtain ⟨j, hj⟩ := (frequently_gt_nhds i).exists
        exact ⟨j, hj⟩
      obtain ⟨u, hiu, hu⟩ := RC.exists_gap i ε hε hex hne
      have hmem : Ioo i u ∈ 𝓝[>] i := Ioo_mem_nhdsGT hiu
      have hempty : Ioo i u = ∅ := by
        ext j
        simp only [mem_Ioo, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun hj => hu j hj
      rw [hempty] at hmem
      exact hnb.ne (empty_mem_iff_bot.1 hmem)
  · exact le_rfl

