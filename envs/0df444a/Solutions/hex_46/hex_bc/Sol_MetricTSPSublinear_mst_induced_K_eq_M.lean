-- Prove2me | solution 1 for MetricTSPSublinear.mst_induced_K_eq_M
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:53:10.055515+00:00
-- url     : https://prove2.me/submissions/64353627-c30b-4fb2-aebf-0a4e2b3d539e

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_d9.hex_01.Def_DoublingMST_IsMSTOf
import Definitions.hex_40.hex_93.Def_MTSPR_MATH1
import Theorems.hex_d2.hex_85.Thm_MetricTSPSublinear_claim_3_2
import Theorems.hex_9e.hex_a6.Thm_MetricTSPSublinear_dominated_shortening_le_cutLP

open MetricTSPSublinear

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (E : Finset (Sym2 (Fin n))) (hE : DoublingMST.IsMSTOf d Finset.univ E)
    (hind : ∀ u v, treeDist E (DoublingMST.edgeCost d) u v = d u v) :
    cutLP d Finset.univ = DoublingMST.mstWeight d ∧ DoublingMST.mstWeight d = DoublingMST.treeWeight d E := by
  obtain ⟨hsp, -, hmin⟩ := hE
  have hM : DoublingMST.mstWeight d = DoublingMST.treeWeight d E := by
    unfold DoublingMST.mstWeight
    apply le_antisymm
    · apply csInf_le
      · refine ⟨DoublingMST.treeWeight d E, ?_⟩
        rintro t ⟨T', hT', rfl⟩
        exact hmin T' hT' (Finset.subset_univ _)
      · exact ⟨E, hsp, rfl⟩
    · refine le_csInf ⟨DoublingMST.treeWeight d E, E, hsp, rfl⟩ ?_
      rintro t ⟨T', hT', rfl⟩
      exact hmin T' hT' (Finset.subset_univ _)
  refine ⟨?_, hM⟩
  have hnn : ∀ x y, 0 ≤ d x y := by
    intro x y
    obtain ⟨h0, hs, ht⟩ := hd
    have := ht x y x
    rw [(h0 x x).2 rfl, hs y x] at this; linarith
  have hcost : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e using Sym2.ind with
    | _ a b => simp only [DoublingMST.edgeCost, Sym2.lift_mk]; exact le_min (hnn a b) (hnn b a)
  apply le_antisymm (claim_3_2 d hd).2
  rw [hM]
  exact dominated_shortening_le_cutLP d hd E (fun e he => MTSPPK.not_isDiag_of_isForest hsp.2 he)
    (MTSPPK.isAcyclic_of_isForest hsp.2) _ (fun e _ => hcost e) (fun u v => (hind u v).le)
