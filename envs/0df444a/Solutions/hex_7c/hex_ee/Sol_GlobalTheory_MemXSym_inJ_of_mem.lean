-- Prove2me | solution 1 for GlobalTheory.MemXSym.inJ_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:43:32.470337+00:00
-- url     : https://prove2.me/submissions/b8c547d7-3a7b-441f-a7d7-b26acbca1639

import Definitions.hex_b2.hex_3a.Def_Formalism_LocalToGlobal_Columns_LevGSym
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetSym
import Definitions.hex_5f.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_JoinForms
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_dd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoarseLast
import Theorems.hex_2f.hex_ea.Thm_GlobalTheory_MemXSym_facts
import Theorems.hex_72.hex_71.Thm_GlobalTheory_MemXSym_coarse_last
import Theorems.hex_d4.hex_2c.Thm_Formalism_L2_Col_mem_btG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
open GlobalTheory GlobalTheory.MemXSym
open Formalism.L2.Forms
variable {κ : Type} [Field κ]
namespace GlobalTheory.MemXSym
theorem _root_.solution {n k r t m rS : ℕ} (h : r ≤ n) (hr : r = k + 2 * rS + 1) (ht : 0 < t) (hn : n = r + m * t + 1)
    {M : GL (Fin n) κ} (hM : M ∈ HXmsym κ n k r t m rS h) : InJSym k rS t true (M : Matrix (Fin n) (Fin n) κ) := by
  obtain ⟨hJ, hF⟩ := Subgroup.mem_inf.mp hM
  have hF' : ∀ i j : Fin n, j.val = r + m * t → (M : Matrix (Fin n) (Fin n) κ) i j = (1 : Matrix (Fin n) (Fin n) κ) i j := hF
  obtain ⟨hB, h0⟩ := mem_HPar.mp hJ
  have hkr : k + rS ≤ r := by omega
  rw [mem_HPsymF_iff hkr] at h0
  obtain ⟨p1, p2, p3⟩ := h0
  refine ⟨fun x y hxy => ?_, fun x hx => ?_, fun x y hx hy => ?_, fun _ x y hy => ?_⟩
  · rcases facts hr ht hn x.val x.2 with ⟨hx, cx, lx, sx⟩ | ⟨hx, lx, cx⟩ <;>
      rcases facts hr ht hn y.val y.2 with ⟨hy, cy, ly, sy⟩ | ⟨hy, ly, cy⟩
    · rw [lx, ly] at hxy
      exact p1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · exfalso; omega
    · exact (mem_btG.mp hB) x y (by omega)
    · exact (mem_btG.mp hB) x y (by omega)
  · exact p2 ⟨x, by unfold rSym at hx; omega⟩
  · exact p3 ⟨x, by omega⟩ ⟨y, by omega⟩ hx hy
  · have hy' : y.val = r + m * t := by omega
    constructor
    · rw [hF' x y hy', Matrix.one_apply]
    · by_cases hxy : x = y
      · subst hxy; rw [hF' x x hy', Matrix.one_apply]
      · rw [if_neg hxy]
        apply (mem_btG.mp hB) y x
        have hx1 : x.val < r + m * t := by
          have := x.2; have : x.val ≠ y.val := fun e => hxy (Fin.ext e); omega
        rw [hy']
        exact coarse_last hx1
end GlobalTheory.MemXSym
