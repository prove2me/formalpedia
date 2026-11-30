-- Prove2me | solution 1 for GlobalTheory.ChamberFlip.chain_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:29:34.695793+00:00
-- url     : https://prove2.me/submissions/5585d34d-8562-47a0-a7a8-993d4fb2cc63

import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolic
import Theorems.hex_7b.hex_b1.Thm_GlobalTheory_ChamberFlip_below_trans
import Theorems.hex_fd.hex_76.Thm_GlobalTheory_ChamberFlip_below_antisymm
import Theorems.hex_57.hex_58.Thm_GlobalTheory_ChamberFlip_zero_below
import Theorems.hex_96.hex_43.Thm_GlobalTheory_ChamberFlip_exists_gap
import Theorems.hex_42.hex_20.Thm_GlobalTheory_ChamberFlip_lowTop_spec
import Theorems.hex_83.hex_18.Thm_GlobalTheory_ChamberFlip_upBot_spec
import Theorems.hex_06.hex_3b.Thm_GlobalTheory_ChamberFlip_isPar_insert
import Theorems.hex_6a.hex_67.Thm_GlobalTheory_ChamberFlip_neg_self_sign
import Theorems.hex_32.hex_2f.Thm_GlobalTheory_ChamberFlip_neg_zero_sign

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.ChamberFlip
open Finset GlobalTheory.Chamber
variable {k : ℕ}
namespace GlobalTheory.ChamberFlip
theorem _root_.solution : ∀ {k : ℕ} (W : Finset (SV k)), IsPar W → ∃ f : SV k → SV k, ∀ u, u ∉ W → IsPar (insert u W) →
    f u ∉ W ∧ f u ≠ u ∧ IsPar (insert (f u) W) ∧ vec u + vec (f u) ∈ aP W ∧ f (f u) = u := by
  intro k W hW
  have hS : ∀ S ⊆ W, ∀ x ∈ S, ∀ y ∈ S, Below x y ∨ Below y x := fun S hS x hx y hy => hW.2 x (hS hx) y (hS hy)
  refine ⟨wallFlip W, fun u huW hu => ?_⟩
  have hc : ∀ w ∈ W, Below w u ∨ Below u w := fun w hw => hu.2 w (mem_insert_of_mem hw) u (mem_insert_self _ _)
  have hu0 : u ≠ 0 := fun e => hu.1 (e ▸ mem_insert_self _ _)
  obtain ⟨ha, haA⟩ := lowTop_spec (hS (lowSet W u) (filter_subset _ _))
  set a := lowTop (lowSet W u) with ha_def
  have hau : Below a u := by
    rcases mem_insert.1 ha with e | e
    · rw [e]; exact zero_below _
    · exact (mem_filter.1 e).2
  have haW : ∀ w ∈ W, Below w u → Below w a := fun w hw h => haA w (mem_filter.2 ⟨hw, h⟩)
  have hvA : vec a ∈ aP W := by
    rcases mem_insert.1 ha with e | e
    · rw [e, show vec (0 : SV k) = 0 by ext i; simp [vec]]; exact zero_mem _
    · exact Submodule.subset_span ⟨_, (mem_filter.1 e).1, rfl⟩
  have hane : a ≠ u := fun e => by
    rcases mem_insert.1 ha with e' | e'
    · exact hu0 (e.symm.trans e')
    · exact huW (e ▸ (mem_filter.1 e').1)
  obtain ⟨j, haj, huj⟩ := exists_gap hau hane
  by_cases hB : (highSet W u).Nonempty
  · obtain ⟨hb, hbB⟩ := upBot_spec hB (hS _ (filter_subset _ _))
    set b := upBot (highSet W u) with hb_def
    have hbW : b ∈ W := (mem_filter.1 hb).1
    have hub : Below u b := (mem_filter.1 hb).2
    have hbW' : ∀ w ∈ W, Below u w → Below b w := fun w hw h => hbB w (mem_filter.2 ⟨hw, h⟩)
    have hvi : ∀ i, wallFlip W u i = if u i = 0 then b i else a i := fun i => by rw [wallFlip, if_pos hB]
    generalize wallFlip W u = v at hvi ⊢
    have hua : ∀ i, u i = 0 → a i = 0 := fun i e => by
      by_contra h; exact h ((hau i h).symm.trans e)
    obtain ⟨i, hui, hbi⟩ := exists_gap hub (fun e => huW (e ▸ hbW))
    have hvi1 : v i = b i := by rw [hvi, if_pos hui]
    have hvj : v j = a j := by rw [hvi, if_neg huj]
    have hv0 : v ≠ 0 := fun e => hbi (by rw [← hvi1, e]; rfl)
    have hvu : v ≠ u := fun e => hbi (by rw [← hvi1, e, hui])
    have hva : v ≠ a := fun e => hbi (by rw [← hvi1, e, hua i hui])
    have hvb' : v ≠ b := fun e => huj (by rw [← hub j huj, ← e, hvj, haj])
    have hav : Below a v := fun i hi => by rw [hvi, if_neg (by rw [hau i hi]; exact hi)]
    have hvb : Below v b := fun i hi => by
      by_cases e : u i = 0
      · rw [hvi, if_pos e] at hi ⊢
      · have e2 : v i = a i := by rw [hvi, if_neg e]
        rw [e2] at hi ⊢; rw [hub i e, hau i hi]
    have hcv : ∀ w ∈ W, Below w v ∨ Below v w := fun w hw => (hc w hw).imp
      (fun h => below_trans (haW w hw h) hav) (fun h => below_trans hvb (hbW' w hw h))
    have hvW : v ∉ W := fun hv => (hc v hv).elim (fun h => hva (below_antisymm (haW v hv h) hav))
      (fun h => hvb' (below_antisymm hvb (hbW' v hv h)))
    have key : ∀ i, (u i : ℝ) + v i = a i + b i := fun i => by
      by_cases e : u i = 0
      · rw [hvi, if_pos e, e, hua i e]
      · rw [hvi, if_neg e, hub i e, add_comm]
    have hsum : vec u + vec v = vec a + vec b := by ext i; simpa [vec] using key i
    have hL : lowSet W v = lowSet W u := filter_congr fun w hw => ⟨fun h => (hc w hw).resolve_right
      (fun h' => hvW (by rw [← below_antisymm h (below_trans hvb (hbW' w hw h'))]; exact hw)),
      fun h => below_trans (haW w hw h) hav⟩
    have hH : highSet W v = highSet W u := filter_congr fun w hw => ⟨fun h => (hc w hw).resolve_left
      (fun h' => hvW (by rw [below_antisymm h (below_trans (haW w hw h') hav)]; exact hw)),
      fun h => below_trans hvb (hbW' w hw h)⟩
    refine ⟨hvW, hvu, isPar_insert hW hv0 hcv, hsum ▸ add_mem hvA (Submodule.subset_span ⟨b, hbW, rfl⟩), ?_⟩
    funext i
    rw [wallFlip, hH, hL, if_pos hB]
    show (if v i = 0 then b i else a i) = u i
    by_cases e : u i = 0
    · have ev : v i = b i := by rw [hvi, if_pos e]
      rw [ev, e]
      by_cases eb : b i = 0
      · rw [if_pos eb, eb]
      · rw [if_neg eb, hua i e]
    · have ev : v i = a i := by rw [hvi, if_neg e]
      rw [ev]
      by_cases ea : a i = 0
      · rw [if_pos ea, hub i e]
      · rw [if_neg ea]; exact (hau i ea).symm
  · have hall : ∀ w ∈ W, Below w u := fun w hw =>
      (hc w hw).resolve_right (fun h => hB ⟨w, mem_filter.2 ⟨hw, h⟩⟩)
    have hvi : ∀ i, wallFlip W u i = if a i = 0 then -u i else a i := fun i => by rw [wallFlip, if_neg hB]
    generalize wallFlip W u = v at hvi ⊢
    have hav : Below a v := fun i hi => by rw [hvi, if_neg hi]
    have hvj : v j = -u j := by rw [hvi, if_pos haj]
    have hv0 : v ≠ 0 := fun e => huj (neg_zero_sign _ (hvj.symm.trans (congrFun e j)))
    have hvu : v ≠ u := fun e => huj (neg_self_sign _ (hvj.symm.trans (congrFun e j)))
    have hva : v ≠ a := fun e => huj (neg_zero_sign _ (hvj.symm.trans ((congrFun e j).trans haj)))
    have hwv : ∀ w ∈ W, Below w v := fun w hw => below_trans (haW w hw (hall w hw)) hav
    have hvW : v ∉ W := fun hv => hva (below_antisymm (haW v hv (hall v hv)) hav)
    have key : ∀ i, (u i : ℝ) + v i = 2 * a i := fun i => by
      by_cases ea : a i = 0
      · rw [hvi, if_pos ea, ea]; simp
      · rw [hvi, if_neg ea, ← hau i ea]; ring
    have hsum : vec u + vec v = (2 : ℝ) • vec a := by ext i; simpa [vec] using key i
    have hL : lowSet W v = lowSet W u := filter_congr fun w hw => iff_of_true (hwv w hw) (hall w hw)
    have hH : highSet W v = highSet W u := filter_congr fun w hw => iff_of_false
      (fun h => hvW (by rw [below_antisymm h (hwv w hw)]; exact hw)) (fun h => hB ⟨w, mem_filter.2 ⟨hw, h⟩⟩)
    have hB' : ¬ (highSet W v).Nonempty := hH ▸ hB
    refine ⟨hvW, hvu, isPar_insert hW hv0 fun w hw => .inl (hwv w hw), hsum ▸ Submodule.smul_mem _ _ hvA, ?_⟩
    funext i
    rw [wallFlip, if_neg hB', hL]
    show (if a i = 0 then -v i else a i) = u i
    by_cases ea : a i = 0
    · rw [if_pos ea, hvi, if_pos ea, neg_neg]
    · rw [if_neg ea]; exact (hau i ea).symm
end GlobalTheory.ChamberFlip
