-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Optimality.overhead_to_competitive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:58.163806+00:00
-- url     : https://prove2.me/submissions/a70bf680-47c2-4751-8685-dcbbfd6571ef

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal
import Theorems.hex_64.hex_f4.Thm_CollectiveTreeExploration_Async_Optimality_lazy_reduction
import Theorems.hex_93.hex_35.Thm_CollectiveTreeExploration_Async_Optimality_potential_algorithm
import Theorems.hex_e7.hex_ff.Thm_CollectiveTreeExploration_Async_Optimality_fork_count

open scoped BigOperators
open CollectiveTreeExploration.Async
namespace CollectiveTreeExploration.Async.Optimality.OvhGlue
open LB
lemma wf_prefix {h p : List Update} (hh : WellFormed h) (hp : p <+: h) : WellFormed p :=
  fun q u hq => hh q u (hq.trans hp)
lemma width_prefix {w : ℕ} {h p : List Update} (hh : HasWidth w h) (hp : p <+: h) : HasWidth w p :=
  fun q hq => hh q (hq.trans hp)
lemma transport_nonneg (S : Finset (List ℕ)) (μ ν : List ℕ → ℝ) : 0 ≤ transport S μ ν := by
  unfold transport; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
lemma cost_nonneg (x : FracAlg) (h : List Update) : 0 ≤ cost x h := by
  unfold cost; exact Finset.sum_nonneg (fun _ _ => transport_nonneg _ _ _)
lemma cost_nil (x : FracAlg) : cost x [] = 0 := by simp [cost]
lemma depth_pos {h : List Update} (hh : WellFormed h) (hne : h ≠ []) : 1 ≤ depth h := by
  obtain ⟨u, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 := hh [] u (by simp)
  obtain ⟨hmem, hne'⟩ := h1
  have hl0 : layer [] = {[]} := by simp [layer]
  rw [hl0, Finset.mem_singleton] at hmem
  have hl1 : layer ([] ++ [u]) = applyUpdate {[]} u := by simp [layer]
  rw [hl1] at hne'
  obtain ⟨v, hv⟩ := hne'
  simp only [applyUpdate, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hv
  rcases hv with ⟨hv1, hv2⟩ | ⟨i, hi, rfl⟩
  · exact absurd (hv2.trans hmem.symm) hv1
  · have hmemT : u.1 ++ [i] ∈ treeNodes (u :: t) := by
      unfold treeNodes
      rw [Finset.mem_biUnion]
      refine ⟨1, by simp, ?_⟩
      unfold ancestors
      rw [Finset.mem_biUnion]
      refine ⟨u.1 ++ [i], ?_, ?_⟩
      · show u.1 ++ [i] ∈ layer ([u] : List Update)
        have : layer [u] = applyUpdate {[]} u := by simp [layer]
        rw [this]
        simp only [applyUpdate, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inr ⟨i, hi, rfl⟩
      · simp
    have := Finset.le_sup (f := List.length) hmemT
    unfold depth
    rw [hmem] at this
    simpa using this
end CollectiveTreeExploration.Async.Optimality.OvhGlue
open CollectiveTreeExploration.Async.Optimality CollectiveTreeExploration.Async.Optimality.OvhGlue in
theorem solution (w : ℕ) (hw : 1 ≤ w) (a b : ℝ) (hb : 0 ≤ b)
    (ha : a < 1 / ((w : ℝ) * 2 ^ (2 * w + 2))) (x : LB.FracAlg) (hx : LB.Feasible x)
    (hover : LB.HasOverhead a b x) :
    ∃ z : LB.FracAlg, LB.FeasibleW w z ∧ LB.Competitive w (16 * b + 11) z := by
  have hxW : LB.FeasibleW (2 * w) x := fun h hh _ => hx h hh
  obtain ⟨z', hz'F, hz'⟩ := potential_algorithm (2 * w) (by omega) x hxW
  apply lazy_reduction w hw (16 * b + 11) (by positivity) z' hz'F
  intro h hh hW hlazy
  by_cases hne : h = []
  · subst hne; rw [cost_nil]; positivity
  have hD : (1 : ℝ) ≤ (LB.depth h : ℝ) := by exact_mod_cast depth_pos hh hne
  obtain ⟨hcost, _⟩ := hz' h hh hW
  have hfc := fork_count (2 * w) (1 / (2 : ℝ) ^ (2 * w)) x hxW h hh hW (fun p u hpu hc => by
    have hp : p <+: h := (List.prefix_append p [u]).trans hpu
    exact (hz' p (wf_prefix hh hp) (width_prefix hW hp)).2 u.1 (hh p u hpu).1 (hlazy p u hpu hc))
  have hov := hover h hh
  have hcx := cost_nonneg x h
  set cx := LB.cost x h
  set L := (LB.numNodes h : ℝ)
  set D := (LB.depth h : ℝ)
  set P : ℝ := (2 : ℝ) ^ (2 * w) with hP
  have hPpos : 0 < P := by positivity
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL : L - 1 ≤ 2 * w * P * cx := by
    have h1 : (1 / P) * (L - 1) ≤ (((2 * w : ℕ) : ℝ)) * cx := hfc
    push_cast at h1
    rw [one_div, inv_mul_le_iff₀ hPpos] at h1
    linarith
  have ha' : a * (4 * w * P) < 1 := by
    have h4 : (w : ℝ) * 2 ^ (2 * w + 2) = 4 * w * P := by rw [hP, pow_add]; ring
    rw [h4] at ha
    have hpos : 0 < 4 * (w : ℝ) * P := by positivity
    rwa [lt_div_iff₀ hpos] at ha
  have hL0 : 0 ≤ L := by positivity
  have hcx' : cx ≤ 1 / 8 + 2 * b * D := by
    by_cases ha0 : a ≤ 0
    · have : a * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0 hL0
      nlinarith
    · push Not at ha0
      have hsmall : a * (2 * w * P) ≤ 1 / 2 := by nlinarith
      have ha16 : a ≤ 1 / 16 := by
        have : (16 : ℝ) ≤ 4 * w * P := by
          have hP4 : (4 : ℝ) ≤ P := by
            rw [hP]
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (2 * w) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        nlinarith
      have haL : a * L ≤ a + cx / 2 := by
        have : a * (L - 1) ≤ a * (2 * w * P * cx) := mul_le_mul_of_nonneg_left hL ha0.le
        nlinarith
      nlinarith
  calc LB.cost z' h ≤ 8 * cx + 3 * D := hcost
    _ ≤ (16 * b + 11) * D := by nlinarith
