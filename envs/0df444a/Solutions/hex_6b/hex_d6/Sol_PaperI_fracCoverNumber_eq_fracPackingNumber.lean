-- Prove2me | solution 1 for PaperI.fracCoverNumber_eq_fracPackingNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:56:25.139629+00:00
-- url     : https://prove2.me/submissions/51870de1-af38-4165-919a-33c1b0eaeff0

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_a4.hex_69.Thm_PaperI_exists_mem_edgesIn
public import Theorems.hex_c5.hex_07.Thm_PaperI_packing_le_cover
public import Theorems.hex_5e.hex_87.Thm_PaperI_isFracTriangleCover_one
public import Theorems.hex_d4.hex_79.Thm_ErdosPaperI_FiniteLP_covering_packing_duality
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace PaperI
theorem _root_.solution : fracCoverNumber G = fracPackingNumber G := by
  set A : G.edgeFinset → G.cliqueFinset 3 → ℝ :=
    fun e t => if (e : Sym2 V) ∈ edgesIn G t then 1 else 0 with hA
  have hA0 : ∀ e t, 0 ≤ A e t := fun e t => by simp only [hA]; split_ifs <;> norm_num
  have hcol : ∀ t, ∃ e, 0 < A e t := by
    intro t
    obtain ⟨e, he⟩ := exists_mem_edgesIn G t.2
    exact ⟨⟨e, (mem_filter.mp he).1⟩, by simp [hA, he]⟩
  obtain ⟨w0, hw0, hload, hval⟩ := FiniteLP.covering_packing_duality A (fun _ => 1) hA0
    (fun _ => zero_le_one) hcol
  set S0 := {v : ℝ | ∃ x : G.edgeFinset → ℝ, (∀ e, 0 ≤ x e) ∧
    (∀ t, 1 ≤ ∑ e, A e t * x e) ∧ v = ∑ e, (fun _ => (1 : ℝ)) e * x e} with hS0
  set W : Finset V → ℝ := fun t => if h : t ∈ G.cliqueFinset 3 then w0 ⟨t, h⟩ else 0 with hW
  have hWval : ∑ t ∈ G.cliqueFinset 3, W t = ∑ t, w0 t := by
    rw [← Finset.sum_coe_sort]
    exact sum_congr rfl fun t _ => by simp only [hW]; rw [dif_pos t.2]
  have hWpack : IsFracTrianglePacking G W := by
    refine ⟨fun t => ?_, fun e he => ?_⟩
    · simp only [hW]; split_ifs <;> simp [hw0]
    · refine le_trans (le_of_eq ?_) (hload ⟨e, he⟩)
      rw [sum_filter, ← Finset.sum_coe_sort]
      refine sum_congr rfl fun t _ => ?_
      simp only [hA, hW, dif_pos t.2]
      split_ifs <;> simp
  have hS0ne : S0.Nonempty := by
    refine ⟨_, fun _ => 1, fun _ => zero_le_one, fun t => ?_, rfl⟩
    obtain ⟨e, he⟩ := hcol t
    refine le_trans ?_ (single_le_sum (fun e _ => mul_nonneg (hA0 e t) zero_le_one)
      (mem_univ e))
    have : A e t = 1 := by
      simp only [hA] at he ⊢; split_ifs at he ⊢ <;> simp_all
    simp [this]
  have hcover : fracCoverNumber G = ∑ t, w0 t := by
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
      ⟨_, fun _ => 1, isFracTriangleCover_one G, rfl⟩ ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      rw [← hWval]
      exact packing_le_cover G hWpack hy
    · intro b hb
      rw [hval] at hb
      obtain ⟨_, ⟨x, hx0, hxcov, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS0ne hb
      set y : Sym2 V → ℝ := fun e => if h : e ∈ G.edgeFinset then x ⟨e, h⟩ else 0 with hy
      have hyval : ∑ e, y e = ∑ e, x e := by
        rw [← sum_subset (subset_univ G.edgeFinset) fun e _ he => by
            simp only [hy]; rw [dif_neg he], ← Finset.sum_coe_sort]
        exact sum_congr rfl fun e _ => by simp only [hy]; rw [dif_pos e.2]
      refine ⟨∑ e, y e, ⟨y, ⟨fun e => ?_, fun t ht => ?_⟩, rfl⟩, ?_⟩
      · simp only [hy]; split_ifs <;> simp [hx0]
      · refine le_trans (hxcov ⟨t, ht⟩) (le_of_eq ?_)
        have hsub : edgesIn G t ⊆ G.edgeFinset := filter_subset _ _
        have hsum : ∑ e ∈ edgesIn G t, y e =
            ∑ e ∈ G.edgeFinset, if e ∈ edgesIn G t then y e else 0 := by
          rw [sum_ite_mem, inter_eq_right.mpr hsub]
        rw [hsum, ← Finset.sum_coe_sort G.edgeFinset]
        refine sum_congr rfl fun e _ => ?_
        simp only [hA, hy, dif_pos e.2]
        split_ifs <;> simp
      · simpa [hyval] using hlt
  rw [hcover]
  have hgr : IsGreatest {s | ∃ w, IsFracTrianglePacking G w ∧
      s = ∑ t ∈ G.cliqueFinset 3, w t} (∑ t, w0 t) := by
    refine ⟨⟨W, hWpack, hWval.symm⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [← hcover]
    refine le_csInf ⟨_, fun _ => 1, isFracTriangleCover_one G, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact packing_le_cover G hw hy
  exact hgr.csSup_eq.symm
end PaperI
