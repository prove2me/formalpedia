-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:37:57.069113+00:00
-- url     : https://prove2.me/submissions/b91e8dc1-ee92-45ee-9509-0f2dc47fa4dc

import Mathlib
import Definitions.hex_dc.hex_e6.Def_HypergraphUnreliability_FPRAS_Hypergraph
import Definitions.hex_dc.hex_01.Def_HypergraphUnreliability_FPRAS_JumpChain
import Definitions.hex_c4.hex_f7.Def_HypergraphUnreliability_FPRAS_Contraction

noncomputable section

open scoped BigOperators Classical
namespace HypergraphUnreliability.FPRAS

open LabeledHypergraph

namespace L41

variable {n : ℕ} {E : Type}

lemma rep_fix {x : MarkedState n} {a : Fin n} (ha : a ∈ MarkedState.reps x) : x.1 a = a := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ha
  exact x.2 v

/-- A representative that lies among the endpoints of `e` but is not the head of the copy `c`
is deleted by the contraction. -/
lemma not_mem_reps_contract (H : LabeledHypergraph n E) (x : MarkedState n) (e : E) (c : Bool)
    {a : Fin n} (ha : a ∈ H.endpoints x e)
    (hne : ∀ h : (H.endpoints x e).Nonempty, headOf (H.endpoints x e) h c ≠ a) :
    a ∉ MarkedState.reps (H.contract x e c) := by
  intro hmem
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
  simp only [contract] at hv
  split_ifs at hv with h1
  · exact hne _ hv
  · exact h1 (hv ▸ ha)

lemma crosses_mem_endpoints (H : LabeledHypergraph n E) (x : MarkedState n) (e : E) {a : Fin n}
    (hcr : H.Crosses e (MarkedState.block x a)) :
    a ∈ H.endpoints x e ∧ ∃ u ∈ H.endpoints x e, u ≠ a := by
  obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := hcr
  rw [Finset.mem_inter] at hv
  rw [Finset.mem_sdiff] at hu
  have hva : x.1 v = a := by simpa [MarkedState.block] using hv.2
  have hua : x.1 u ≠ a := by simpa [MarkedState.block] using hu.2
  refine ⟨Finset.mem_image.mpr ⟨v, hv.1, hva⟩, x.1 u, Finset.mem_image.mpr ⟨u, hu.1, rfl⟩, hua⟩

lemma nonloop_of_crosses (H : LabeledHypergraph n E) (x : MarkedState n) (e : E) {a : Fin n}
    (hcr : H.Crosses e (MarkedState.block x a)) : H.IsNonloop x e := by
  obtain ⟨ha, u, hu, hua⟩ := crosses_mem_endpoints H x e hcr
  unfold IsNonloop
  have : ({a, u} : Finset (Fin n)) ⊆ H.endpoints x e := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · rw [Finset.mem_singleton.mp hz]; exact hu
  have h2 : ({a, u} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hua)
  exact h2 ▸ Finset.card_le_card this

lemma headOf_false_ne_true (ep : Finset (Fin n)) (h : ep.Nonempty) (h2 : 2 ≤ ep.card) :
    headOf ep h false ≠ headOf ep h true := by
  simp only [headOf, Bool.false_eq_true, ↓reduceIte]
  intro heq
  have hlt : ep.min' h < ep.max' h := Finset.min'_lt_max'_of_card ep (by omega)
  exact (ne_of_lt hlt) heq

/-- The count of killing copies of `e` dominates the number of protected blocks that `e` crosses. -/
lemma kill_count_ge (H : LabeledHypergraph n E) (x : MarkedState n) (w : VertexPair n)
    (a b : Fin n) (hw : w.1 = {a, b}) (hab : a ≠ b) (e : E) :
    ((if H.Crosses e (MarkedState.block x a) then 1 else 0) +
        (if H.Crosses e (MarkedState.block x b) then 1 else 0) : ℕ) ≤
      ((if H.IsKilling w x e false then 1 else 0) + (if H.IsKilling w x e true then 1 else 0) : ℕ) := by
  have killing_of : ∀ (c : Bool) (z : Fin n), z ∈ w.1 → H.IsNonloop x e →
      z ∈ H.endpoints x e → (∀ h, headOf (H.endpoints x e) h c ≠ z) → H.IsKilling w x e c := by
    intro c z hz hnl hze hne
    refine ⟨hnl, fun hsub => ?_⟩
    exact not_mem_reps_contract H x e c hze hne (hsub hz)
  have ha_w : a ∈ w.1 := by rw [hw]; simp
  have hb_w : b ∈ w.1 := by rw [hw]; simp
  by_cases hA : H.Crosses e (MarkedState.block x a)
  · have hnl := nonloop_of_crosses H x e hA
    obtain ⟨haE, -⟩ := crosses_mem_endpoints H x e hA
    have hne : (H.endpoints x e).Nonempty := ⟨a, haE⟩
    have hdist := headOf_false_ne_true (H.endpoints x e) hne hnl
    by_cases hB : H.Crosses e (MarkedState.block x b)
    · obtain ⟨hbE, -⟩ := crosses_mem_endpoints H x e hB
      -- every copy kills one of `a`, `b`
      have hk : ∀ c, H.IsKilling w x e c := by
        intro c
        by_cases hca : headOf (H.endpoints x e) hne c = a
        · apply killing_of c b hb_w hnl hbE
          intro h' heq
          exact hab (hca.symm.trans heq)
        · apply killing_of c a ha_w hnl haE
          intro h' heq
          exact hca heq
      simp [hA, hB, hk]
    · -- `a` is the head of at most one copy
      by_cases hfa : headOf (H.endpoints x e) hne false = a
      · have hk : H.IsKilling w x e true := by
          apply killing_of true a ha_w hnl haE
          intro h' heq
          exact hdist (hfa.trans heq.symm)
        simp [hA, hB, hk]
      · have hk : H.IsKilling w x e false := by
          apply killing_of false a ha_w hnl haE
          intro h' heq
          exact hfa heq
        simp [hA, hB, hk]
  · by_cases hB : H.Crosses e (MarkedState.block x b)
    · have hnl := nonloop_of_crosses H x e hB
      obtain ⟨hbE, -⟩ := crosses_mem_endpoints H x e hB
      have hne : (H.endpoints x e).Nonempty := ⟨b, hbE⟩
      have hdist := headOf_false_ne_true (H.endpoints x e) hne hnl
      by_cases hfb : headOf (H.endpoints x e) hne false = b
      · have hk : H.IsKilling w x e true := by
          apply killing_of true b hb_w hnl hbE
          intro h' heq
          exact hdist (hfb.trans heq.symm)
        simp [hA, hB, hk]
      · have hk : H.IsKilling w x e false := by
          apply killing_of false b hb_w hnl hbE
          intro h' heq
          exact hfb heq
        simp [hA, hB, hk]
    · simp [hA, hB]

lemma block_nontrivial (x : MarkedState n) (a b : Fin n) (hab : a ≠ b)
    (ha : a ∈ MarkedState.reps x) (hb : b ∈ MarkedState.reps x) :
    MarkedState.block x a ∈ nontrivialCuts n := by
  simp only [nontrivialCuts, Finset.mem_filter, Finset.mem_univ, true_and, IsNontrivialCut]
  refine ⟨⟨a, by simp [MarkedState.block, rep_fix ha]⟩, fun h => ?_⟩
  have : b ∈ MarkedState.block x a := h ▸ Finset.mem_univ b
  simp [MarkedState.block, rep_fix hb] at this
  exact hab this.symm

lemma minCut_le_cut [Fintype E] (H : LabeledHypergraph n E) (r : E → ℝ) (S : Finset (Fin n))
    (hS : S ∈ nontrivialCuts n) : H.minCut r ≤ H.cutWeight r S := by
  unfold minCut
  rw [dif_pos ⟨S, hS⟩]
  exact Finset.inf'_le _ hS

end L41

end HypergraphUnreliability.FPRAS

open HypergraphUnreliability.FPRAS LabeledHypergraph HypergraphUnreliability.FPRAS.L41 in
theorem solution {n : ℕ} {E : Type} [Fintype E] (H : LabeledHypergraph n E) (hH : H.Standing)
    (r : E → ℝ) (hr : ∀ e, 0 < r e) (x : MarkedState n) (w : VertexPair n) (a b : Fin n)
    (hw : w.1 = {a, b}) (hab : a ≠ b) (hsurv : w.1 ⊆ MarkedState.reps x) :
    (1 / 2) * (H.cutWeight r (MarkedState.block x a) + H.cutWeight r (MarkedState.block x b)) ≤
        H.killRate r w x ∧
      H.minCut r ≤
        (1 / 2) * (H.cutWeight r (MarkedState.block x a) + H.cutWeight r (MarkedState.block x b)) ∧
      H.minCut r ≤ H.killRate r w x := by
  have ha : a ∈ MarkedState.reps x := hsurv (by rw [hw]; simp)
  have hb : b ∈ MarkedState.reps x := hsurv (by rw [hw]; simp)
  have h1 : (1 / 2) * (H.cutWeight r (MarkedState.block x a) +
      H.cutWeight r (MarkedState.block x b)) ≤ H.killRate r w x := by
    unfold cutWeight cutSet killRate
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have hk := kill_count_ge H x w a b hw hab e
    have hre := (hr e).le
    rw [Fintype.sum_bool]
    have hk' : ((if H.Crosses e (MarkedState.block x a) then 1 else 0) +
        (if H.Crosses e (MarkedState.block x b) then 1 else 0) : ℝ) ≤
        ((if H.IsKilling w x e false then 1 else 0) + (if H.IsKilling w x e true then 1 else 0) : ℝ) := by
      exact_mod_cast hk
    have : (1 / 2 : ℝ) * ((if H.Crosses e (MarkedState.block x a) then r e else 0) +
        (if H.Crosses e (MarkedState.block x b) then r e else 0)) =
        (r e / 2) * ((if H.Crosses e (MarkedState.block x a) then 1 else 0) +
        (if H.Crosses e (MarkedState.block x b) then 1 else 0) : ℝ) := by
      split_ifs <;> ring
    rw [this]
    have : ((if H.IsKilling w x e true then r e / 2 else 0) +
        (if H.IsKilling w x e false then r e / 2 else 0) : ℝ) =
        (r e / 2) * ((if H.IsKilling w x e false then 1 else 0) +
          (if H.IsKilling w x e true then 1 else 0) : ℝ) := by
      split_ifs <;> ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hk' (by linarith)
  have h2 : H.minCut r ≤
      (1 / 2) * (H.cutWeight r (MarkedState.block x a) + H.cutWeight r (MarkedState.block x b)) := by
    have hA := minCut_le_cut H r _ (block_nontrivial x a b hab ha hb)
    have hB := minCut_le_cut H r _ (block_nontrivial x b a (Ne.symm hab) hb ha)
    linarith
  exact ⟨h1, h2, h2.trans h1⟩
