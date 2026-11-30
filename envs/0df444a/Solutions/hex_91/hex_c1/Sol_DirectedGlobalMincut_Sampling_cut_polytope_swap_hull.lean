-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.cut_polytope_swap_hull
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:02:45.796133+00:00
-- url     : https://prove2.me/submissions/2ffcbe06-d0c8-45be-a422-08c95e1312a2

import Mathlib
import Theorems.hex_16.hex_a9.Thm_DirectedGlobalMincut_Sampling_claim_4_1_converse
import Theorems.hex_27.hex_1d.Thm_DirectedGlobalMincut_Sampling_demand_flow_swap_mixture
import Theorems.hex_6a.hex_a0.Thm_DirectedGlobalMincut_Sampling_swap_structure_flow
import Theorems.hex_5d.hex_e9.Thm_DirectedGlobalMincut_Sampling_claim_4_1

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace CPH

variable {n m : ℕ}

lemma inc_nonneg (R : Finset (Fin m)) (e : Fin m) : 0 ≤ incidence R e := by
  unfold incidence; split_ifs <;> norm_num

lemma sum_inc (R : Finset (Fin m)) : ∑ e, incidence R e = R.card := by
  classical
  unfold incidence
  rw [Finset.sum_boole]
  congr 2
  ext e; simp

lemma card_swap (G : Graph n m) (r : Fin n) (R : Finset (Fin m)) (hnr : ∀ a ∈ R, G.head a ≠ r)
    (hun : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) : (R.card : ℝ) = (n : ℝ) - 1 := by
  have hc : R.card = (Finset.univ.erase r).card := by
    apply Finset.card_bij (fun a _ => G.head a)
    · intro a ha; simp [hnr a ha]
    · intro a ha b hb hab
      obtain ⟨c, _, hc⟩ := hun (G.head a) (hnr a ha)
      exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm
    · intro v hv
      obtain ⟨a, ⟨ha, hav⟩, _⟩ := hun v (Finset.ne_of_mem_erase hv)
      exact ⟨a, ha, hav⟩
  have hn1 : 1 ≤ n := Fin.pos r
  rw [hc, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hn1, Nat.cast_one]

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (h : Fin m → ℝ) :
    ((∀ e, 0 ≤ h e) ∧ ∑ e, h e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) ↔
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (R : ι → Finset (Fin m))
      (σ : ι → {f // f ∈ T} → Fin m),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < w i → R i ⊆ G.arcs ∧ (∀ a ∈ R i, G.head a ≠ r) ∧
        (∀ v, v ≠ r → ∃! a, a ∈ R i ∧ G.head a = v) ∧ Function.Injective (σ i) ∧
        (∀ e ∈ R i, ∃ f, σ i f = e) ∧ (∀ f, σ i f ∈ R i ∧ f.1 ∈ pathEdges G T (σ i f))) ∧
      ∀ e, h e = ∑ i, w i * incidence (R i) e := by
  constructor
  · rintro ⟨h0, htot, hcut⟩
    obtain ⟨g, hg, hp⟩ := claim_4_1_converse G r T hT 0 h h0 htot hcut
    obtain ⟨ι, inst, w, R, σ, hw0, hw1, hsw, hdec⟩ := demand_flow_swap_mixture G r T hT 0 g hg
    exact ⟨ι, inst, w, R, σ, hw0, hw1, hsw, fun e => (congrFun hp e).symm.trans (hdec e)⟩
  · rintro ⟨ι, inst, w, R, σ, hw0, hw1, hsw, hh⟩
    refine ⟨fun e => ?_, ?_, ?_⟩
    · rw [hh e]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i) (inc_nonneg _ _))
    · simp_rw [hh]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_inc]
      have : ∀ i, w i * ((R i).card : ℝ) = w i * ((n : ℝ) - 1) := by
        intro i
        rcases (hw0 i).lt_or_eq with hpos | hz
        · obtain ⟨_, hnr, hun, _⟩ := hsw i hpos
          rw [card_swap G r (R i) hnr hun]
        · rw [← hz]; simp
      simp_rw [this]
      rw [← Finset.sum_mul, hw1, one_mul]
    · intro S hS
      have key : ∀ e, incidence T e + h e = ∑ i, w i * (incidence T e + incidence (R i) e) := by
        intro e
        rw [hh e]
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, hw1, one_mul]
      have hX : ∀ i, w i * 2 ≤ w i * ∑ e ∈ G.enteringArcs S, (incidence T e + incidence (R i) e) := by
        intro i
        rcases (hw0 i).lt_or_eq with hpos | hz
        · obtain ⟨hsub, hnr, hun, hinj, hsurj, hmem⟩ := hsw i hpos
          obtain ⟨g, hg, hp⟩ := swap_structure_flow G r T (R i) 0 hsub hnr hun (σ i) hinj hmem hsurj
          have h2 := claim_4_1 G r T hT 0 g hg S hS
          rw [hp] at h2
          exact mul_le_mul_of_nonneg_left h2 (hw0 i)
        · rw [← hz]; simp
      unfold cutWeight
      simp_rw [key]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      calc (2 : ℝ) = ∑ i, w i * 2 := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hX i)

end CPH

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (h : Fin m → ℝ) :
    ((∀ e, 0 ≤ h e) ∧ ∑ e, h e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) ↔
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (R : ι → Finset (Fin m))
      (σ : ι → {f // f ∈ T} → Fin m),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < w i → R i ⊆ G.arcs ∧ (∀ a ∈ R i, G.head a ≠ r) ∧
        (∀ v, v ≠ r → ∃! a, a ∈ R i ∧ G.head a = v) ∧ Function.Injective (σ i) ∧
        (∀ e ∈ R i, ∃ f, σ i f = e) ∧ (∀ f, σ i f ∈ R i ∧ f.1 ∈ pathEdges G T (σ i f))) ∧
      ∀ e, h e = ∑ i, w i * incidence (R i) e :=
  CPH.main G r T hT h
