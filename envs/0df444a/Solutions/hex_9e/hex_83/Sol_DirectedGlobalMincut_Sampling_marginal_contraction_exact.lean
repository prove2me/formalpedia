-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.marginal_contraction_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:31:02.741055+00:00
-- url     : https://prove2.me/submissions/67540139-c230-499f-964c-d4dc31104f6b

import Mathlib
import Theorems.hex_e0.hex_a1.Thm_DirectedGlobalMincut_Sampling_claim_4_2
import Theorems.hex_27.hex_1d.Thm_DirectedGlobalMincut_Sampling_demand_flow_swap_mixture
import Theorems.hex_19.hex_bb.Thm_DirectedGlobalMincut_Sampling_swap_pair_decomposition

open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ e, ∑ i, c i * incidence (U i) e = (incidence T e + x e) / 2 := by
  classical
  have hx0 : ∀ e, 0 ≤ x e := by
    have hsub : arborescencePolytope G r ⊆ {y : Fin m → ℝ | ∀ e, 0 ≤ y e} := by
      unfold arborescencePolytope
      apply convexHull_min
      · rintro y ⟨R, _, rfl⟩ e; unfold incidence; split_ifs <;> norm_num
      · intro a ha b hb s t hs ht _ e
        simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
        exact add_nonneg (mul_nonneg hs (ha e)) (mul_nonneg ht (hb e))
    exact hsub hx
  obtain ⟨g, hg, hgx⟩ := claim_4_2 G r T hT x x hx0 hx (fun _ => le_refl _)
  obtain ⟨ι, hι, w, R, σ, hw0, hw1, hval, hmarg⟩ :=
    demand_flow_swap_mixture G r T hT x g hg.1
  let s : Finset ι := Finset.univ.filter (fun i => 0 < w i)
  have hpos : ∀ i : s, 0 < w i.val := fun i => (Finset.mem_filter.1 i.2).2
  have hdec : ∀ i : s, ∃ T₁ T₂, IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        (if e ∈ T then 1 else 0) + (if e ∈ R i.val then 1 else 0) := by
    intro i
    obtain ⟨hsub, hroot, huniq, hinj, hsurj, hmem⟩ := hval _ (hpos i)
    exact swap_pair_decomposition G r T (R i.val) hT hsub hroot huniq (σ i.val) hinj hsurj hmem
  choose T₁ T₂ hT₁ hT₂ hsplit using hdec
  let J := s × Bool
  let eqv : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let cJ : J → ℝ := fun j => w j.1.val / 2
  let UJ : J → Finset (Fin m) := fun j => if j.2 then T₁ j.1 else T₂ j.1
  have hS : ∀ F : ι → ℝ, (∀ i, w i = 0 → F i = 0) → ∑ i : s, F i.val = ∑ i, F i := by
    intro F hF
    rw [Finset.sum_coe_sort s F, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    split_ifs with h
    · rfl
    · exact (hF i (le_antisymm (not_lt.1 h) (hw0 i))).symm
  have hJ : ∀ F : J → ℝ, ∑ j, F (eqv.symm j) = ∑ j, F j := fun F => Equiv.sum_comp eqv.symm F
  refine ⟨Fintype.card J, fun j => cJ (eqv.symm j), fun j => UJ (eqv.symm j),
    fun j => div_nonneg (hw0 _) (by norm_num), ?_, fun j => ?_, fun e => ?_⟩
  · rw [hJ cJ]
    simp only [cJ, J, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hS (fun i => w i / 2 + w i / 2) (fun i h => by rw [h]; ring)]
    simp only [add_halves]; exact hw1
  · simp only [UJ]; split_ifs
    · exact hT₁ _
    · exact hT₂ _
  · rw [hJ (fun j => cJ j * incidence (UJ j) e)]
    simp only [cJ, UJ, J, Fintype.sum_prod_type, Fintype.sum_bool, if_true]
    have hpair : ∀ i : s, w i.val / 2 * incidence (T₁ i) e + w i.val / 2 * incidence (T₂ i) e =
        w i.val / 2 * (incidence T e + incidence (R i.val) e) := by
      intro i
      have h := hsplit i e
      rw [← mul_add]
      congr 1
      unfold incidence
      have h' : ((if e ∈ T₁ i then 1 else 0 : ℕ) : ℝ) + ((if e ∈ T₂ i then 1 else 0 : ℕ) : ℝ) =
          ((if e ∈ T then 1 else 0 : ℕ) : ℝ) + ((if e ∈ R i.val then 1 else 0 : ℕ) : ℝ) := by
        exact_mod_cast h
      simpa [Nat.cast_ite] using h'
    try simp only [Bool.false_eq_true, if_false]
    simp_rw [hpair]
    rw [hS (fun i => w i / 2 * (incidence T e + incidence (R i) e)) (fun i h => by rw [h]; ring)]
    have : ∑ i, w i / 2 * (incidence T e + incidence (R i) e) =
        (incidence T e * ∑ i, w i + ∑ i, w i * incidence (R i) e) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this, hw1, ← hmarg e, hgx, mul_one]
