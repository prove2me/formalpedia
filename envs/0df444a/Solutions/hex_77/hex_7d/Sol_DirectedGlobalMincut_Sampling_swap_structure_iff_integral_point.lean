-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.swap_structure_iff_integral_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:38:16.6416+00:00
-- url     : https://prove2.me/submissions/5eed2774-e0df-4116-b71a-f5cc2bd738a2

import Mathlib
import Theorems.hex_4d.hex_e3.Thm_DirectedGlobalMincut_Sampling_lemma_3_1_integral_characterization
import Theorems.hex_6a.hex_a0.Thm_DirectedGlobalMincut_Sampling_swap_structure_flow
import Theorems.hex_5d.hex_e9.Thm_DirectedGlobalMincut_Sampling_claim_4_1

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace SIP

variable {n m : ℕ}

lemma sum_inc (R : Finset (Fin m)) : ∑ e, incidence R e = R.card := by
  unfold incidence
  rw [Finset.sum_boole]
  congr 2
  ext e; simp

lemma cut_cast (G : Graph n m) (T R : Finset (Fin m)) (S : Finset (Fin n)) :
    cutWeight G (fun e => incidence T e + incidence R e) S =
      ((∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0) : ℕ) : ℕ) : ℝ) := by
  unfold cutWeight incidence
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> norm_num

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (R : Finset (Fin m)) (hsub : R ⊆ G.arcs) :
    ((∑ e, incidence R e = (n : ℝ) - 1) ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + incidence R e) S) ↔
    ((∀ a ∈ R, G.head a ≠ r) ∧ (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧
      ∃ σ : {f // f ∈ T} → Fin m, Function.Injective σ ∧
        (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ (∀ e ∈ R, ∃ f, σ f = e)) := by
  have hn1 : 1 ≤ n := Fin.pos r
  constructor
  · rintro ⟨htot, hcut⟩
    have hcard : R.card = n - 1 := by
      rw [sum_inc] at htot
      have : ((R.card : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        rw [htot, Nat.cast_sub hn1, Nat.cast_one]
      exact_mod_cast this
    have hfE : ∑ e, (if e ∈ R then 1 else 0 : ℕ) = n - 1 := by
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      rw [← hcard]
      congr 1
      ext e; simp
    have hcutN : ∀ S, IsRootedCut r S →
        2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0) : ℕ) := by
      intro S hS
      have := hcut S hS
      rw [cut_cast] at this
      exact_mod_cast this
    obtain ⟨R', σ, _, hnr, hun, hinj, hmem, hsurj, hf⟩ :=
      lemma_3_1_integral_characterization G r T hT (fun e => if e ∈ R then 1 else 0) hfE hcutN
    have hRR : ∀ e, e ∈ R ↔ e ∈ R' := by
      intro e
      have := hf e
      by_cases h1 : e ∈ R <;> by_cases h2 : e ∈ R' <;> simp_all
    have hR : R' = R := by ext e; exact (hRR e).symm
    subst hR
    exact ⟨hnr, hun, σ, hinj, hmem, hsurj⟩
  · rintro ⟨hnr, hun, σ, hinj, hmem, hsurj⟩
    refine ⟨?_, ?_⟩
    · rw [sum_inc]
      have hc : R.card = (Finset.univ.erase r).card := by
        apply Finset.card_bij (fun a _ => G.head a)
        · intro a ha; simp [hnr a ha]
        · intro a ha b hb hab
          obtain ⟨c, _, hc⟩ := hun (G.head a) (hnr a ha)
          exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm
        · intro v hv
          obtain ⟨a, ⟨ha, hav⟩, _⟩ := hun v (Finset.ne_of_mem_erase hv)
          exact ⟨a, ha, hav⟩
      rw [hc, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn1, Nat.cast_one]
    · intro S hS
      obtain ⟨g, hg, hp⟩ := swap_structure_flow G r T R 0 hsub hnr hun σ hinj hmem hsurj
      have h2 := claim_4_1 G r T hT 0 g hg S hS
      rw [hp] at h2
      exact h2

end SIP

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (R : Finset (Fin m)) (hsub : R ⊆ G.arcs) :
    ((∑ e, incidence R e = (n : ℝ) - 1) ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + incidence R e) S) ↔
    ((∀ a ∈ R, G.head a ≠ r) ∧ (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧
      ∃ σ : {f // f ∈ T} → Fin m, Function.Injective σ ∧
        (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ (∀ e ∈ R, ∃ f, σ f = e)) :=
  SIP.main G r T hT R hsub
