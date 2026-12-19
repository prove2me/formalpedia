-- Prove2me | solution 1 for Erdos617.Q19
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:45:08.9345+00:00
-- url     : https://prove2.me/submissions/542216c9-eb69-4cec-8dd6-ed2abc0e75e6

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs
import Theorems.hex_98.hex_c1.Thm_Erdos617_P_split
import Theorems.hex_fa.hex_49.Thm_Erdos617_accounting
import Theorems.hex_52.hex_80.Thm_Erdos617_nn_clq
import Theorems.hex_e5.hex_81.Thm_Erdos617_local_cap
import Theorems.hex_b2.hex_e7.Thm_Erdos617_cover_two
import Theorems.hex_62.hex_5c.Thm_Erdos617_terminal
import Theorems.hex_fa.hex_62.Thm_Erdos617_pair5
import Theorems.hex_06.hex_2e.Thm_Erdos617_q19_six

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma P_eq_sum (W : Finset V) : P G W = ∑ v ∈ W, dg G v W := rfl

lemma Clq.mono {S T : Finset V} (h : Clq G T) (hST : S ⊆ T) : Clq G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma HasK6.mono {W W' : Finset V} (h : HasK6 G W') (hW : W' ⊆ W) : HasK6 G W := by
  obtain ⟨B, hB, hc, hq⟩ := h
  exact ⟨B, hB.trans hW, hc, hq⟩

lemma Adm.mono {W W' : Finset V} (h : Adm G W) (hW : W' ⊆ W) : Adm G W' :=
  fun S hS hc => h S (hS.trans hW) hc

lemma hasK6_of_clq {W B : Finset V} (hB : B ⊆ W) (hc : 6 ≤ B.card) (hq : Clq G B) :
    HasK6 G W := by
  obtain ⟨B', hB', hc'⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B', hB'.trans hB, hc', hq.mono hB'⟩

lemma indep_insert {v : V} {S : Finset V} (hS : Indep G S) (hv : ∀ x ∈ S, ¬ G.Adj v x) :
    Indep G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy
  · exact fun h => hv x hx h.symm
  · exact hS x hx y hy hxy

lemma clq_insert {v : V} {S : Finset V} (hS : Clq G S) (hv : ∀ x ∈ S, x ≠ v → G.Adj v x) :
    Clq G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy (Ne.symm hxy)
  · exact (hv x hx hxy).symm
  · exact hS x hx y hy hxy

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma nb_subset (v : V) (W : Finset V) : nb G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma nn_subset (v : V) (W : Finset V) : nn G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma mem_nb {v x : V} {W : Finset V} : x ∈ nb G v W ↔ x ∈ W ∧ G.Adj v x := by
  unfold nb; rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨fun e => by subst e; exact G.irrefl h', h⟩, h'⟩

lemma mem_nn {v x : V} {W : Finset V} : x ∈ nn G v W ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x := by
  unfold nn; rw [Finset.mem_filter, Finset.mem_erase]; tauto

lemma v_not_mem_nb (v : V) (W : Finset V) : v ∉ nb G v W := by
  rw [mem_nb]; exact fun h => G.irrefl h.2

lemma v_not_mem_nn (v : V) (W : Finset V) : v ∉ nn G v W := by
  rw [mem_nn]; exact fun h => h.2.1 rfl

lemma disjoint_nb_nn (v : V) (W : Finset V) : Disjoint (nb G v W) (nn G v W) := by
  rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_nb] at h1; rw [mem_nn] at h2; exact h2.2.2 h1.2

lemma card_nb (v : V) (W : Finset V) : (nb G v W).card = dg G v W := by
  rw [← dg_erase_self, dg_eq_card]; rfl

lemma split_eq {v : V} {W : Finset V} (hv : v ∈ W) :
    W = insert v (nb G v W ∪ nn G v W) := by
  ext x
  rw [Finset.mem_insert, Finset.mem_union, mem_nb, mem_nn]
  constructor
  · intro hx
    by_cases h : x = v
    · left; exact h
    · right; by_cases ha : G.Adj v x
      · left; exact ⟨hx, ha⟩
      · right; exact ⟨hx, h, ha⟩
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption

lemma card_split {v : V} {W : Finset V} (hv : v ∈ W) :
    W.card = 1 + dg G v W + (nn G v W).card := by
  conv_lhs => rw [split_eq (G := G) hv]
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint (disjoint_nb_nn v W), card_nb]
  · ring
  · rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩

lemma alpha_nn {v : V} {W : Finset V} {s : ℕ} (hv : v ∈ W) (h : AlphaLe G W (s + 1)) :
    AlphaLe G (nn G v W) s := by
  intro S hS hI
  have hvS : v ∉ S := fun hvS => v_not_mem_nn v W (hS hvS)
  have := h (insert v S) (Finset.insert_subset hv (hS.trans (nn_subset v W)))
    (indep_insert hI (fun x hx => (mem_nn.mp (hS hx)).2.2))
  rw [Finset.card_insert_of_notMem hvS] at this; omega

/-- Existence of a minimum-degree vertex. -/
lemma exists_mindeg {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, ∀ x ∈ W, dg G v W ≤ dg G x W :=
  W.exists_min_image (fun x => dg G x W) hW

/-- The doubled edge count bounds the minimum degree. -/
lemma mindeg_le {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W) :
    W.card * dg G v W ≤ P G W := by
  rw [P_eq_sum]
  calc W.card * dg G v W = ∑ _x ∈ W, dg G v W := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ W, dg G x W := Finset.sum_le_sum hmin

lemma card_nn_le_five {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2)
    (hK : ¬ HasK6 G U) : (nn G x U).card ≤ 5 := by
  by_contra h
  exact hK (hasK6_of_clq (nn_subset x U) (by omega) (nn_clq hx hα))

lemma dg_ge_of_alpha2 {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2)
    (hK : ¬ HasK6 G U) : U.card ≤ dg G x U + 6 := by
  have := card_split (G := G) hx
  have := card_nn_le_five hx hα hK
  omega

lemma P_ge_of_alpha2 {U : Finset V} (hα : AlphaLe G U 2) (hK : ¬ HasK6 G U) :
    U.card * (U.card - 6) ≤ P G U := by
  rw [P_eq_sum]
  calc U.card * (U.card - 6) = ∑ _x ∈ U, (U.card - 6) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ U, dg G x U := Finset.sum_le_sum (fun x hx => by
        have := dg_ge_of_alpha2 hx hα hK; omega)

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma exists_nonadj_pair {S : Finset V} (h : ¬ Clq G S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
  unfold Clq at h; push Not at h
  obtain ⟨a, ha, b, hb, hab, h⟩ := h
  exact ⟨a, ha, b, hb, hab, h⟩

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Five pairwise adjacent neighbours of `v` give a `K6`. -/
lemma k6_of_nb {W S : Finset V} {v : V} (hv : v ∈ W) (hS : S ⊆ nb G v W) (hc : 5 ≤ S.card)
    (hq : Clq G S) : HasK6 G W := by
  have hvS : v ∉ S := fun h => v_not_mem_nb v W (hS h)
  have hq' : Clq G (insert v S) := clq_insert hq (fun x hx _ => (mem_nb.mp (hS hx)).2)
  exact hasK6_of_clq (Finset.insert_subset hv (hS.trans (nb_subset v W)))
    (by rw [Finset.card_insert_of_notMem hvS]; omega) hq'

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {W : Finset V} (hA : Adm G W) (hc : W.card = 19) (hα : AlphaLe G W 3)
    (hP : P G W ≤ 132) : HasK6 G W := by
  by_contra hK
  obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
  have hmd := mindeg_le (G := G) hv hmin
  rw [hc] at hmd
  have hUα : AlphaLe G (nn G v W) 2 := alpha_nn hv hα
  have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
  have hUc : (nn G v W).card = 18 - dg G v W := by have := card_split (G := G) hv; omega
  have hPU := P_ge_of_alpha2 hUα hUK
  rw [hUc] at hPU
  have hacc := accounting (G := G) hv hmin
  have hsplit := P_split (G := G) hv
  have hNq : dg G v W ≥ 5 → ¬ Clq G (nb G v W) :=
    fun h5 hq => hK (k6_of_nb hv subset_rfl (by rw [card_nb]; omega) hq)
  have hd6 : dg G v W ≤ 6 := by omega
  by_cases hd3 : dg G v W ≤ 3
  · generalize dg G v W = d at hacc hPU hd3
    interval_cases d <;> simp at hacc hPU <;> omega
  by_cases hd4 : dg G v W = 4
  · rw [hd4] at hUc hPU hacc
    simp at hPU hacc
    have hUne : (nn G v W).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hUne
    have h8 := dg_ge_of_alpha2 hx hUα hUK
    rw [hUc] at h8
    have hrest : ∀ y ∈ (nn G v W).erase x, 8 ≤ dg G y (nn G v W) := by
      intro y hy
      have := dg_ge_of_alpha2 (Finset.mem_of_mem_erase hy) hUα hUK
      omega
    have hsum := Finset.add_sum_erase (nn G v W) (fun y => dg G y (nn G v W)) hx
    have hsum2 : 8 * 13 ≤ ∑ y ∈ (nn G v W).erase x, dg G y (nn G v W) := by
      calc 8 * 13 = ∑ _y ∈ (nn G v W).erase x, 8 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx, hUc]
        _ ≤ _ := Finset.sum_le_sum hrest
    have hPUeq : P G (nn G v W) = ∑ y ∈ nn G v W, dg G y (nn G v W) := rfl
    have hx8 : dg G x (nn G v W) = 8 := by omega
    have hx5 : (nn G x (nn G v W)).card = 5 := by
      have := card_split (G := G) hx; omega
    exact terminal (hA.mono (nn_subset v W)) hUα hUK hx hx5 (by omega)
  by_cases hd5 : dg G v W = 5
  · obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair (hNq (by omega))
    have h5 := pair5 (G := G) hv (fun x hx => hd5 ▸ hmin x hx) hp hq hpq npq hd5
    have hcov := cover_two (nn_subset v W) (nb_subset v W hp) (nb_subset v W hq)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hp)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hq) hpq npq hα hK
    rw [hUc, hd5] at hcov
    rw [hd5] at hPU hsplit
    omega
  have hd6' : dg G v W = 6 := by omega
  rw [hd6'] at hUc hPU hsplit
  exact q19_six hv hd6' hUc (fun x hx => hd6' ▸ hmin x hx) hα hK (local_cap hA hv hd6')
    (by omega)
