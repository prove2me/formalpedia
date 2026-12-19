-- Prove2me | solution 1 for Erdos617.P3
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:44:06.502288+00:00
-- url     : https://prove2.me/submissions/1aae041b-48c8-464c-b362-d228e41b808d

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs
import Theorems.hex_98.hex_c1.Thm_Erdos617_P_split
import Theorems.hex_fa.hex_49.Thm_Erdos617_accounting
import Theorems.hex_52.hex_80.Thm_Erdos617_nn_clq
import Theorems.hex_e5.hex_81.Thm_Erdos617_local_cap
import Theorems.hex_b2.hex_e7.Thm_Erdos617_cover_two
import Theorems.hex_bb.hex_46.Thm_Erdos617_clq_of_P
import Theorems.hex_83.hex_b4.Thm_Erdos617_P_ge_58
import Theorems.hex_fa.hex_62.Thm_Erdos617_pair5

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma dg_union {v : V} {A B : Finset V} (h : Disjoint A B) :
    dg G v (A ∪ B) = dg G v A + dg G v B := by
  unfold dg; rw [Finset.sum_union h]

lemma dg_le_card (v : V) (W : Finset V) : dg G v W ≤ W.card := by
  rw [dg_eq_card]; exact Finset.card_filter_le _ _

lemma dg_mono {v : V} {A B : Finset V} (h : A ⊆ B) : dg G v A ≤ dg G v B := by
  rw [dg_eq_card, dg_eq_card]; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma dg_le_card_erase {v : V} {W : Finset V} (hv : v ∈ W) : dg G v W ≤ W.card - 1 := by
  rw [← dg_erase_self, ← Finset.card_erase_of_mem hv]; exact dg_le_card _ _

lemma dg_eq_card_of_clq {v : V} {W : Finset V} (h : ∀ w ∈ W, G.Adj v w) : dg G v W = W.card := by
  rw [dg_eq_card, Finset.filter_true_of_mem h]

lemma cr_symm (A B : Finset V) : cr G A B = cr G B A := by
  unfold cr dg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  simp [G.adj_comm]

lemma cr_union_left {A B C : Finset V} (h : Disjoint A B) :
    cr G (A ∪ B) C = cr G A C + cr G B C := by
  unfold cr; rw [Finset.sum_union h]

lemma cr_union_right {A B C : Finset V} (h : Disjoint B C) :
    cr G A (B ∪ C) = cr G A B + cr G A C := by
  unfold cr; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => dg_union h)

lemma cr_singleton_left (v : V) (B : Finset V) : cr G {v} B = dg G v B := by
  simp [cr]

lemma P_union {A B : Finset V} (h : Disjoint A B) :
    P G (A ∪ B) = P G A + P G B + 2 * cr G A B := by
  unfold P
  rw [cr_union_left h, cr_union_right h, cr_union_right h, cr_symm B A]
  ring

lemma P_singleton (v : V) : P G {v} = 0 := by
  simp [P, cr, dg]

lemma P_insert {v : V} {W : Finset V} (hv : v ∉ W) : P G (insert v W) = P G W + 2 * dg G v W := by
  rw [Finset.insert_eq, P_union (Finset.disjoint_singleton_left.mpr hv), P_singleton,
    cr_singleton_left]
  ring

lemma P_le (W : Finset V) : P G W ≤ W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W ≤ ∑ _a ∈ W, (W.card - 1) :=
        Finset.sum_le_sum (fun a ha => dg_le_card_erase ha)
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma P_eq_sum (W : Finset V) : P G W = ∑ v ∈ W, dg G v W := rfl

lemma Clq.mono {S T : Finset V} (h : Clq G T) (hST : S ⊆ T) : Clq G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma HasK6.mono {W W' : Finset V} (h : HasK6 G W') (hW : W' ⊆ W) : HasK6 G W := by
  obtain ⟨B, hB, hc, hq⟩ := h
  exact ⟨B, hB.trans hW, hc, hq⟩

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

lemma dg_split {v x : V} {W : Finset V} (hv : v ∈ W) (hx : x ∈ nb G v W) :
    dg G x W = 1 + dg G x (nb G v W) + dg G x (nn G v W) := by
  conv_lhs => rw [split_eq (G := G) hv]
  have hvn : v ∉ nb G v W ∪ nn G v W := by
    rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩
  unfold dg
  rw [Finset.sum_insert hvn, Finset.sum_union (disjoint_nb_nn v W)]
  have : G.Adj x v := (mem_nb.mp hx).2.symm
  simp [this]; ring

/-- Summing the minimum degree over the neighbourhood. -/
lemma mindeg_sum {v : V} {W : Finset V} {d : ℕ} (hv : v ∈ W) (hmin : ∀ x ∈ W, d ≤ dg G x W) :
    dg G v W * d ≤ dg G v W + P G (nb G v W) + cr G (nb G v W) (nn G v W) := by
  have : ∑ x ∈ nb G v W, d ≤ ∑ x ∈ nb G v W,
      (1 + dg G x (nb G v W) + dg G x (nn G v W)) := by
    refine Finset.sum_le_sum (fun x hx => ?_)
    rw [← dg_split hv hx]; exact hmin x (nb_subset v W hx)
  rw [Finset.sum_const, smul_eq_mul, card_nb, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, card_nb] at this
  unfold P cr; simpa using this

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

lemma rest2_eq {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    N = insert p (insert q (rest2 N p q)) := by
  unfold rest2
  rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩), Finset.insert_erase hp]

lemma p_not_mem_rest2 (N : Finset V) (p q : V) : p ∉ rest2 N p q := by
  unfold rest2; simp

lemma q_not_mem_rest2 (N : Finset V) (p q : V) : q ∉ rest2 N p q := by
  unfold rest2; simp

lemma rest2_subset (N : Finset V) (p q : V) : rest2 N p q ⊆ N :=
  (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

lemma card_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    (rest2 N p q).card + 2 = N.card := by
  have h := rest2_eq hp hq hpq
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_rhs => rw [h]
  rw [Finset.card_insert_of_notMem hpn, Finset.card_insert_of_notMem (q_not_mem_rest2 N p q)]

lemma sum_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) (f : V → ℕ) :
    ∑ x ∈ N, f x = f p + f q + ∑ x ∈ rest2 N p q, f x := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [Finset.sum_insert hpn, Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

lemma dg_rest2 {N : Finset V} {p q x : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    dg G x N = (if G.Adj x p then 1 else 0) + (if G.Adj x q then 1 else 0)
      + dg G x (rest2 N p q) := by
  unfold dg; exact sum_rest2 hp hq hpq _

lemma P_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    P G N = P G (rest2 N p q) + 2 * (dg G p (rest2 N p q) + dg G q (rest2 N p q))
      + 2 * (if G.Adj p q then 1 else 0) := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [P_insert hpn, P_insert (q_not_mem_rest2 N p q)]
  unfold dg; rw [Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

/-- A vertex with fewer neighbours in `O` than `|O|` has a non-neighbour there. -/
lemma exists_nonadj {v : V} {O : Finset V} (h : dg G v O < O.card) : ∃ r ∈ O, ¬ G.Adj v r := by
  by_contra hcon
  push Not at hcon
  rw [dg_eq_card_of_clq hcon] at h
  omega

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

lemma all_adj_of_dg {v : V} {O : Finset V} (h : dg G v O = O.card) : ∀ r ∈ O, G.Adj v r := by
  intro r hr
  by_contra hn
  have h2 : dg G v O = dg G v (O.erase r) := by
    conv_lhs => rw [← Finset.insert_erase hr]
    unfold dg; rw [Finset.sum_insert (Finset.notMem_erase r O)]; simp [hn]
  have := dg_le_card (G := G) v (O.erase r)
  rw [Finset.card_erase_of_mem hr] at this
  have : 0 < O.card := Finset.card_pos.mpr ⟨r, hr⟩
  omega

lemma dg_clq_self {O : Finset V} (hq : Clq G O) {r : V} (hr : r ∈ O) : dg G r O = O.card - 1 := by
  rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem hr]
  intro w hw
  exact hq r hr w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {W : Finset V} (hA : Adm G W) (hc : W.card = 18) (hα : AlphaLe G W 3)
    (hP : P G W ≤ 110) : HasK6 G W := by
  by_contra hK
  obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
  have hmd := mindeg_le (G := G) hv hmin
  rw [hc] at hmd
  have hUα : AlphaLe G (nn G v W) 2 := alpha_nn hv hα
  have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
  have hUc : (nn G v W).card = 17 - dg G v W := by have := card_split (G := G) hv; omega
  have hPU := P_ge_of_alpha2 hUα hUK
  rw [hUc] at hPU
  have hacc := accounting (G := G) hv hmin
  have hsplit := P_split (G := G) hv
  have hNc : (nb G v W).card = dg G v W := card_nb v W
  have hNq : dg G v W ≥ 5 → ¬ Clq G (nb G v W) :=
    fun h5 hq => hK (k6_of_nb hv subset_rfl (by omega) hq)
  have hd6 : dg G v W ≤ 6 := by omega
  by_cases hd4 : dg G v W ≤ 4
  · generalize dg G v W = d at hacc hPU hd4
    interval_cases d <;> simp at hacc hPU <;> omega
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
  -- the degree-six case
  have hU58 := P_ge_58 (by rw [hUc, hd6']) hUα hUK
  have hcap := local_cap hA hv hd6'
  have hms := mindeg_sum (G := G) hv hmin
  rw [hd6'] at hms
  rw [hd6'] at hsplit
  have hPN : P G (nb G v W) = 20 := by omega
  have hX : cr G (nb G v W) (nn G v W) = 10 := by omega
  -- every neighbour has exactly five neighbours outside `v`
  have hle : ∀ a ∈ nb G v W, 5 ≤ dg G a (nn G v W) + dg G a (nb G v W) := by
    intro a ha
    have := dg_split (G := G) hv ha
    have := hmin a (nb_subset v W ha)
    omega
  have hsum : ∑ a ∈ nb G v W, (dg G a (nn G v W) + dg G a (nb G v W))
      = ∑ _a ∈ nb G v W, 5 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hNc, hd6']
    unfold P cr at hPN hX; omega
  have hex : ∀ a ∈ nb G v W, dg G a (nn G v W) + dg G a (nb G v W) = 5 :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm |> fun h a ha => (h a ha).symm
  -- non-adjacent pairs have small degree sums inside `N`
  have hpair : ∀ p ∈ nb G v W, ∀ q ∈ nb G v W, p ≠ q → ¬ G.Adj p q →
      dg G p (nb G v W) + dg G q (nb G v W) ≤ 4 := by
    intro p hp q hq hpq npq
    have hcov := cover_two (nn_subset v W) (nb_subset v W hp) (nb_subset v W hq)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hp)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hq) hpq npq hα hK
    rw [hUc, hd6'] at hcov
    have := hex p hp; have := hex q hq
    omega
  have hNq' : ¬ Clq G (nb G v W) := hNq (by omega)
  obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair hNq'
  have hOc : (rest2 (nb G v W) p q).card = 4 := by have := card_rest2 hp hq hpq; omega
  have hPNr := P_rest2 (G := G) hp hq hpq
  simp only [npq, if_false, mul_zero, add_zero] at hPNr
  have hdp : dg G p (nb G v W) = dg G p (rest2 (nb G v W) p q) := by
    have := dg_rest2 (G := G) (x := p) hp hq hpq; simp [npq] at this; omega
  have hdq : dg G q (nb G v W) = dg G q (rest2 (nb G v W) p q) := by
    have := dg_rest2 (G := G) (x := q) hp hq hpq
    simp [G.adj_comm q p, npq] at this; omega
  have hpq4 := hpair p hp q hq hpq npq
  have hPO := P_le (G := G) (rest2 (nb G v W) p q)
  rw [hOc] at hPO
  have hPO12 : P G (rest2 (nb G v W) p q) = 12 := by omega
  have hOq : Clq G (rest2 (nb G v W) p q) := clq_of_P (by rw [hOc]; omega)
  have hOsub : (rest2 (nb G v W) p q) ⊆ (nb G v W) := rest2_subset (nb G v W) p q
  have hpO := p_not_mem_rest2 (nb G v W) p q
  have hqO := q_not_mem_rest2 (nb G v W) p q
  have hpO4 := dg_le_card (G := G) p (rest2 (nb G v W) p q)
  have hqO4 := dg_le_card (G := G) q (rest2 (nb G v W) p q)
  -- if `p` or `q` sees all of `(rest2 (nb G v W) p q)`, we have a `K6`
  have star : ∀ x ∈ (nb G v W), x ∉ (rest2 (nb G v W) p q) → dg G x (rest2 (nb G v W) p q) = 4 → False := by
    intro x hx hxO h4
    have hq' : Clq G (insert x (rest2 (nb G v W) p q)) :=
      clq_insert hOq (fun y hy _ => all_adj_of_dg (by rw [h4, hOc]) y hy)
    exact hK (k6_of_nb hv (Finset.insert_subset hx hOsub)
      (by rw [Finset.card_insert_of_notMem hxO]; omega) hq')
  have hp3 : dg G p (rest2 (nb G v W) p q) ≤ 3 := by
    by_contra h; exact star p hp hpO (by omega)
  have hq3 : dg G q (rest2 (nb G v W) p q) ≤ 3 := by
    by_contra h; exact star q hq hqO (by omega)
  -- a non-neighbour of `p` (resp. `q`) in `(rest2 (nb G v W) p q)` has three neighbours in `(rest2 (nb G v W) p q)`
  have other : ∀ x ∈ (nb G v W), x ∉ (rest2 (nb G v W) p q) → dg G x (rest2 (nb G v W) p q) ≤ 3 → dg G x (nb G v W) ≤ 1 := by
    intro x hx hxO h3
    obtain ⟨r, hr, nr⟩ := exists_nonadj (G := G) (v := x) (O := rest2 (nb G v W) p q) (by omega)
    have hrN := hOsub hr
    have hxr : x ≠ r := fun h => hxO (h ▸ hr)
    have := hpair x hx r hrN hxr nr
    have hr3 : 3 ≤ dg G r (nb G v W) := by
      have := dg_clq_self hOq hr
      have := dg_mono (G := G) (v := r) hOsub
      omega
    omega
  have := other p hp hpO hp3
  have := other q hq hqO hq3
  omega
