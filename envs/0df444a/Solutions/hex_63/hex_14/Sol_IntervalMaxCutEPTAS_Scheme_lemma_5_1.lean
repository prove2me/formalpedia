-- Prove2me | solution 1 for IntervalMaxCutEPTAS.Scheme.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:36:10.226318+00:00
-- url     : https://prove2.me/submissions/50d4f47b-1a60-4d2a-bc2b-f75897195665

import Definitions.hex_fb.hex_46.Def_IntervalMaxCutEPTAS_Scheme_Tables

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MC1

open IntervalMaxCutEPTAS.Scheme Classical

variable {n : ℕ} (P : Setup n)

theorem mem_groupOf {u v : Fin n} : u ∈ groupOf P v ↔ ¬ Rejected P u ∧ key P u = key P v := by
  simp [groupOf]

theorem self_mem_groupOf {v : Fin n} (hv : ¬ Rejected P v) : v ∈ groupOf P v :=
  (mem_groupOf P).2 ⟨hv, rfl⟩

theorem groupOf_eq {u v : Fin n} (h : u ∈ groupOf P v) : groupOf P u = groupOf P v := by
  ext w; rw [mem_groupOf, mem_groupOf, ((mem_groupOf P).1 h).2]

theorem key_eq_of_mem {u v : Fin n} (h : u ∈ groupOf P v) :
    anchor P u = anchor P v ∧ scale P u = scale P v ∧ A P u = A P v ∧ B P u = B P v := by
  have := ((mem_groupOf P).1 h).2
  simp only [key, Prod.mk.injEq] at this
  exact this

theorem rej_of_mem {u v : Fin n} (h : u ∈ groupOf P v) : ¬ Rejected P u := ((mem_groupOf P).1 h).1

theorem mem_groups {g : Fin n} : g ∈ groups P ↔ IsGroupRep P g := by simp [groups]

theorem groups_rej {g : Fin n} (hg : g ∈ groups P) : ¬ Rejected P g := ((mem_groups P).1 hg).1

theorem groups_self {g : Fin n} (hg : g ∈ groups P) : g ∈ groupOf P g :=
  self_mem_groupOf P (groups_rej P hg)

theorem rep_eq_self {g : Fin n} (hg : g ∈ groups P) : rep P g = g := by
  have hne : (groupOf P g).Nonempty := ⟨g, groups_self P hg⟩
  unfold rep; rw [dif_pos hne]
  exact le_antisymm (Finset.min'_le _ _ (groups_self P hg))
    (Finset.le_min' _ _ _ (fun u hu => ((mem_groups P).1 hg).2 u hu))

theorem rep_mem {v : Fin n} (hv : ¬ Rejected P v) :
    rep P v ∈ groupOf P v ∧ rep P v ∈ groups P ∧ groupOf P (rep P v) = groupOf P v := by
  have hne : (groupOf P v).Nonempty := ⟨v, self_mem_groupOf P hv⟩
  have h1 : rep P v ∈ groupOf P v := by unfold rep; rw [dif_pos hne]; exact Finset.min'_mem _ _
  have h3 := groupOf_eq P h1
  refine ⟨h1, ?_, h3⟩
  rw [mem_groups]
  refine ⟨rej_of_mem P h1, fun u hu => ?_⟩
  rw [h3] at hu
  unfold rep; rw [dif_pos hne]; exact Finset.min'_le _ _ hu

theorem mem_group_rep {v : Fin n} (hv : ¬ Rejected P v) : v ∈ groupOf P (rep P v) := by
  rw [(rep_mem P hv).2.2]; exact self_mem_groupOf P hv

theorem min'_congr {s t : Finset (Fin n)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) :
    s.min' hs = t.min' ht := by subst h; rfl

theorem rep_eq_min {v : Fin n} (hv : ¬ Rejected P v) :
    rep P v = (groupOf P v).min' ⟨v, self_mem_groupOf P hv⟩ := by
  unfold rep; rw [dif_pos ⟨v, self_mem_groupOf P hv⟩]

theorem rep_of_mem {g v : Fin n} (hg : g ∈ groups P) (hv : v ∈ groupOf P g) : rep P v = g := by
  have e : groupOf P v = groupOf P g := groupOf_eq P hv
  have h2 := rep_eq_self P hg
  rw [rep_eq_min P (groups_rej P hg)] at h2
  rw [rep_eq_min P (rej_of_mem P hv)]
  exact (min'_congr _ _ e).trans h2

theorem groups_disj {g g' : Fin n} (hg : g ∈ groups P) (hg' : g' ∈ groups P) (h : g ≠ g') :
    Disjoint (groupOf P g) (groupOf P g') := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  exact h ((rep_of_mem P hg hw).symm.trans (rep_of_mem P hg' hw'))

theorem gsize_eq (g : Fin n) : gsize P g = (groupOf P g).card := rfl

theorem H_adj_iff {u v : Fin n} : (H P).Adj u v ↔
    u ≠ v ∧ ¬ Rejected P u ∧ ¬ Rejected P v ∧ max (A P u) (A P v) ≤ min (B P u) (B P v) :=
  Iff.rfl

theorem adj_group {g u v : Fin n} (hu : u ∈ groupOf P g) (hg : g ∈ groups P)
    (hv : v ∉ groupOf P g) : (H P).Adj v u ↔ (H P).Adj v g := by
  have hk := key_eq_of_mem P hu
  have hvu : v ≠ u := by rintro rfl; exact hv hu
  have hvg : v ≠ g := by rintro rfl; exact hv (groups_self P hg)
  simp only [H_adj_iff, hk.2.2.1, hk.2.2.2]
  constructor
  · rintro ⟨_, h1, _, h3⟩; exact ⟨hvg, h1, groups_rej P hg, h3⟩
  · rintro ⟨_, h1, _, h3⟩; exact ⟨hvu, h1, rej_of_mem P hu, h3⟩

theorem adj_rejected_left {u v : Fin n} (h : Rejected P u) : ¬ (H P).Adj u v :=
  fun h' => h'.2.1 h

theorem adj_rejected_right {u v : Fin n} (h : Rejected P v) : ¬ (H P).Adj u v :=
  fun h' => h'.2.2.1 h

theorem zero_mem_Dset (γ : ℝ) (g : Fin n) : 0 ∈ Dset P γ g := by
  simp [Dset]

theorem le_of_mem_Dset {γ : ℝ} {g : Fin n} {x : ℕ} (h : x ∈ Dset P γ g) : x ≤ gsize P g := by
  simp only [Dset, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at h
  omega

section L51

theorem cut_adj_filter (D : Finset (Fin n)) :
    ((D ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p => (H P).Adj p.1 p.2)).card =
      ∑ u ∈ D, (H P).degree u := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← (H P).card_neighborFinset_eq_degree, (H P).neighborFinset_eq_filter, Finset.card_filter]

theorem cut_moved (X Y : Finset (Fin n)) :
    cutCount (H P) Y ≤ cutCount (H P) X + ∑ u ∈ Y \ X, (H P).degree u +
      ∑ u ∈ X \ Y, (H P).degree u := by
  unfold cutCount
  set P1 := ((Y \ X) ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p => (H P).Adj p.1 p.2)
  set P2 := ((Finset.univ : Finset (Fin n)) ×ˢ (X \ Y)).filter (fun p => (H P).Adj p.1 p.2)
  have hsub : (Y ×ˢ Yᶜ).filter (fun p => (H P).Adj p.1 p.2) ⊆
      ((X ×ˢ Xᶜ).filter (fun p => (H P).Adj p.1 p.2) ∪ P1) ∪ P2 := by
    rintro ⟨u, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
      Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
    by_cases hu : u ∈ X
    · by_cases hw : w ∈ X
      · right; exact ⟨⟨hw, hp.1.2⟩, hp.2⟩
      · left; left; exact ⟨⟨hu, hw⟩, hp.2⟩
    · left; right; exact ⟨⟨hp.1.1, hu⟩, hp.2⟩
  have h2 : P2.card ≤ ∑ u ∈ X \ Y, (H P).degree u := by
    rw [← cut_adj_filter]
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro x hx
      simp only [P2, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq, Prod.fst_swap,
        Prod.snd_swap, Finset.mem_univ, and_true]
      exact ⟨hx.1.2, hx.2.symm⟩
    · intro x _ x' _ he
      exact Prod.swap_injective he
  have h1 : P1.card = ∑ u ∈ Y \ X, (H P).degree u := cut_adj_filter P _
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ ((X ×ˢ Xᶜ).filter (fun p => (H P).Adj p.1 p.2)).card + P1.card + P2.card := by
        have := Finset.card_union_le ((X ×ˢ Xᶜ).filter (fun p => (H P).Adj p.1 p.2)) P1
        omega
    _ ≤ _ := by omega

theorem adj_same_key {u g w : Fin n} (hu : u ∈ groupOf P g) (hg : g ∈ groups P)
    (hwu : w ≠ u) (hwg : w ≠ g) : (H P).Adj u w ↔ (H P).Adj g w := by
  have k := key_eq_of_mem P hu
  simp only [H_adj_iff, k.2.2.1, k.2.2.2]
  constructor
  · rintro ⟨_, _, h3, h4⟩; exact ⟨hwg.symm, groups_rej P hg, h3, h4⟩
  · rintro ⟨_, _, h3, h4⟩; exact ⟨hwu.symm, rej_of_mem P hu, h3, h4⟩

theorem degree_group {u g : Fin n} (hu : u ∈ groupOf P g) (hg : g ∈ groups P) :
    (H P).degree u = (H P).degree g := by
  rw [← (H P).card_neighborFinset_eq_degree, ← (H P).card_neighborFinset_eq_degree,
    (H P).neighborFinset_eq_filter, (H P).neighborFinset_eq_filter]
  apply Finset.card_equiv (Equiv.swap u g)
  intro w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : w = u
  · subst h1; rw [Equiv.swap_apply_left]
    simp only [SimpleGraph.irrefl]
  · by_cases h2 : w = g
    · subst h2; rw [Equiv.swap_apply_right]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact adj_same_key P hu hg h1 h2

noncomputable def red (γ : ℝ) (g : Fin n) (x : ℕ) : ℕ :=
  if x = gsize P g then x else delta P γ g * (x / delta P γ g)

theorem delta_pos (γ : ℝ) (g : Fin n) : 1 ≤ delta P γ g := le_max_left _ _

theorem red_facts (γ : ℝ) (g : Fin n) (x : ℕ) (hx : x ≤ gsize P g) :
    red P γ g x ≤ x ∧ red P γ g x ∈ Dset P γ g ∧
      x - red P γ g x ≤ ⌊γ * (gsize P g : ℝ)⌋₊ := by
  have hd := delta_pos P γ g
  have e1 := Nat.div_add_mod x (delta P γ g)
  have e2 := Nat.mod_lt x (show 0 < delta P γ g by omega)
  have e3 : delta P γ g - 1 ≤ ⌊γ * (gsize P g : ℝ)⌋₊ := by
    unfold delta; omega
  unfold red
  split_ifs with h
  · refine ⟨le_rfl, ?_, by omega⟩
    rw [h]; unfold Dset; exact Finset.mem_insert_self _ _
  · refine ⟨by omega, ?_, by omega⟩
    unfold Dset
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, dvd_mul_right _ _⟩

theorem sum_gsize_le : ∑ g ∈ groups P, gsize P g ≤ n := by
  have : ∑ g ∈ groups P, gsize P g = ((groups P).biUnion (groupOf P)).card := by
    rw [Finset.card_biUnion]; rfl
    intro g hg g' hg' hne; exact groups_disj P hg hg' hne
  rw [this]
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

theorem groups_disj' : ((groups P : Set (Fin n))).PairwiseDisjoint (groupOf P) := by
  intro g hg g' hg' hne; exact groups_disj P hg hg' hne

theorem lemma_5_1_pf {n : ℕ} (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (S : Finset (Fin n)) :
    ∃ S' : Finset (Fin n), S' ∩ Z P = S ∩ Z P ∧ Allowed P γ (S' \ Z P) ∧
      |(S'.card : ℝ) - S.card| ≤ γ * n ∧
      (cutCount (H P) S : ℝ) - 2 * γ * ((H P).edgeFinset.card : ℝ) ≤ cutCount (H P) S' := by
  set x : Fin n → ℕ := fun g => (S ∩ groupOf P g).card with hxdef
  have hxle : ∀ g, x g ≤ gsize P g := fun g => Finset.card_le_card Finset.inter_subset_right
  have hR : ∀ g, ∃ T ⊆ S ∩ groupOf P g, T.card = x g - red P γ g (x g) := by
    intro g
    exact Finset.exists_subset_card_eq (show x g - red P γ g (x g) ≤ (S ∩ groupOf P g).card by
      simp only [hxdef]; omega)
  choose R hRsub hRcard using hR
  set RR := (groups P).biUnion R with hRR
  have hRdisj : ((groups P : Set (Fin n))).PairwiseDisjoint R := by
    intro g hg g' hg' hne
    exact Disjoint.mono ((hRsub g).trans Finset.inter_subset_right)
      ((hRsub g').trans Finset.inter_subset_right) (groups_disj P hg hg' hne)
  have hRS : RR ⊆ S := by
    intro v hv; obtain ⟨g, _, hv⟩ := Finset.mem_biUnion.1 hv
    exact (Finset.mem_inter.1 (hRsub g hv)).1
  have hRret : ∀ v ∈ RR, ¬ Rejected P v := by
    intro v hv; obtain ⟨g, _, hv⟩ := Finset.mem_biUnion.1 hv
    exact rej_of_mem P (Finset.mem_inter.1 (hRsub g hv)).2
  have hRG : ∀ g ∈ groups P, RR ∩ groupOf P g = R g := by
    intro g hg
    ext v
    simp only [hRR, Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨g', hg', hv⟩, hvg⟩
      by_cases e : g' = g
      · rw [← e]; exact hv
      · exact absurd hvg (Finset.disjoint_left.1 (groups_disj P hg' hg e)
          ((Finset.mem_inter.1 (hRsub g' hv)).2))
    · intro hv; exact ⟨⟨g, hg, hv⟩, (Finset.mem_inter.1 (hRsub g hv)).2⟩
  have hRcardsum : RR.card = ∑ g ∈ groups P, (R g).card := Finset.card_biUnion hRdisj
  have hRfl : ∀ g ∈ groups P, ((R g).card : ℝ) ≤ γ * gsize P g := by
    intro g _
    rw [hRcard]
    have h1 := (red_facts P γ g (x g) (hxle g)).2.2
    have h2 : (⌊γ * (gsize P g : ℝ)⌋₊ : ℝ) ≤ γ * gsize P g :=
      Nat.floor_le (by positivity)
    exact le_trans (by exact_mod_cast h1) h2
  refine ⟨S \ RR, ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff, Z, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun h => hRret v h h3⟩, h3⟩
  · intro g hg
    have e : (S \ RR) \ Z P ∩ groupOf P g = (S ∩ groupOf P g) \ R g := by
      rw [← hRG g hg]
      ext v
      simp only [Finset.mem_inter, Finset.mem_sdiff, Z, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, _⟩, h4⟩; exact ⟨⟨h1, h4⟩, fun h => h2 h.1⟩
      · rintro ⟨⟨h1, h4⟩, h2⟩
        exact ⟨⟨⟨h1, fun h => h2 ⟨h, h4⟩⟩, rej_of_mem P h4⟩, h4⟩
    rw [e, Finset.card_sdiff_of_subset (hRsub g), hRcard]
    have := red_facts P γ g (x g) (hxle g)
    have h1 : (S ∩ groupOf P g).card - (x g - red P γ g (x g)) = red P γ g (x g) := by
      simp only [hxdef] at this ⊢; omega
    rw [h1]; exact this.2.1
  · have hc : ((S \ RR).card : ℝ) = S.card - RR.card := by
      rw [Finset.card_sdiff_of_subset hRS]
      have := Finset.card_le_card hRS
      push_cast [this]; ring
    rw [hc, show (S.card : ℝ) - RR.card - S.card = -RR.card by ring, abs_neg, abs_of_nonneg
      (by positivity), hRcardsum]
    push_cast
    calc ∑ g ∈ groups P, ((R g).card : ℝ) ≤ ∑ g ∈ groups P, γ * gsize P g :=
          Finset.sum_le_sum hRfl
      _ = γ * ∑ g ∈ groups P, (gsize P g : ℝ) := by rw [Finset.mul_sum]
      _ ≤ γ * n := by
          apply mul_le_mul_of_nonneg_left _ hγ0.le
          exact_mod_cast sum_gsize_le P
  · have hcut := cut_moved P (S \ RR) S
    have e1 : S \ (S \ RR) = RR := Finset.sdiff_sdiff_eq_self hRS
    have e2 : (S \ RR) \ S = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]; exact Finset.sdiff_subset
    rw [e1, e2, Finset.sum_empty, add_zero] at hcut
    have hdeg : (∑ u ∈ RR, (H P).degree u : ℝ) ≤ 2 * γ * ((H P).edgeFinset.card : ℝ) := by
      rw [hRR, Finset.sum_biUnion hRdisj]
      have hrow : ∀ g ∈ groups P, (∑ u ∈ R g, ((H P).degree u : ℝ)) =
          (R g).card * (H P).degree g := by
        intro g hg
        rw [Finset.sum_congr rfl (fun u hu => by
          rw [degree_group P (Finset.mem_inter.1 (hRsub g hu)).2 hg]), Finset.sum_const,
          nsmul_eq_mul]
      rw [Finset.sum_congr rfl hrow]
      have hgrp : ∀ g ∈ groups P, (∑ u ∈ groupOf P g, ((H P).degree u : ℝ)) =
          gsize P g * (H P).degree g := by
        intro g hg
        rw [Finset.sum_congr rfl (fun u hu => by rw [degree_group P hu hg]), Finset.sum_const,
          nsmul_eq_mul, gsize_eq]
      calc ∑ g ∈ groups P, ((R g).card : ℝ) * (H P).degree g
          ≤ ∑ g ∈ groups P, γ * gsize P g * (H P).degree g :=
            Finset.sum_le_sum (fun g hg => mul_le_mul_of_nonneg_right (hRfl g hg) (by positivity))
        _ = γ * ∑ g ∈ groups P, ∑ u ∈ groupOf P g, ((H P).degree u : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun g hg => ?_)
            rw [hgrp g hg]; ring
        _ = γ * ∑ u ∈ (groups P).biUnion (groupOf P), ((H P).degree u : ℝ) := by
            rw [Finset.sum_biUnion (groups_disj' P)]
        _ ≤ γ * ∑ u, ((H P).degree u : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hγ0.le
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => by positivity)
        _ = 2 * γ * ((H P).edgeFinset.card : ℝ) := by
            have := (H P).sum_degrees_eq_twice_card_edges
            have h' : (∑ u, ((H P).degree u : ℝ)) = 2 * ((H P).edgeFinset.card : ℝ) := by
              exact_mod_cast this
            rw [h']; ring
    have hcut' : (cutCount (H P) S : ℝ) ≤ cutCount (H P) (S \ RR) + ∑ u ∈ RR, ((H P).degree u : ℝ) := by
      exact_mod_cast hcut
    linarith

end L51
end IntervalMaxCutEPTAS.MC1

open IntervalMaxCutEPTAS.Scheme

theorem solution {n : ℕ} (P : Setup n) (hb : 4 ≤ P.b) (hθ : P.θ < 2 * bigM n)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (S : Finset (Fin n)) :
    ∃ S' : Finset (Fin n), S' ∩ Z P = S ∩ Z P ∧ Allowed P γ (S' \ Z P) ∧
      |(S'.card : ℝ) - S.card| ≤ γ * n ∧
      (cutCount (H P) S : ℝ) - 2 * γ * ((H P).edgeFinset.card : ℝ) ≤ cutCount (H P) S' :=
  IntervalMaxCutEPTAS.MC1.lemma_5_1_pf P hb hθ γ hγ0 hγ1 S
