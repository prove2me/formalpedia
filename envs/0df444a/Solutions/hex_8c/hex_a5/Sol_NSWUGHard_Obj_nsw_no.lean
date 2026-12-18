-- Prove2me | solution 1 for NSWUGHard.Obj.nsw_no
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:06:34.457636+00:00
-- url     : https://prove2.me/submissions/dcd1273e-cff3-4642-9c88-d5ec8e157de7

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

namespace NSWUGHard.Obj.NswNo_pf
open NSWUGHard NSWUGHard.Family2Instance

theorem bv_update {N G : Type} [Fintype G] [DecidableEq G] (v : N → G → ℝ) (Y : Allocation N G)
    (g0 : G) (o : Option N) (w : N) :
    bundleValue v (Function.update Y g0 o) w =
      bundleValue v Y w - (if Y g0 = some w then v w g0 else 0) +
        (if o = some w then v w g0 else 0) := by
  unfold bundleValue
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ g0)]
  have : ∑ x ∈ Finset.univ.erase g0,
      (if Function.update Y g0 o x = some w then v w x else 0) =
      ∑ x ∈ Finset.univ.erase g0, (if Y x = some w then v w x else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  ring

theorem bv_nonneg {N G : Type} [Fintype G] (v : N → G → ℝ) (hv : ∀ u g, 0 ≤ v u g)
    (Y : Allocation N G) (w : N) : 0 ≤ bundleValue v Y w := by
  unfold bundleValue
  apply Finset.sum_nonneg
  intro g _
  split_ifs
  · exact hv w g
  · exact le_refl _

theorem bv_single {N G : Type} [Fintype G] (v : N → G → ℝ) (hv : ∀ u g, 0 ≤ v u g)
    (Y : Allocation N G) (w : N) (g : G) (hg : Y g = some w) : v w g ≤ bundleValue v Y w := by
  unfold bundleValue
  have hnn : ∀ g' ∈ Finset.univ, 0 ≤ (if Y g' = some w then v w g' else 0) := by
    intro g' _
    split_ifs
    · exact hv w g'
    · exact le_refl _
  have key := Finset.single_le_sum hnn (Finset.mem_univ g)
  rw [if_pos hg] at key
  exact key

theorem bv_pair {N G : Type} [Fintype G] (v : N → G → ℝ) (hv : ∀ u g, 0 ≤ v u g)
    (Y : Allocation N G) (w : N) (g1 g2 : G) (hne : g1 ≠ g2) (hg1 : Y g1 = some w)
    (hg2 : Y g2 = some w) : v w g1 + v w g2 ≤ bundleValue v Y w := by
  unfold bundleValue
  have hnn : ∀ g' ∈ Finset.univ, 0 ≤ (if Y g' = some w then v w g' else 0) := by
    intro g' _
    split_ifs
    · exact hv w g'
    · exact le_refl _
  have key := Finset.sum_le_sum_of_subset_of_nonneg (s := {g1, g2}) (Finset.subset_univ _)
    (fun g' h _ => hnn g' h)
  rw [Finset.sum_pair hne, if_pos hg1, if_pos hg2] at key
  exact key

/-- Split of a bundle value along a set of goods `s`; on `sᶜ` all values of `w` vanish except on
the goods of `t ⊆ sᶜ`. -/
theorem bv_bound {N G : Type} [Fintype G] (v : N → G → ℝ) (hv : ∀ u g, 0 ≤ v u g)
    (Y : Allocation N G) (w : N) (s : Finset G) (c : ℝ) (hc : 0 ≤ c) (k : ℕ)
    (T : Finset G) (hT : T.card ≤ k) (hTs : ∀ g ∈ T, g ∉ s)
    (hout : ∀ g, g ∉ s → Y g = some w → g ∉ T → v w g = 0)
    (hin : ∀ g ∈ T, v w g ≤ c) :
    bundleValue v Y w ≤ ∑ g ∈ s, v w g + k * c := by
  unfold bundleValue
  rw [← Finset.sum_add_sum_compl s]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro g _
    split_ifs
    · exact le_refl _
    · exact hv w g
  · calc ∑ g ∈ sᶜ, (if Y g = some w then v w g else 0)
        ≤ ∑ g ∈ T, c := by
          rw [← Finset.sum_filter]
          calc ∑ g ∈ sᶜ.filter (fun g => Y g = some w), v w g
              ≤ ∑ g ∈ T, v w g := by
                rw [← Finset.sum_filter_add_sum_filter_not (sᶜ.filter (fun g => Y g = some w))
                  (fun g => g ∈ T)]
                have h0 : ∑ g ∈ (sᶜ.filter (fun g => Y g = some w)).filter (fun g => g ∉ T),
                    v w g = 0 := by
                  apply Finset.sum_eq_zero
                  intro g hg
                  simp only [Finset.mem_filter, Finset.mem_compl] at hg
                  exact hout g hg.1.1 hg.1.2 hg.2
                rw [h0, add_zero]
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro g hg; simp only [Finset.mem_filter] at hg; exact hg.2
                · intro g _ _; exact hv w g
            _ ≤ ∑ g ∈ T, c := Finset.sum_le_sum hin
      _ = T.card * c := by simp
      _ ≤ k * c := by
          apply mul_le_mul_of_nonneg_right _ hc
          exact_mod_cast hT

theorem amgm {ι : Type} (s : Finset ι) (z : ι → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) (hs : s.Nonempty) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / s.card) ^ s.card := by
  have h := Real.geom_mean_le_arith_mean s (fun _ => 1) z (by intros; norm_num)
    (by simp [hs.card_pos]) hz
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  calc ∏ i ∈ s, z i = ((∏ i ∈ s, z i) ^ ((s.card : ℝ)⁻¹)) ^ s.card :=
        (Real.rpow_inv_natCast_pow (Finset.prod_nonneg hz) hs.card_pos.ne').symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg hz) _) h _

end NSWUGHard.Obj.NswNo_pf

open NSWUGHard NSWUGHard.Family2Instance NSWUGHard.Obj.NswNo_pf in
theorem solution (ε : ℚ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (I : Family2Instance)
    (h : fam2NoProp ε I) (X : Allocation (Fin I.inst.n) (Fin I.inst.m)) :
    nashWelfare I.inst.realVal X ≤
      (1 / (ε : ℝ) + 1 + ε) ^ ((2 : ℝ) / 3) * (3 * (65 / 81 + 3 * (ε : ℝ))) ^ ((1 : ℝ) / 3) *
        (I.inst.n : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨hF, hNo⟩ := h
  obtain ⟨hn, hnn, _hgrp, hlarge, hval, hnl⟩ := hF
  have he0 : (0 : ℝ) < ε := by exact_mod_cast hε0
  have he1 : (ε : ℝ) ≤ 1 / 2 := by
    have : ((ε : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hε
    simpa using this
  have hv0 : ∀ u g, 0 ≤ I.inst.realVal u g := fun u g => by
    simp only [AddInstance.realVal]; exact_mod_cast hnn u g
  have hvL : ∀ g j u, I.large g = some j →
      I.inst.realVal u g = if I.group u = j then 1 / (ε : ℝ) else 0 := by
    intro g j u hg
    simp only [AddInstance.realVal, hval g j u hg]
    split_ifs <;> push_cast <;> rfl
  have hvN : ∀ u, ∑ g ∈ Finset.univ.filter (fun g => I.large g = none), I.inst.realVal u g
      ≤ 1 + ε := by
    intro u
    have := hnl u
    have h2 : ((∑ g ∈ Finset.univ.filter (fun g => I.large g = none), I.inst.val u g : ℚ) : ℝ)
        ≤ ((1 + ε : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    simpa [AddInstance.realVal] using h2
  have hnr : (0 : ℝ) < I.inst.n := by exact_mod_cast hn
  have hK : 0 ≤ (1 / (ε : ℝ) + 1 + ε) ^ ((2 : ℝ) / 3) *
      (3 * (65 / 81 + 3 * (ε : ℝ))) ^ ((1 : ℝ) / 3) * (I.inst.n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    positivity
  obtain ⟨Y, hY⟩ := Finite.exists_max
    (fun Y : Allocation (Fin I.inst.n) (Fin I.inst.m) => ∏ u, bundleValue I.inst.realVal Y u)
  have hPX : nashWelfare I.inst.realVal X ≤ nashWelfare I.inst.realVal Y := by
    unfold nashWelfare
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun u _ => bv_nonneg _ hv0 X u) (hY X)
      (by positivity)
  refine le_trans hPX ?_
  by_cases hP0 : ∏ u, bundleValue I.inst.realVal Y u = 0
  · unfold nashWelfare
    rw [hP0, Real.zero_rpow (by simp [hn.ne'])]
    exact hK
  have hpos : ∀ u, 0 < bundleValue I.inst.realVal Y u := by
    intro u
    rcases (bv_nonneg _ hv0 Y u).lt_or_eq with h | h
    · exact h
    · exact absurd (Finset.prod_eq_zero (Finset.mem_univ u) h.symm) hP0
  -- an agent of group `j` without an own large good
  have free : ∀ (j : Fin I.k) (gs : Fin I.inst.m), I.large gs = some j →
      (∀ u, I.group u = j → ∀ g, I.large g = some j → Y g = some u →
        ∃ g', g' ≠ gs ∧ I.large g' = some j ∧ Y g' = some u) →
      ∃ u', I.group u' = j ∧ ∀ g, I.large g = some j → Y g ≠ some u' := by
    intro j gs hgs hh
    by_contra hcon
    push_neg at hcon
    have hsub : (Finset.univ.filter (fun u => I.group u = j)).image some ⊆
        ((Finset.univ.filter (fun g => I.large g = some j)).erase gs).image Y := by
      intro o ho
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ho
      obtain ⟨u, hu, rfl⟩ := ho
      obtain ⟨g, hg, hYg⟩ := hcon u hu
      obtain ⟨g', hne, hg', hYg'⟩ := hh u hu g hg hYg
      exact Finset.mem_image.mpr ⟨g', Finset.mem_erase.mpr ⟨hne, by simp [hg']⟩, hYg'⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at h1
    have h2 := Finset.card_image_le (s := (Finset.univ.filter (fun g => I.large g = some j)).erase gs)
      (f := Y)
    have h3 := Finset.card_erase_of_mem (s := Finset.univ.filter (fun g => I.large g = some j))
      (a := gs) (by simp [hgs])
    have h4 := hlarge j
    have h5 : 1 ≤ (Finset.univ.filter (fun g => I.large g = some j)).card :=
      Finset.card_pos.mpr ⟨gs, by simp [hgs]⟩
    omega
  -- (C1) every large good is held by an agent of its group
  have C1 : ∀ g j, I.large g = some j → ∃ u, Y g = some u ∧ I.group u = j := by
    intro g j hg
    by_contra hcon
    push_neg at hcon
    obtain ⟨u', hu'j, hu'⟩ := free j g hg (by
      intro u hu g1 hg1 hY1
      refine ⟨g1, ?_, hg1, hY1⟩
      rintro rfl
      exact hcon u hY1 hu)
    have hlt : ∏ u, bundleValue I.inst.realVal Y u <
        ∏ u, bundleValue I.inst.realVal (Function.update Y g (some u')) u := by
      apply Finset.prod_lt_prod (fun u _ => hpos u)
      · intro w _
        rw [bv_update]
        have hz : ∀ hw : Y g = some w, I.inst.realVal w g = 0 := fun hw => by
          rw [hvL g j w hg, if_neg (hcon w hw)]
        split_ifs with hw1 hw2
        · rw [hz hw1]; linarith [hv0 w g]
        · rw [hz hw1]; linarith
        · linarith [hv0 w g]
        · linarith
      · refine ⟨u', Finset.mem_univ _, ?_⟩
        rw [bv_update, if_neg (hu' g hg), if_pos rfl, hvL g j u' hg, if_pos hu'j]
        have : 0 < 1 / (ε : ℝ) := by positivity
        linarith
    exact absurd (hY _) (not_le.mpr hlt)
  -- (C2) nobody holds two large goods of their own group
  have C2 : ∀ u g1 g2, Y g1 = some u → Y g2 = some u → I.large g1 = some (I.group u) →
      I.large g2 = some (I.group u) → g1 = g2 := by
    intro u g1 g2 h1 h2 hl1 hl2
    by_contra hne
    obtain ⟨u', hu'j, hu'⟩ := free (I.group u) g2 hl2 (by
      intro w hw g hg hYg
      by_cases hgg : g = g2
      · subst hgg
        have : w = u := Option.some_injective _ (hYg.symm.trans h2)
        subst this
        exact ⟨g1, hne, hl1, h1⟩
      · exact ⟨g, hgg, hg, hYg⟩)
    have hu'u : u' ≠ u := by
      rintro rfl
      exact hu' g1 hl1 h1
    have hvu : bundleValue I.inst.realVal (Function.update Y g2 (some u')) u =
        bundleValue I.inst.realVal Y u - 1 / ε := by
      rw [bv_update, if_pos h2, if_neg (by simpa using hu'u), hvL g2 _ u hl2, if_pos rfl]
      ring
    have hvu' : bundleValue I.inst.realVal (Function.update Y g2 (some u')) u' =
        bundleValue I.inst.realVal Y u' + 1 / ε := by
      rw [bv_update, if_neg (hu' g2 hl2), if_pos rfl, hvL g2 _ u' hl2, if_pos hu'j]
      ring
    have hoth : ∀ w, w ≠ u → w ≠ u' →
        bundleValue I.inst.realVal (Function.update Y g2 (some u')) w =
          bundleValue I.inst.realVal Y w := by
      intro w hwu hwu'
      have e1 : Y g2 ≠ some w := by
        rw [h2]; intro hh; exact hwu (Option.some_injective _ hh).symm
      have e2 : (some u' : Option (Fin I.inst.n)) ≠ some w := by
        intro hh; exact hwu' (Option.some_injective _ hh).symm
      rw [bv_update, if_neg e1, if_neg e2]
      ring
    have hbu : 2 / (ε : ℝ) ≤ bundleValue I.inst.realVal Y u := by
      have := bv_pair _ hv0 Y u g1 g2 hne h1 h2
      rw [hvL g1 _ u hl1, hvL g2 _ u hl2, if_pos rfl] at this
      have e : 2 / (ε : ℝ) = 1 / ε + 1 / ε := by ring
      linarith
    have hbu' : bundleValue I.inst.realVal Y u' ≤ 1 + ε := by
      have := bv_bound _ hv0 Y u' (Finset.univ.filter (fun g => I.large g = none)) (1 / ε)
        (by positivity) 0 ∅ (by simp) (by simp)
        (by
          intro g hg hYg _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hg
          rw [hvL g j u' hj, if_neg]
          intro hgj
          rw [← hgj, hu'j] at hj
          exact hu' g hj hYg)
        (by simp)
      simp only [CharP.cast_eq_zero, zero_mul, add_zero] at this
      linarith [hvN u']
    have hc : 0 < 1 / (ε : ℝ) := by positivity
    have h1e : 1 + (ε : ℝ) < 1 / ε := by
      rw [lt_div_iff₀ he0]; nlinarith
    have key : bundleValue I.inst.realVal Y u * bundleValue I.inst.realVal Y u' <
        bundleValue I.inst.realVal (Function.update Y g2 (some u')) u *
          bundleValue I.inst.realVal (Function.update Y g2 (some u')) u' := by
      rw [hvu, hvu']
      have hd : 0 < bundleValue I.inst.realVal Y u - bundleValue I.inst.realVal Y u' - 1 / ε := by
        have : 2 / (ε : ℝ) = 1 / ε + 1 / ε := by ring
        linarith
      nlinarith [mul_pos hc hd]
    have hmem : u' ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hu'u, Finset.mem_univ u'⟩
    have hP' : ∏ w, bundleValue I.inst.realVal Y w <
        ∏ w, bundleValue I.inst.realVal (Function.update Y g2 (some u')) w := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase _ (fun w => bundleValue I.inst.realVal
          (Function.update Y g2 (some u')) w) (Finset.mem_univ u),
        ← Finset.mul_prod_erase _ _ hmem,
        ← Finset.mul_prod_erase _ (fun w => bundleValue I.inst.realVal
          (Function.update Y g2 (some u')) w) hmem]
      have hrest : ∏ w ∈ (Finset.univ.erase u).erase u',
          bundleValue I.inst.realVal (Function.update Y g2 (some u')) w =
          ∏ w ∈ (Finset.univ.erase u).erase u', bundleValue I.inst.realVal Y w := by
        apply Finset.prod_congr rfl
        intro w hw
        simp only [Finset.mem_erase] at hw
        exact hoth w hw.2.1 hw.1
      rw [hrest]
      have hrpos : 0 < ∏ w ∈ (Finset.univ.erase u).erase u', bundleValue I.inst.realVal Y w :=
        Finset.prod_pos (fun w _ => hpos w)
      calc _ = (bundleValue I.inst.realVal Y u * bundleValue I.inst.realVal Y u') *
              ∏ w ∈ (Finset.univ.erase u).erase u', bundleValue I.inst.realVal Y w := by ring
        _ < (bundleValue I.inst.realVal (Function.update Y g2 (some u')) u *
              bundleValue I.inst.realVal (Function.update Y g2 (some u')) u') *
              ∏ w ∈ (Finset.univ.erase u).erase u', bundleValue I.inst.realVal Y w :=
            mul_lt_mul_of_pos_right key hrpos
        _ = _ := by ring
    exact absurd (hY _) (not_le.mpr hP')
  -- characterization of the valued-large recipients of `Y`
  set V := valuedLargeRecipients ε I Y with hVdef
  have hεq : (1 / ε : ℚ) ≠ 0 := one_div_ne_zero hε0.ne'
  have memV : ∀ u, u ∈ V ↔ ∃ g, Y g = some u ∧ I.large g = some (I.group u) := by
    intro u
    simp only [hVdef, valuedLargeRecipients, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, hYg, hs, hv⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
      rw [hval g j u hj] at hv
      split_ifs at hv with hgj
      · exact ⟨g, hYg, by rw [hgj]; exact hj⟩
      · exact absurd hv.symm hεq
    · rintro ⟨g, hYg, hj⟩
      refine ⟨g, hYg, by simp [hj], ?_⟩
      rw [hval g _ u hj, if_pos rfl]
  set L := Finset.univ.filter (fun g : Fin I.inst.m => (I.large g).isSome = true) with hL
  have hLimg : L.image Y = V.image some := by
    ext o
    simp only [Finset.mem_image, hL, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, hs, rfl⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨u, hYu, hgu⟩ := C1 g j hj
      exact ⟨u, (memV u).mpr ⟨g, hYu, by rw [hgu]; exact hj⟩, hYu.symm⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨g, hYg, hg⟩ := (memV u).mp hu
      exact ⟨g, by simp [hg], hYg⟩
  have hinj : Set.InjOn Y L := by
    intro g1 hg1 g2 hg2 he
    simp only [hL, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg1 hg2
    obtain ⟨j1, hj1⟩ := Option.isSome_iff_exists.mp hg1
    obtain ⟨j2, hj2⟩ := Option.isSome_iff_exists.mp hg2
    obtain ⟨u, hYu, hgu⟩ := C1 g1 j1 hj1
    obtain ⟨u2, hYu2, hgu2⟩ := C1 g2 j2 hj2
    have hu2 : u2 = u := Option.some_injective _ (hYu2.symm.trans (he.symm.trans hYu))
    rw [hu2] at hYu2 hgu2
    exact C2 u g1 g2 hYu hYu2 (by rw [hgu]; exact hj1) (by rw [hgu2]; exact hj2)
  have hcardV : V.card = L.card := by
    have := congrArg Finset.card hLimg
    rw [Finset.card_image_of_injOn hinj,
      Finset.card_image_of_injective _ (Option.some_injective _)] at this
    exact this.symm
  have hLsum : L.card = ∑ j : Fin I.k, (Finset.univ.filter (fun g => I.large g = some j)).card := by
    simp only [hL, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    cases hg : I.large g with
    | none => simp
    | some j0 => simp
  have hN : I.inst.n = ∑ j : Fin I.k, (Finset.univ.filter (fun u => I.group u = j)).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := I.group) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa using this
  have hcount : 3 * V.card = 2 * I.inst.n := by
    rw [hcardV, hLsum, hN, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hlarge j)
  -- values of the valued-large recipients
  have hbV : ∀ u ∈ V, bundleValue I.inst.realVal Y u ≤ 1 / ε + 1 + ε := by
    intro u hu
    obtain ⟨g0, hYg0, hg0⟩ := (memV u).mp hu
    have := bv_bound _ hv0 Y u (Finset.univ.filter (fun g => I.large g = none)) (1 / ε)
      (by positivity) 1 {g0} (by simp) (by simp [hg0])
      (by
        intro g hg hYg hgT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [Finset.mem_singleton] at hgT
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hg
        rw [hvL g j u hj, if_neg]
        intro hgj
        rw [← hgj] at hj
        exact hgT (C2 u g g0 hYg hYg0 hj hg0))
      (by
        intro g hgT
        simp only [Finset.mem_singleton] at hgT
        subst hgT
        rw [hvL g _ u hg0, if_pos rfl])
    simp only [Nat.cast_one, one_mul] at this
    linarith [hvN u]
  -- the remaining agents
  set W := Finset.univ.filter (fun u => u ∉ V) with hW
  have hWsum := hNo Y hcount
  have hWcard : W.card = I.inst.n - V.card := by
    rw [hW, Finset.filter_not, Finset.card_sdiff]
    simp
  have hWpos : 0 < W.card := by omega
  have hWr : (3 * W.card : ℝ) = I.inst.n := by
    have : 3 * W.card = I.inst.n := by omega
    exact_mod_cast this
  set A : ℝ := 1 / (ε : ℝ) + 1 + ε with hAdef
  set b' : ℝ := 3 * (65 / 81 + 3 * (ε : ℝ)) / I.inst.n with hb'def
  have hA : 0 ≤ A := by positivity
  have hb' : 0 ≤ b' := by positivity
  have hprodW : ∏ u ∈ W, bundleValue I.inst.realVal Y u ≤ b' ^ W.card := by
    have hWc : (0 : ℝ) < W.card := by exact_mod_cast hWpos
    calc ∏ u ∈ W, bundleValue I.inst.realVal Y u
        ≤ ((∑ u ∈ W, bundleValue I.inst.realVal Y u) / W.card) ^ W.card :=
          amgm W _ (fun u _ => bv_nonneg _ hv0 Y u) (Finset.card_pos.mp hWpos)
      _ ≤ ((65 / 81 + 3 * (ε : ℝ)) / W.card) ^ W.card := by
          apply pow_le_pow_left₀
          · exact div_nonneg (Finset.sum_nonneg fun u _ => bv_nonneg _ hv0 Y u) hWc.le
          · exact div_le_div_of_nonneg_right hWsum hWc.le
      _ = b' ^ W.card := by
          congr 1
          rw [hb'def, ← hWr]
          field_simp
  have hprodV : ∏ u ∈ V, bundleValue I.inst.realVal Y u ≤ A ^ V.card := by
    calc ∏ u ∈ V, bundleValue I.inst.realVal Y u ≤ ∏ u ∈ V, A :=
          Finset.prod_le_prod (fun u _ => bv_nonneg _ hv0 Y u) hbV
      _ = A ^ V.card := Finset.prod_const _
  have hprod : ∏ u, bundleValue I.inst.realVal Y u ≤ A ^ V.card * b' ^ (I.inst.n - V.card) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u => u ∈ V)
      (fun u => bundleValue I.inst.realVal Y u)
    have hfV : Finset.univ.filter (fun u => u ∈ V) = V := by ext; simp
    rw [hfV] at hsplit
    rw [← hsplit, ← hWcard]
    exact mul_le_mul hprodV hprodW (Finset.prod_nonneg fun u _ => bv_nonneg _ hv0 Y u)
      (by positivity)
  have hk : (V.card : ℝ) / I.inst.n = 2 / 3 := by
    rw [div_eq_div_iff hnr.ne' (by norm_num)]
    have : (3 * V.card : ℝ) = 2 * I.inst.n := by exact_mod_cast hcount
    linarith
  have hl : ((I.inst.n - V.card : ℕ) : ℝ) / I.inst.n = 1 / 3 := by
    have hle : V.card ≤ I.inst.n := by omega
    rw [Nat.cast_sub hle, div_eq_div_iff hnr.ne' (by norm_num)]
    have : (3 * V.card : ℝ) = 2 * I.inst.n := by exact_mod_cast hcount
    linarith
  unfold nashWelfare
  simp only [Fintype.card_fin]
  calc (∏ u, bundleValue I.inst.realVal Y u) ^ ((1 : ℝ) / I.inst.n)
      ≤ (A ^ V.card * b' ^ (I.inst.n - V.card)) ^ ((1 : ℝ) / I.inst.n) :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun u _ => bv_nonneg _ hv0 Y u) hprod
          (by positivity)
    _ = A ^ ((2 : ℝ) / 3) * (3 * (65 / 81 + 3 * (ε : ℝ))) ^ ((1 : ℝ) / 3) *
          (I.inst.n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [← Real.rpow_natCast A, ← Real.rpow_natCast b', ← Real.rpow_mul hA,
          ← Real.rpow_mul hb']
        rw [show (V.card : ℝ) * (1 / I.inst.n) = V.card / I.inst.n by ring, hk]
        rw [show ((I.inst.n - V.card : ℕ) : ℝ) * (1 / I.inst.n) =
          ((I.inst.n - V.card : ℕ) : ℝ) / I.inst.n by ring, hl]
        rw [hb'def, Real.div_rpow (by positivity) hnr.le, Real.rpow_neg hnr.le, div_eq_mul_inv]
        ring_nf
