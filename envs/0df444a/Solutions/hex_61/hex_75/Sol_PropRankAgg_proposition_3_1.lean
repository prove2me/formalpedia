-- Prove2me | solution 1 for PropRankAgg.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:43:06.847255+00:00
-- url     : https://prove2.me/submissions/ee51bf7b-0356-4f38-8fac-4d942a59b9f7

import Mathlib
import Definitions.hex_69.hex_67.Def_PropRankAgg_SquaredKemeny
import Definitions.hex_92.hex_f5.Def_PropRankAgg_AppendixB

import Theorems.hex_3a.hex_b0.Thm_PropRankAgg_claim_B_1
import Theorems.hex_d0.hex_2b.Thm_PropRankAgg_claim_B_2
import Theorems.hex_33.hex_4e.Thm_PropRankAgg_claim_B_3
import Theorems.hex_1d.hex_c7.Thm_PropRankAgg_claim_B_4
import Theorems.hex_7b.hex_3a.Thm_PropRankAgg_claim_B_5
import Theorems.hex_e2.hex_41.Thm_PropRankAgg_claim_B_6

open ManipPotential PropRankAgg Finset

variable {n : ℕ}

private def above (o : Ranking (n+1)) := ((pairSet o).filter fun a => a.2 = 0).card
private def below (o : Ranking (n+1)) := ((pairSet o).filter fun a => a.1 = 0).card

private lemma splitZero (o : Ranking (n+1)) : above o + below o = n ∧ appB_d o = 1 + above o := by
  have ha : above o = (univ.filter fun x => o x < o 0).card := by
    apply card_bij (fun a _ => a.1)
    · rintro ⟨x,y⟩ h
      obtain ⟨h, rfl⟩ : (x,y) ∈ pairSet o ∧ y = 0 := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    · simp only [mem_filter]
      grind
    · intro x hx
      exact ⟨(x,0), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩, rfl⟩
  have hb : below o = (univ.filter fun x => o 0 < o x).card := by
    apply card_bij (fun a _ => a.2)
    · rintro ⟨x,y⟩ h
      obtain ⟨h, rfl⟩ : (x,y) ∈ pairSet o ∧ x = 0 := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    · simp only [mem_filter]
      grind
    · intro x hx
      exact ⟨(0,x), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩, rfl⟩
  rw [ha, hb]
  constructor
  · have h : (univ.filter (fun x => o x < o 0)).card + (univ.filter (fun x => o 0 < o x)).card =
        (univ.erase (0 : Fin (n+1))).card := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext x
        simp
      · simp only [disjoint_left, mem_filter]
        exact fun x hx hy => (not_lt.mpr hx.2.le) hy.2
    simpa using h
  · unfold appB_d
    congr 2
    ext x
    simp only [mem_filter, mem_univ, true_and, Ranking.Prefers, Fin.val_eq_zero_iff]
    grind

private lemma revPref (x y : Fin (n+1)) : (appB_rstar _).Prefers x y ↔ y < x := by
  simp [Ranking.Prefers, appB_rstar]

private lemma secondPref (x y : Fin (n+1)) :
    (appB_r2 _).Prefers x y ↔ (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ y < x) := by
  change (finRotate _ x.rev).val < (finRotate _ y.rev).val ↔ _
  rw [coe_finRotate, coe_finRotate]
  have hz : ((0 : Fin (n+1)) : ℕ) = 0 := rfl
  have rev (a : Fin (n+1)) : a.rev = Fin.last n ↔ a = 0 := by
    rw [Fin.ext_iff, Fin.val_rev, Fin.val_last]
    omega
  simp only [rev, Fin.val_rev]
  split_ifs <;> omega

private lemma weight (hn : 4 ≤ n) :
    15 * (n : ℝ) * appB_w1 (n+1) = 6 ∧ 15 * (n : ℝ) * appB_w (n+1) = 5*n - 2 := by
  have h := Nat.add_one_mul_choose_eq n 1
  rw [Nat.choose_one_right] at h
  have he : ((n : ℝ)+1) * n = ((n+1).choose 2 : ℝ) * 2 := by exact_mod_cast h
  have hp : (0 : ℝ) < ((n+1).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n+1)
  have a : 15 * (n : ℝ) * appB_w1 (n+1) = 6 := by
    unfold appB_w1
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    linarith
  refine ⟨a, ?_⟩
  unfold appB_w
  linarith

private lemma crossing (i j a b : Fin (n+1)) (hij : i.val + 1 = j.val) :
    Equiv.swap i j a < Equiv.swap i j b ↔
      (a < b ∧ ¬(a = i ∧ b = j)) ∨ (a = j ∧ b = i) := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

private lemma increment (r : Ranking (n+1)) (hr : r 0 = Fin.last n)
    (hlt : util r (appB_r1 _) < n.choose 2) :
    ∃ q : Ranking (n+1), q 0 = Fin.last n ∧ util q (appB_r1 _) = util r (appB_r1 _) + 1 := by
  have descent : ∃ i j : Fin (n+1), i.val + 1 = j.val ∧ j.val < n ∧ r.symm j < r.symm i := by
    by_contra! h
    have hs : StrictMono (fun a : Fin n => r.symm a.castSucc) := by
      cases n with
      | zero => exact fun i => i.elim0
      | succ n =>
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        apply lt_of_le_of_ne (h _ _ rfl i.succ.isLt)
        exact r.symm.injective.ne (by simp [Fin.ext_iff])
    let X := univ.erase (0 : Fin (n+1))
    have hc : X.card = n := by simp [X]
    have hpos (a : Fin (n+1)) (ha : a ∈ X) : (r a).val < n := by
      have h' := r.injective.ne (show a ≠ 0 from (mem_erase.mp ha).1)
      rw [hr] at h'
      exact Fin.val_lt_last h'
    apply hlt.not_ge
    conv_lhs => rw [← hc, ← card_product_filter_lt]
    unfold util
    apply card_le_card
    rintro ⟨a,b⟩ hab
    obtain ⟨hab',hab⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab'
    refine mem_filter.mpr ⟨mem_univ _, ?_, hab⟩
    let i : Fin n := ⟨_, hpos a ha⟩
    let j : Fin n := ⟨_, hpos b hb⟩
    have hij : i < j := hs.lt_iff_lt.mp (by change r.symm (r a) < r.symm (r b); simpa using hab)
    exact hij
  obtain ⟨i,j,hij,hj,hd⟩ := descent
  let q := r.trans (Equiv.swap i j)
  refine ⟨q, ?_, ?_⟩
  · change Equiv.swap i j (r 0) = _
    rw [hr, Equiv.swap_apply_of_ne_of_ne _ _]
    all_goals simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega
  · let A (p : Ranking (n+1)) := univ.filter (fun a : Fin (n+1) × Fin (n+1) =>
      p.Prefers a.1 a.2 ∧ (appB_r1 _).Prefers a.1 a.2)
    have hset : A q = insert (r.symm j,r.symm i) (A r) := by
      ext ⟨a,b⟩
      simp only [A, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq]
      change (Equiv.swap i j (r a) < Equiv.swap i j (r b) ∧ a < b) ↔ _ ∨ (r a < r b ∧ a < b)
      rw [crossing i j _ _ hij]
      simp only [← Equiv.eq_symm_apply]
      grind
    have hn : (r.symm j,r.symm i) ∉ A r := by
      intro ha
      have h : r (r.symm j) < r (r.symm i) := (mem_filter.mp ha).2.1
      simp only [Equiv.apply_symm_apply] at h
      omega
    exact (congrArg card hset).trans (card_insert_of_notMem hn)

private lemma third (t : ℕ) (ht : t ≤ n.choose 2) :
    ∃ r : Ranking (n+1), r 0 = Fin.last n ∧ util r (appB_r1 _) = t := by
  induction t with
  | zero =>
    refine ⟨appB_rstar _, ?_, ?_⟩
    · simp [appB_rstar]
    · rw [util, card_eq_zero, filter_eq_empty_iff]
      intro a _ h
      exact (revPref _ _ |>.mp h.1).not_gt h.2
  | succ t ih =>
    obtain ⟨r,hr,he⟩ := ih (by omega)
    rw [← he]
    exact increment r hr (by omega)

private lemma fourth (r : Ranking (n+1)) (hr : r 0 = Fin.last n) :
    ∃ q, AppBIsR4 r q := by
  let q := (r.trans Fin.revPerm).trans (finRotate _).symm
  have hz : ((0 : Fin (n+1)) : ℕ) = 0 := rfl
  refine ⟨q, ?_, ?_⟩
  · intro x hx
    have hx' : x = 0 := by omega
    have e : q x = Fin.last n := by
      apply (finRotate _).injective
      change finRotate _ ((finRotate _).symm (r x).rev) = _
      rw [Equiv.apply_symm_apply, hx', hr, Fin.rev_last, finRotate_last]
    rw [e, Fin.val_last]
  · intro x y hx hy
    have aux (a : Fin (n+1)) (ha : a.val ≠ 0) : (q a).val = n - (r a).val - 1 ∧ (r a).val < n := by
      have h := r.injective.ne (show a ≠ 0 by omega)
      rw [hr] at h
      have h' := Fin.val_lt_last h
      have hnz : (r a).rev ≠ 0 := by
        rw [ne_eq, Fin.ext_iff, Fin.val_rev]
        omega
      change ((finRotate _).symm (r a).rev).val = _ ∧ _
      rw [coe_finRotate_symm_of_ne_zero hnz, Fin.val_rev]
      omega
    have ax := aux x hx
    have ay := aux y hy
    unfold Ranking.Prefers
    omega

private lemma profile (hn : 4 ≤ n) (r3 r4 : Ranking (n+1)) (h3 : AppBIsR3 r3) (h4 : AppBIsR4 r3 r4) :
    IsProfile (appBProfile r3 r4) ∧ appBProfile r3 r4 (appB_r1 _) = appB_w1 (n+1) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1,h2⟩ := weight hn
  have ha : 0 ≤ appB_w1 (n+1) := by unfold appB_w1; positivity
  have hb : 0 ≤ appB_w (n+1) := by
    by_contra! h
    have h' := mul_neg_of_pos_of_neg (show 0 < 15 * (n : ℝ) by linarith) h
    linarith
  have htot : appB_w1 (n+1) + appB_w (n+1) + appB_w (n+1) + appB_w (n+1) = 1 := by
    unfold appB_w
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p
    unfold appBProfile
    split_ifs <;> constructor <;> linarith
  · simp [appBProfile, sum_add_distrib, htot]
  · have ne2 : appB_r1 (n+1) ≠ appB_r2 (n+1) := by
      intro e
      let a : Fin (n+1) := ⟨1, by omega⟩
      let b : Fin (n+1) := ⟨2, by omega⟩
      have h : (appB_r1 _).Prefers a b := by change 1 < (2 : ℕ); decide
      rw [e, secondPref] at h
      simp [a,b,Fin.ext_iff,Fin.lt_def] at h
    have ne (r : Ranking (n+1)) (h : (r 0).val + 1 = n+1) : appB_r1 _ ≠ r := by
      intro e
      rw [← e] at h
      change 0 + 1 = n+1 at h
      omega
    simp [appBProfile, ne2, ne r3 (h3.1 0 rfl), ne r4 (h4.1 0 rfl)]

theorem solution (m : ℕ) (hm : 5 ≤ m) :
    ∃ (R : Ranking m → ℝ) (p : Ranking m), IsProfile R ∧
      R p = ((m : ℝ) / 5) / (m.choose 2 : ℝ) ∧
      ∀ o : Ranking m, IsSqKOutput R o → util p o = 0 := by
  obtain _ | n := m
  · omega
  have hn : 4 ≤ n := by omega
  have hz : appB_z (n+1) ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    simp only [appB_z, Nat.add_sub_cancel, show n+1-2 = n-1 by omega]
    omega
  obtain ⟨r3,hr,hu⟩ := third _ hz
  have h3 : AppBIsR3 r3 := by
    refine ⟨?_, hu⟩
    intro x hx
    rw [show x = 0 from Fin.ext hx, hr, Fin.val_last]
  obtain ⟨r4,h4⟩ := fourth r3 hr
  obtain ⟨hp,hw⟩ := profile hn r3 r4 h3 h4
  refine ⟨appBProfile r3 r4, appB_r1 _, hp, hw, ?_⟩
  intro o ho
  have hΔ := claim_B_1 _ hm _ _ h3 h4 _ ho
  have hzero : appB_delta o (appB_rstar _) = 0 := by
    by_cases h : n+1 = 5 ∨ n+1 = 6
    · exact claim_B_4 _ h _ _ h3 h4 _ ho (claim_B_2 _ h _ _ h3 h4 _ ho hΔ)
    · have h' : 7 ≤ n+1 := by omega
      exact claim_B_5 _ h' _ _ h3 h4 _ ho (claim_B_3 _ h' _ _ h3 h4 _ ho hΔ)
  have hd := claim_B_6 _ hm _ _ h3 h4 _ ho hzero
  have hk : below o = 0 := by have hs := splitZero o; omega
  rw [util, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨a,b⟩ _ ⟨hab,hoab⟩
  change a < b at hab
  by_cases ha : a.val = 0
  · rw [below, card_eq_zero, filter_eq_empty_iff] at hk
    exact @hk (a,b) (mem_filter.mpr ⟨mem_univ _, hoab⟩) (Fin.ext ha)
  rw [appB_delta, card_eq_zero, filter_eq_empty_iff] at hzero
  exact @hzero (a,b) (mem_univ _) ⟨ha, (show b.val ≠ 0 by omega), hoab, (revPref _ _).mpr hab⟩
