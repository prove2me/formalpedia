-- Prove2me | solution 1 for DivQuotient.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T03:27:45.249586+00:00
-- url     : https://prove2.me/submissions/afef0bed-19e4-4575-bf3a-199321a5bcbc

import Mathlib
import Definitions.hex_cb.hex_0e.Def_DivQuotient_DQ

open MeasureTheory
open DivQuotient

private theorem sublin0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Lp ℝ ⊤ P → ℝ} (h : IsSublinear f) : f 0 = 0 := by
  have hh := h.2 2 0 (by norm_num)
  rw [smul_zero] at hh; linarith

private theorem sublin_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Lp ℝ ⊤ P → ℝ} (h : IsSublinear f) (a : ℝ) (X : Lp ℝ ⊤ P) (ha : 0 ≤ a) :
    f (a • X) = a * f X := by
  rcases ha.eq_or_lt with he|he
  · subst a; simp [sublin0 h]
  · exact h.2 _ _ he

private theorem pc_sublinear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ) (hα : α ∈ IndexSet abar)
    (hρ : ∀ β ∈ IndexSet abar, IsSublinear (ρ β))
    (hdec : IsDecreasingClass abar (fun b X => (ρ b X : EReal))) :
    AxPC (DQ (n := n) abar (fun b X => (ρ b X : EReal)) α) := by
  classical
  intro X d w hw v hv a b ha hb hab
  obtain ⟨hw, hwd⟩ := hw
  obtain ⟨hv, hvd⟩ := hv
  let W (p : Fin n → ℝ) := fun i => p i • X i
  let T (p : Fin n → ℝ) := ∑ i, ρ α (W p i)
  let z (p : Fin n → ℝ) := alphaStar abar (fun b X => (ρ b X : EReal)) α (W p)
  have ha' := EReal.coe_pos.mpr hα.1
  have form (p : Fin n → ℝ) : z p = min abar
      (⨅ c ∈ {c : ℝ | c ∈ IndexSet abar ∧ ρ c (S (W p)) ≤ T p}, (c : EReal)) := by
    let f : ℝ →+ EReal := ⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩
    have ht : (T p : EReal) = ∑ i, (ρ α (W p i) : EReal) := map_sum f _ _
    simp only [z, alphaStar, ← ht, EReal.coe_le_coe_iff]
  have wd := (EReal.div_le_iff_le_mul ha' (EReal.coe_ne_top _)).mp hwd
  have vd := (EReal.div_le_iff_le_mul ha' (EReal.coe_ne_top _)).mp hvd
  change z w ≤ ↑α * d at wd
  change z v ≤ ↑α * d at vd
  refine ⟨convex_stdSimplex ℝ _ hw hv ha hb hab, (EReal.div_le_iff_le_mul ha' (EReal.coe_ne_top _)).mpr ?_⟩
  change z (a • w + b • v) ≤ ↑α * d
  by_contra! bad
  obtain ⟨γ, hγ, hlt⟩ := EReal.exists_between_coe_real bad
  have hcap (p) : z p ≤ abar := by rw [form]; exact min_le_left _ _
  have hz : 0 ≤ z w := by
    rw [form]; exact le_min (ha'.trans hα.2).le (le_iInf₂ fun i hi => (EReal.coe_pos.mpr hi.1.1).le)
  have hγi : γ ∈ IndexSet abar := ⟨EReal.coe_pos.mp ((hz.trans wd).trans_lt hγ), hlt.trans_le (hcap _)⟩
  have feasible (p) (hp : z p < γ) : ρ γ (S (W p)) ≤ T p := by
    rw [form] at hp
    have hi := (min_lt_iff.mp hp).resolve_left hγi.2.not_gt
    obtain ⟨c, hc⟩ := iInf_lt_iff.mp hi
    obtain ⟨⟨hci, hcok⟩, hcg⟩ := iInf_lt_iff.mp hc
    exact (EReal.coe_le_coe_iff.mp (hdec c hci γ hγi (EReal.coe_lt_coe_iff.mp hcg).le _)).trans hcok
  have TL (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ _) : T p = ∑ i, p i * ρ α (X i) :=
    Finset.sum_congr rfl (fun i _ => sublin_smul (hρ _ hα) _ _ (hp.1 i))
  have hmix := convex_stdSimplex ℝ _ hw hv ha hb hab
  have tadd : T (a • w + b • v) = a*T w+b*T v := by
    rw [TL _ hmix, TL _ hw, TL _ hv]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.mul_sum, Finset.sum_add_distrib]
  have sadd : S (W (a • w + b • v)) = a • S (W w) + b • S (W v) := by
    simp [W, S, Finset.smul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, smul_smul, Finset.sum_add_distrib]
  apply hlt.not_ge
  rw [form]; apply (min_le_right _ _).trans; apply iInf₂_le γ
  refine ⟨hγi, ?_⟩
  rw [sadd, tadd]
  apply ((hρ _ hγi).1 _ _).trans
  rw [sublin_smul (hρ _ hγi) _ _ ha, sublin_smul (hρ _ hγi) _ _ hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (feasible w (wd.trans_lt hγ)) ha)
    (mul_le_mul_of_nonneg_left (feasible v (vd.trans_lt hγ)) hb)

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ) (hα : α ∈ IndexSet abar)
    (hρ : ∀ β ∈ IndexSet abar, IsSublinear (ρ β))
    (hdec : IsDecreasingClass abar (fun β X => (ρ β X : EReal))) :
    AxPC (DQ (n := n) abar (fun β X => (ρ β X : EReal)) α) ∧
      (3 ≤ n → ¬ IsLinear (ρ α) →
        (∃ X : Lp ℝ ⊤ P, StrictAntiOn (fun β => ρ β X) (IndexSet abar)) →
        Set.range (DQ (n := n) abar (fun β X => (ρ β X : EReal)) α) = Set.Icc (0 : EReal) 1) := by
  classical
  refine ⟨pc_sublinear _ _ _ hα hρ hdec, ?_⟩
  intro hn hnl ⟨X, hX⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hk
  subst n
  let V := Fin (k+3) → Lp ℝ ⊤ P
  let Q := DQ (n:=k+3) abar (fun b W => (ρ b W : EReal)) α
  let z (W : V) := alphaStar abar (fun b W => (ρ b W : EReal)) α W
  let T (W : V) := ∑ i, ρ α (W i)
  have form (W : V) : z W = min abar
      (⨅ b ∈ {b : ℝ | b ∈ IndexSet abar ∧ ρ b (S W) ≤ T W}, (b : EReal)) := by
    let f : ℝ →+ EReal := ⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩
    have ht : (T W : EReal) = ∑ i, (ρ α (W i) : EReal) := map_sum f _ _
    simp only [z, alphaStar, ← ht, EReal.coe_le_coe_iff]
  have up (W : V) (b) (hb : b ∈ IndexSet abar) (ho : ρ b (S W) ≤ T W) : z W ≤ (b : EReal) := by
    rw [form]; apply (min_le_right _ _).trans; apply iInf₂_le b; exact ⟨hb, ho⟩
  have lo (W : V) (r : EReal) (hr : r ≤ abar)
      (h : ∀ b ∈ IndexSet abar, ρ b (S W) ≤ T W → r ≤ (b : EReal)) : r ≤ z W := by
    rw [form]; exact le_min hr (le_iInf₂ fun b ⟨hb, ho⟩ => h b hb ho)
  have ha := EReal.coe_pos.mpr hα.1
  have nonneg (W : V) : 0 ≤ z W := lo W _ (ha.trans hα.2).le fun b hb _ => (EReal.coe_pos.mpr hb.1).le
  have hedge : ∃ Y, 0 < ρ α Y + ρ α (-Y) := by
    by_contra! h
    have odd (Y) : ρ α (-Y) = -ρ α Y := by
      have ht := (hρ _ hα).1 Y (-Y)
      rw [add_neg_cancel, sublin0 (hρ _ hα)] at ht
      linarith [h Y]
    have add (U V) : ρ α (U+V) = ρ α U + ρ α V := by
      apply le_antisymm ((hρ _ hα).1 _ _)
      have ht := (hρ _ hα).1 (U+V) (-V)
      rw [add_neg_cancel_right, odd] at ht; linarith
    have ph (s : ℝ) (U) : ρ α (s • U) = s * ρ α U := by
      by_cases hs : 0 ≤ s
      · exact sublin_smul (hρ _ hα) _ _ hs
      have ht := sublin_smul (hρ _ hα) (-s) U (by linarith)
      rw [neg_smul, odd] at ht; linarith
    exact hnl (fun U V a b => by rw [add, ph, ph])
  obtain ⟨Y, hY⟩ := hedge
  apply Set.Subset.antisymm
  · rintro _ ⟨W,rfl⟩
    refine ⟨EReal.div_nonneg (nonneg W) ha.le, (EReal.div_le_iff_le_mul ha (EReal.coe_ne_top _)).mpr ?_⟩
    rw [mul_one]
    apply up W α hα
    have bound (s : Finset (Fin (k+3))) : ρ α (∑ i ∈ s, W i) ≤ ∑ i ∈ s, ρ α (W i) := by
      induction s using Finset.induction_on with
      | empty => simp [sublin0 (hρ _ hα)]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact ((hρ _ hα).1 _ _).trans (add_le_add (le_refl _) ih)
    exact bound _
  · rintro v ⟨hv0, hv1⟩
    by_cases he : v = 0
    · subst v
      refine ⟨(0 : V), ?_⟩
      have hzero : z 0 = 0 := by
        apply le_antisymm _ (nonneg _)
        by_contra! bad
        obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real bad
        have cap : z 0 ≤ abar := by rw [form]; exact min_le_left _ _
        have hbi : b ∈ IndexSet abar := ⟨EReal.coe_pos.mp hb, hb'.trans_le cap⟩
        apply hb'.not_ge (up _ _ hbi ?_)
        have hs : S (0 : V) = 0 := by change (∑ _ : Fin (k+3), (0 : Lp ℝ ⊤ P)) = 0; simp
        rw [hs, sublin0 (hρ b hbi)]
        change 0 ≤ ∑ _ : Fin (k+3), ρ α 0
        simp [sublin0 (hρ _ hα)]
      change z 0 / (α : EReal) = 0
      rw [hzero, EReal.zero_div]
    · have hvreal := EReal.coe_toReal (ne_top_of_le_ne_top (by exact EReal.coe_ne_top 1) hv1)
          (ne_bot_of_le_ne_bot (by exact EReal.coe_ne_bot 0) hv0)
      have hvp : 0 < v.toReal := EReal.coe_pos.mp (hvreal.symm ▸ lt_of_le_of_ne hv0 (Ne.symm he))
      have hvle : v.toReal ≤ 1 := by exact_mod_cast (hvreal.symm ▸ hv1 : (v.toReal : EReal) ≤ 1)
      let γ := v.toReal * α
      have hγp : 0 < γ := mul_pos hvp hα.1
      have hγα : γ ≤ α := by dsimp [γ]; nlinarith [hα.1]
      have hγ : γ ∈ IndexSet abar := ⟨hγp, (EReal.coe_le_coe_iff.mpr hγα).trans_lt hα.2⟩
      let θ := (ρ γ X - ρ α X)/(ρ α Y + ρ α (-Y))
      have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (hdec _ hγ _ hα hγα _))) hY.le
      let W : V := Fin.cons X (Fin.cons (θ • Y) (Fin.cons (θ • (-Y)) 0))
      have hs : S W = X := by simp [S, W, Fin.sum_univ_succ]
      have ht : T W = ρ γ X := by
        have hmul : θ * (ρ α Y + ρ α (-Y)) = ρ γ X - ρ α X := by dsimp [θ]; field_simp
        simp [T, W, Fin.sum_univ_succ, sublin0 (hρ _ hα), sublin_smul (hρ _ hα) _ _ hθ,
          -smul_neg]
        change ρ α X + (θ * ρ α Y + ρ α (θ • (-Y))) = ρ γ X
        rw [sublin_smul (hρ _ hα) _ _ hθ, ← mul_add, hmul]
        ring
      have heq : z W = (γ : EReal) := by
        apply le_antisymm (up _ _ hγ (by rw [hs, ht]))
        apply lo _ _ hγ.2.le
        intro b hb hf
        rw [hs, ht] at hf
        exact EReal.coe_le_coe_iff.mpr (le_of_not_gt (fun h => (hX hb hγ h).not_ge hf))
      refine ⟨W, ?_⟩
      change z W / (α : EReal) = v
      rw [heq, ← EReal.coe_div, show γ / α = v.toReal by dsimp [γ]; field_simp [hα.1.ne'], hvreal]
