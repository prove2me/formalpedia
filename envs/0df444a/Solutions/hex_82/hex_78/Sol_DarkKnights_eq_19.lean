-- Prove2me | solution 1 for DarkKnights.eq_19
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:50:40.875275+00:00
-- url     : https://prove2.me/submissions/24035aa5-9d3a-4098-ab98-b72dc3865df8

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_1c.hex_9a.Def_DarkKnights_ActiveSellerModel

open MeasureTheory DarkKnights

lemma eq19_act_rep {a d r : ℝ} (hd : d ≤ a) (h : r ≤ a → d ≤ r) :
    defaultAction a d r = Action.repay := by
  unfold defaultAction
  rw [if_pos]
  exact ⟨by linarith, fun hr => by linarith [h hr]⟩

lemma eq19_act_liq {a d r : ℝ} (har : a < r) (had : a < d) :
    defaultAction a d r = Action.liquidate := by
  unfold defaultAction
  rw [if_neg, if_neg]
  · rintro ⟨h1, -⟩; linarith
  · rintro ⟨h1, -⟩; linarith

lemma eq19_act_reneg {a d r : ℝ} (hra : r ≤ a) (hrd : r < d) :
    defaultAction a d r = Action.renegotiate := by
  unfold defaultAction
  rw [if_neg, if_pos]
  · exact ⟨hra, by linarith⟩
  · rintro ⟨-, h2⟩; linarith [h2 hra]

lemma eq19_point (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    (o : ℝ × ℝ) (ho : o ∈ offerSet b)
    (hopt : ∀ o' ∈ offerSet b, dealerPayoff a b h o' ≤ dealerPayoff a b h o) :
    dealerPayoff a b h o = (if a < h * b then -(h * b) else 0) ∧
      lenderPayoff a b h o + dealerPayoff a b h o = (if a < h * b then 0 else h * b) := by
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  unfold dealerPayoff lenderPayoff at *
  unfold faceValue stake injection at *
  set r := h * b with hr
  have hr0 : 0 ≤ r := mul_nonneg hh hb
  have hr2 : 2 * r ≤ b := by nlinarith
  have hb0 : ((b, 0) : ℝ × ℝ) ∈ offerSet b :=
    ⟨⟨hb, le_refl b⟩, ⟨le_refl (0 : ℝ), zero_le_one⟩⟩
  have hopt0 := hopt _ hb0
  by_cases har : a < r
  · rw [if_pos har, if_pos har]
    have hab : a < b := by linarith
    have hstat : equityPayoff a b r = 0 := by
      simp [equityPayoff, eq19_act_liq har hab]
    have hacc0 : accepts a b h (b, 0) := by
      unfold accepts; rw [← hr, hstat]; simp [hstat]
    rw [if_pos hacc0, if_pos hacc0, if_pos hacc0] at hopt0
    simp only at hopt0
    simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, eq19_act_liq har hab] at hopt0
    by_cases hbna : bn ≤ a
    · have hact := eq19_act_rep (r := r) hbna (fun h' => absurd h' (not_le.2 har))
      have hacc : accepts a b h (bn, θ) := by
        unfold accepts; rw [← hr, hstat]; simp only [equityPayoff, hact]
        exact mul_nonneg (by linarith) (by linarith)
      rw [if_pos hacc, if_pos hacc, if_pos hacc] at hopt0
      simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, hact] at hopt0
      exfalso
      have : θ * (a - bn) ≤ a - bn := by nlinarith
      norm_num at hopt0
      linarith
    · push Not at hbna
      have hact := eq19_act_liq har hbna
      have hacc : accepts a b h (bn, θ) := by
        unfold accepts; rw [← hr, hstat]; simp [equityPayoff, hact]
      rw [if_pos hacc, if_pos hacc, if_pos hacc] at hopt0
      simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, hact] at hopt0
      simp only [if_pos hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff, hact]
      norm_num at hopt0 ⊢
      linarith
  · push Not at har
    rw [if_neg (not_lt.2 har), if_neg (not_lt.2 har)]
    by_cases hbr : b ≤ r
    · have hb' : b = 0 := by linarith
      have hbn' : bn = 0 := by linarith
      subst hbn'
      have hr' : r = 0 := by rw [hr, hb', mul_zero]
      have hact : defaultAction a 0 r = Action.repay := eq19_act_rep ha (fun _ => by linarith)
      have hactb : defaultAction a b r = Action.repay :=
        eq19_act_rep (by linarith) (fun _ => by linarith)
      by_cases hacc : accepts a b h (0, θ)
      · have hacc' := hacc
        unfold accepts at hacc'
        rw [← hr] at hacc'
        simp only [equityPayoff, hact, hactb] at hacc'
        simp only [if_pos hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff, hact]
        rw [hb'] at hacc' ⊢
        have : θ * a = 0 := by nlinarith
        simp only [sub_zero] at this ⊢
        rw [hr']; norm_num; exact mul_eq_zero.1 this
      · simp only [if_neg hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff, hactb]
        rw [hr']; norm_num; exact hb'
    · push Not at hbr
      have hactb := eq19_act_reneg har hbr
      have hacc0 : accepts a b h (b, 0) := by unfold accepts; simp
      rw [if_pos hacc0, if_pos hacc0, if_pos hacc0] at hopt0
      simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, hactb] at hopt0
      by_cases hacc : accepts a b h (bn, θ)
      · have hacc' := hacc
        unfold accepts at hacc'
        rw [← hr] at hacc'
        simp only [equityPayoff, hactb] at hacc'
        rw [if_pos hacc, if_pos hacc, if_pos hacc] at hopt0
        simp only [if_pos hacc]
        by_cases hbnr : bn ≤ r
        · exfalso
          have hact := eq19_act_rep (hbnr.trans har) (fun _ => hbnr)
          simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, hact] at hopt0 hacc'
          have : (1 - θ) * (a - bn) = (a - bn) - θ * (a - bn) := by ring
          norm_num at hopt0
          linarith
        · push Not at hbnr
          have hact := eq19_act_reneg har hbnr
          simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff, hact] at hopt0 hacc' ⊢
          have : (1 - θ) * (a - r) = (a - r) - θ * (a - r) := by ring
          norm_num at hopt0 ⊢
          constructor <;> linarith
      · simp only [if_neg hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff, hactb]
        norm_num

theorem solution (α Z k b h : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hk : 0 < k)
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (σ : ℝ → ℝ × ℝ)
    (hσ : IsDealerOptimal α Z k b h σ) :
    let zR : ℝ := h * b / k ^ α
    premium2 α Z k b h σ = (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z ∩ {z | z < zR}, h * b) ∧
      debtValue2 α Z k b h σ = (1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | zR ≤ z}, h * b := by
  intro zR
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set T : Set ℝ := {z | z < zR} with hT
  set S : Set ℝ := {z | zR ≤ z} with hS
  have hTm : MeasurableSet T := measurableSet_Iio
  have hSm : MeasurableSet S := measurableSet_Ici
  have hiff : ∀ z : ℝ, assetValue α z k < h * b ↔ z < zR := fun z => (lt_div_iff₀ hkα).symm
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) Z,
      dealerPayoff (assetValue α z k) b h (σ z) = -(T.indicator (fun _ => h * b) z) ∧
      lenderPayoff (assetValue α z k) b h (σ z)
        = S.indicator (fun _ => h * b) z + T.indicator (fun _ => h * b) z := by
    intro z hz
    have ha : 0 ≤ assetValue α z k := mul_nonneg hz.1 hkα.le
    obtain ⟨h1, h2⟩ := eq19_point _ b h ha hb hh hh1 (σ z) (hσ z hz).1 (hσ z hz).2
    by_cases hzt : z < zR
    · have hn : ¬ zR ≤ z := not_le.2 hzt
      rw [if_pos ((hiff z).2 hzt)] at h1 h2
      have hzT : z ∈ T := hzt
      have hzS : z ∉ S := hn
      rw [Set.indicator_of_mem hzT, Set.indicator_of_notMem hzS]
      exact ⟨h1, by linarith⟩
    · have hn : ¬ assetValue α z k < h * b := fun h' => hzt ((hiff z).1 h')
      rw [if_neg hn] at h1 h2
      have hzT : z ∉ T := hzt
      have hzS : z ∈ S := not_lt.1 hzt
      rw [Set.indicator_of_notMem hzT, Set.indicator_of_mem hzS]
      exact ⟨by linarith, by linarith⟩
  have hD : ∫ z in Set.Icc (0 : ℝ) Z, dealerPayoff (assetValue α z k) b h (σ z)
      = -∫ z in Set.Icc (0 : ℝ) Z, T.indicator (fun _ => h * b) z := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).1)
  have hIS : IntegrableOn (S.indicator (fun _ : ℝ => h * b)) (Set.Icc 0 Z) :=
    (continuous_const.integrableOn_Icc).indicator hSm
  have hIT : IntegrableOn (T.indicator (fun _ : ℝ => h * b)) (Set.Icc 0 Z) :=
    (continuous_const.integrableOn_Icc).indicator hTm
  have hL : ∫ z in Set.Icc (0 : ℝ) Z, lenderPayoff (assetValue α z k) b h (σ z)
      = (∫ z in Set.Icc (0 : ℝ) Z, S.indicator (fun _ => h * b) z)
        + ∫ z in Set.Icc (0 : ℝ) Z, T.indicator (fun _ => h * b) z := by
    rw [← integral_add hIS hIT]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).2)
  have hP : premium2 α Z k b h σ = (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z ∩ T, h * b) := by
    unfold premium2 expect
    rw [hD, ← setIntegral_indicator hTm]
    ring
  refine ⟨hP, ?_⟩
  unfold debtValue2
  rw [hP]
  unfold expect
  rw [hL, setIntegral_indicator hSm, setIntegral_indicator hTm]
  ring
