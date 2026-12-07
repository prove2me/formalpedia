-- Prove2me | solution 1 for DarkKnights.eq_15
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:33:26.507197+00:00
-- url     : https://prove2.me/submissions/9d8a94fd-8097-452c-98ce-8c58440325ed

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_1c.hex_9a.Def_DarkKnights_ActiveSellerModel

open MeasureTheory DarkKnights

lemma eq15_act_rep {a d r : ℝ} (hd : d ≤ a) (h : r ≤ a → d ≤ r) :
    defaultAction a d r = Action.repay := by
  unfold defaultAction
  rw [if_pos]
  exact ⟨by linarith, fun hr => by linarith [h hr]⟩

lemma eq15_act_liq {a d r : ℝ} (har : a < r) (had : a < d) :
    defaultAction a d r = Action.liquidate := by
  unfold defaultAction
  rw [if_neg, if_neg]
  · rintro ⟨h1, -⟩; linarith
  · rintro ⟨h1, -⟩; linarith

lemma eq15_point (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (o : ℝ × ℝ) (ho : o ∈ offerSet b)
    (hopt : ∀ o' ∈ offerSet b, dealerPayoff a b 1 o' ≤ dealerPayoff a b 1 o) :
    dealerPayoff a b 1 o = (a - b) - (if b ≤ a then a - b else 0) ∧
      lenderPayoff a b 1 o = b ∧ ownerPayoff a b 1 o = (if b ≤ a then a - b else 0) := by
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  unfold dealerPayoff at hopt
  unfold dealerPayoff lenderPayoff ownerPayoff
  unfold faceValue stake injection at *
  by_cases hba : b ≤ a
  · simp only [if_pos hba]
    have hactb : defaultAction a b b = Action.repay := eq15_act_rep hba (fun _ => le_refl b)
    have hb0 : ((b, 0) : ℝ × ℝ) ∈ offerSet b :=
      ⟨⟨hb, le_refl b⟩, ⟨le_refl (0 : ℝ), zero_le_one⟩⟩
    have hopt0 := hopt _ hb0
    have hacc0 : accepts a b 1 (b, 0) := by unfold accepts; simp
    have hact : defaultAction a bn b = Action.repay :=
      eq15_act_rep (hbnb.trans hba) (fun _ => hbnb)
    by_cases hacc : accepts a b 1 (bn, θ)
    · have hacc' := hacc
      unfold accepts at hacc'
      simp only [one_mul, equityPayoff, hact, hactb] at hacc'
      simp only [if_pos hacc0, if_pos hacc, one_mul, equityPayoff, liqInd, debtPayoff, hact,
        hactb, reduceCtorEq, ↓reduceIte] at hopt0 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · simp only [if_pos hacc0, if_neg hacc, one_mul, equityPayoff, liqInd, debtPayoff, hactb,
        reduceCtorEq, ↓reduceIte] at hopt0 ⊢
      norm_num
  · push Not at hba
    simp only [if_neg (not_le.2 hba)]
    have hactb : defaultAction a b b = Action.liquidate := eq15_act_liq hba hba
    have hstat : equityPayoff a b b = 0 := by simp [equityPayoff, hactb]
    have haa : ((a, 1) : ℝ × ℝ) ∈ offerSet b :=
      ⟨⟨ha, hba.le⟩, ⟨zero_le_one, le_refl (1 : ℝ)⟩⟩
    have hopt0 := hopt _ haa
    have hacta : defaultAction a a b = Action.repay :=
      eq15_act_rep (le_refl a) (fun h' => absurd h' (not_le.2 hba))
    have hacc0 : accepts a b 1 (a, 1) := by
      unfold accepts; simp only [one_mul, hstat]; simp
    by_cases hbna : bn ≤ a
    · have hact : defaultAction a bn b = Action.repay :=
        eq15_act_rep hbna (fun h' => absurd h' (not_le.2 hba))
      have hacc : accepts a b 1 (bn, θ) := by
        unfold accepts; dsimp only; simp only [one_mul, hactb, equityPayoff, hact]
        exact mul_nonneg (by linarith) (by linarith)
      simp only [if_pos hacc0, if_pos hacc, one_mul, equityPayoff, liqInd, debtPayoff, hact,
        hacta, reduceCtorEq, ↓reduceIte] at hopt0 ⊢
      have : θ * (a - bn) ≤ a - bn := by nlinarith
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · push Not at hbna
      have hact : defaultAction a bn b = Action.liquidate := eq15_act_liq hba hbna
      have hacc : accepts a b 1 (bn, θ) := by
        unfold accepts; dsimp only; simp only [one_mul, hactb, equityPayoff, hact]; simp
      simp only [if_pos hacc0, if_pos hacc, one_mul, equityPayoff, liqInd, debtPayoff, hact,
        hacta, reduceCtorEq, ↓reduceIte] at hopt0 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem solution (α Z τ k b : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (hk : 0 < k) (hb : 0 ≤ b) (σ : ℝ → ℝ × ℝ)
    (hσ : IsDealerOptimal α Z k b 1 σ) :
    firmValue2 α Z τ k b 1 σ =
      -k + (1 / Z) * (∫ z in Set.Icc (0 : ℝ) Z, z * k ^ α)
        - τ * ((1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | b / k ^ α ≤ z}, (z * k ^ α - b)) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set S : Set ℝ := {z | b / k ^ α ≤ z} with hS
  have hSm : MeasurableSet S := measurableSet_Ici
  set g : ℝ → ℝ := fun z => z * k ^ α - b with hg
  have hiff : ∀ z : ℝ, b ≤ assetValue α z k ↔ z ∈ S := fun z => (div_le_iff₀ hkα).symm
  have hcase : ∀ z : ℝ, (if b ≤ assetValue α z k then assetValue α z k - b else 0)
      = S.indicator g z := by
    intro z
    by_cases hz : z ∈ S
    · rw [if_pos ((hiff z).2 hz), Set.indicator_of_mem hz]; rfl
    · rw [if_neg (fun h' => hz ((hiff z).1 h')), Set.indicator_of_notMem hz]
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) Z,
      dealerPayoff (assetValue α z k) b 1 (σ z) = g z - S.indicator g z ∧
      lenderPayoff (assetValue α z k) b 1 (σ z) = b ∧
      ownerPayoff (assetValue α z k) b 1 (σ z) = S.indicator g z := by
    intro z hz
    have ha : 0 ≤ assetValue α z k := mul_nonneg hz.1 hkα.le
    obtain ⟨h1, h2, h3⟩ := eq15_point _ b ha hb (σ z) (hσ z hz).1 (hσ z hz).2
    rw [hcase] at h1 h3
    exact ⟨h1, h2, h3⟩
  have hIg : IntegrableOn g (Set.Icc 0 Z) := by
    apply Continuous.integrableOn_Icc; fun_prop
  have hIb : IntegrableOn (fun _ : ℝ => b) (Set.Icc 0 Z) := continuous_const.integrableOn_Icc
  have hIa : IntegrableOn (fun z : ℝ => z * k ^ α) (Set.Icc 0 Z) := by
    apply Continuous.integrableOn_Icc; fun_prop
  have hIS : IntegrableOn (S.indicator g) (Set.Icc 0 Z) := hIg.indicator hSm
  have hD : ∫ z in Set.Icc (0 : ℝ) Z, dealerPayoff (assetValue α z k) b 1 (σ z)
      = (∫ z in Set.Icc (0 : ℝ) Z, z * k ^ α) - (∫ z in Set.Icc (0 : ℝ) Z, b)
        - ∫ z in Set.Icc (0 : ℝ) Z, S.indicator g z := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).1),
      integral_sub hIg hIS, ← integral_sub hIa hIb]
  have hL : ∫ z in Set.Icc (0 : ℝ) Z, lenderPayoff (assetValue α z k) b 1 (σ z)
      = ∫ z in Set.Icc (0 : ℝ) Z, b :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).2.1)
  have hO : ∫ z in Set.Icc (0 : ℝ) Z, ownerPayoff (assetValue α z k) b 1 (σ z)
      = ∫ z in Set.Icc (0 : ℝ) Z, S.indicator g z :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).2.2)
  unfold firmValue2 debtValue2 premium2 expect
  rw [hD, hL, hO, setIntegral_indicator hSm]
  ring
