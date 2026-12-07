-- Prove2me | solution 1 for DarkKnights.comparison_7_15
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:41:20.272438+00:00
-- url     : https://prove2.me/submissions/e5fef005-0035-4c66-a45e-bd66781d89ac

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_bb.hex_73.Def_DarkKnights_ActiveBuyerModel
import Definitions.hex_1c.hex_9a.Def_DarkKnights_ActiveSellerModel

open MeasureTheory DarkKnights

lemma cmp715_act_rep {a d r : ℝ} (hd : d ≤ a) (h : r ≤ a → d ≤ r) :
    defaultAction a d r = Action.repay := by
  unfold defaultAction
  rw [if_pos]
  exact ⟨by linarith, fun hr => by linarith [h hr]⟩

lemma cmp715_act_liq {a d r : ℝ} (har : a < r) (had : a < d) :
    defaultAction a d r = Action.liquidate := by
  unfold defaultAction
  rw [if_neg, if_neg]
  · rintro ⟨h1, -⟩; linarith
  · rintro ⟨h1, -⟩; linarith

lemma cmp715_point (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (o : ℝ × ℝ) (ho : o ∈ offerSet b)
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
    have hactb : defaultAction a b b = Action.repay := cmp715_act_rep hba (fun _ => le_refl b)
    have hb0 : ((b, 0) : ℝ × ℝ) ∈ offerSet b :=
      ⟨⟨hb, le_refl b⟩, ⟨le_refl (0 : ℝ), zero_le_one⟩⟩
    have hopt0 := hopt _ hb0
    have hacc0 : accepts a b 1 (b, 0) := by unfold accepts; simp
    have hact : defaultAction a bn b = Action.repay :=
      cmp715_act_rep (hbnb.trans hba) (fun _ => hbnb)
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
    have hactb : defaultAction a b b = Action.liquidate := cmp715_act_liq hba hba
    have hstat : equityPayoff a b b = 0 := by simp [equityPayoff, hactb]
    have haa : ((a, 1) : ℝ × ℝ) ∈ offerSet b :=
      ⟨⟨ha, hba.le⟩, ⟨zero_le_one, le_refl (1 : ℝ)⟩⟩
    have hopt0 := hopt _ haa
    have hacta : defaultAction a a b = Action.repay :=
      cmp715_act_rep (le_refl a) (fun h' => absurd h' (not_le.2 hba))
    have hacc0 : accepts a b 1 (a, 1) := by
      unfold accepts; simp only [one_mul, hstat]; simp
    by_cases hbna : bn ≤ a
    · have hact : defaultAction a bn b = Action.repay :=
        cmp715_act_rep hbna (fun h' => absurd h' (not_le.2 hba))
      have hacc : accepts a b 1 (bn, θ) := by
        unfold accepts; dsimp only; simp only [one_mul, hactb, equityPayoff, hact]
        exact mul_nonneg (by linarith) (by linarith)
      simp only [if_pos hacc0, if_pos hacc, one_mul, equityPayoff, liqInd, debtPayoff, hact,
        hacta, reduceCtorEq, ↓reduceIte] at hopt0 ⊢
      have : θ * (a - bn) ≤ a - bn := by nlinarith
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · push Not at hbna
      have hact : defaultAction a bn b = Action.liquidate := cmp715_act_liq hba hbna
      have hacc : accepts a b 1 (bn, θ) := by
        unfold accepts; dsimp only; simp only [one_mul, hactb, equityPayoff, hact]; simp
      simp only [if_pos hacc0, if_pos hacc, one_mul, equityPayoff, liqInd, debtPayoff, hact,
        hacta, reduceCtorEq, ↓reduceIte] at hopt0 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- `firmValue2 − firmValue1 = E[a · 1{a < b}]` at `h = 1`, for `k, b ≥ 0`. -/
lemma cmp715_diff (α Z τ k b : ℝ) (hk : 0 ≤ k) (hb : 0 ≤ b) (σ : ℝ → ℝ × ℝ)
    (hσ : IsDealerOptimal α Z k b 1 σ) :
    firmValue2 α Z τ k b 1 σ - firmValue1 α Z τ k b 1 =
      (1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z,
        (z * k ^ α - {z : ℝ | b ≤ z * k ^ α}.indicator (fun z => z * k ^ α) z) := by
  have hc : 0 ≤ k ^ α := Real.rpow_nonneg hk α
  set c := k ^ α with hcdef
  set S : Set ℝ := {z | b ≤ z * c} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  set g : ℝ → ℝ := fun z => z * c - b with hg
  have hcase : ∀ z : ℝ, (if b ≤ assetValue α z k then assetValue α z k - b else 0)
      = S.indicator g z := by
    intro z
    change (if b ≤ z * c then z * c - b else 0) = _
    by_cases hz : z ∈ S
    · rw [if_pos (show b ≤ z * c from hz), Set.indicator_of_mem hz]
    · rw [if_neg (show ¬ b ≤ z * c from hz), Set.indicator_of_notMem hz]
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) Z,
      dealerPayoff (assetValue α z k) b 1 (σ z) = g z - S.indicator g z ∧
      lenderPayoff (assetValue α z k) b 1 (σ z) = b ∧
      ownerPayoff (assetValue α z k) b 1 (σ z) = S.indicator g z := by
    intro z hz
    have ha : 0 ≤ assetValue α z k := mul_nonneg hz.1 hc
    obtain ⟨h1, h2, h3⟩ := cmp715_point _ b ha hb (σ z) (hσ z hz).1 (hσ z hz).2
    rw [hcase] at h1 h3
    exact ⟨h1, h2, h3⟩
  have hact : ∀ z : ℝ, defaultAction (assetValue α z k) b (1 * b) =
      if z ∈ S then Action.repay else Action.liquidate := by
    intro z
    unfold assetValue
    rw [one_mul]
    by_cases h : z ∈ S
    · rw [if_pos h]; exact cmp715_act_rep h (fun _ => le_refl b)
    · rw [if_neg h]
      have h' : z * c < b := not_le.1 h
      exact cmp715_act_liq h' h'
  have e1 : (fun z => debtPayoff (assetValue α z k) b (1 * b)
      + 1 * b * liqInd (assetValue α z k) b (1 * b)) = fun _ => b := by
    funext z; unfold debtPayoff liqInd; rw [hact z]
    by_cases h : z ∈ S <;> simp [h]
  have e2 : (fun z => 1 * b * liqInd (assetValue α z k) b (1 * b))
      = fun z => b - S.indicator (fun _ => b) z := by
    funext z; unfold liqInd; rw [hact z]
    by_cases h : z ∈ S
    · simp [h, Set.indicator_of_mem]
    · simp [h]
  have e3 : (fun z => equityPayoff (assetValue α z k) b (1 * b)) = fun z => S.indicator g z := by
    funext z; unfold equityPayoff; rw [hact z]
    by_cases h : z ∈ S
    · simp [h, g, assetValue, ← hcdef]
    · simp [h]
  have hIg : IntegrableOn g (Set.Icc 0 Z) := by
    apply Continuous.integrableOn_Icc; fun_prop
  have hIb : IntegrableOn (fun _ : ℝ => b) (Set.Icc 0 Z) := continuous_const.integrableOn_Icc
  have hIa : IntegrableOn (fun z : ℝ => z * c) (Set.Icc 0 Z) := by
    apply Continuous.integrableOn_Icc; fun_prop
  have hIS : IntegrableOn (S.indicator g) (Set.Icc 0 Z) := hIg.indicator hSm
  have hISb : IntegrableOn (S.indicator (fun _ : ℝ => b)) (Set.Icc 0 Z) := hIb.indicator hSm
  have hISa : IntegrableOn (S.indicator (fun z : ℝ => z * c)) (Set.Icc 0 Z) := hIa.indicator hSm
  have hD : ∫ z in Set.Icc (0 : ℝ) Z, dealerPayoff (assetValue α z k) b 1 (σ z)
      = ∫ z in Set.Icc (0 : ℝ) Z, (g z - S.indicator g z) :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).1)
  have hL : ∫ z in Set.Icc (0 : ℝ) Z, lenderPayoff (assetValue α z k) b 1 (σ z)
      = ∫ z in Set.Icc (0 : ℝ) Z, b :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).2.1)
  have hO : ∫ z in Set.Icc (0 : ℝ) Z, ownerPayoff (assetValue α z k) b 1 (σ z)
      = ∫ z in Set.Icc (0 : ℝ) Z, S.indicator g z :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).2.2)
  have hT : (fun z => z * c - S.indicator (fun z => z * c) z)
      = fun z => (g z - S.indicator g z) + (b - S.indicator (fun _ => b) z) := by
    funext z
    by_cases h : z ∈ S
    · simp [h, g]
    · simp [h, g]
  unfold firmValue2 debtValue2 premium2 firmValue1 debtValue1 lenderGross1 cdsPrice1 expect
  have hsplit : ∫ z in Set.Icc (0 : ℝ) Z,
      (g z - S.indicator g z + (b - S.indicator (fun _ => b) z))
      = (∫ z in Set.Icc (0 : ℝ) Z, (g z - S.indicator g z))
        + ∫ z in Set.Icc (0 : ℝ) Z, (b - S.indicator (fun _ => b) z) :=
    integral_add (hIg.sub hIS) (hIb.sub hISb)
  rw [hD, hL, hO, e1, e2, e3, hT, hsplit]
  ring

theorem solution (α Z τ k b : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (hk : 0 ≤ k) (hb : 0 ≤ b) (σ : ℝ → ℝ × ℝ)
    (hσ : DarkKnights.IsDealerOptimal α Z k b 1 σ) :
    DarkKnights.firmValue1 α Z τ k b 1 ≤ DarkKnights.firmValue2 α Z τ k b 1 σ ∧
      (DarkKnights.firmValue1 α Z τ k b 1 < DarkKnights.firmValue2 α Z τ k b 1 σ ↔
        0 < k ∧ 0 < b) := by
  have hdiff := cmp715_diff α Z τ k b hk hb σ hσ
  have hc : 0 ≤ k ^ α := Real.rpow_nonneg hk α
  set c := k ^ α with hcdef
  set S : Set ℝ := {z | b ≤ z * c} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  set T : ℝ → ℝ := fun z => z * c - S.indicator (fun z => z * c) z with hTdef
  have hTint : IntegrableOn T (Set.Icc 0 Z) := by
    have hIa : IntegrableOn (fun z : ℝ => z * c) (Set.Icc 0 Z) := by
      apply Continuous.integrableOn_Icc; fun_prop
    exact hIa.sub (hIa.indicator hSm)
  have hTnn : ∀ z ∈ Set.Icc (0 : ℝ) Z, 0 ≤ T z := by
    intro z hz
    by_cases h : z ∈ S
    · simp [T, h]
    · simp only [T, Set.indicator_of_notMem h, sub_zero]; exact mul_nonneg hz.1 hc
  have hInn : 0 ≤ ∫ z in Set.Icc (0 : ℝ) Z, T z := setIntegral_nonneg measurableSet_Icc hTnn
  have hZinv : 0 < 1 / Z := one_div_pos.2 hZ
  refine ⟨?_, ?_⟩
  · have := mul_nonneg hZinv.le hInn
    linarith
  constructor
  · intro hlt
    by_contra hne
    have h0 : ∀ z ∈ Set.Icc (0 : ℝ) Z, T z = 0 := by
      intro z hz
      rcases not_and_or.1 hne with hk0 | hb0
      · have hk0 : k = 0 := le_antisymm (not_lt.1 hk0) hk
        have : c = 0 := by rw [hcdef, hk0, Real.zero_rpow hα.ne']
        simp [T, this]
      · have hb0 : b = 0 := le_antisymm (not_lt.1 hb0) hb
        have h : z ∈ S := by
          show b ≤ z * c
          rw [hb0]; exact mul_nonneg hz.1 hc
        simp [T, h]
    have : ∫ z in Set.Icc (0 : ℝ) Z, T z = 0 := by
      rw [setIntegral_congr_fun measurableSet_Icc h0]; simp
    rw [this, mul_zero] at hdiff
    linarith
  · rintro ⟨hk0, hb0⟩
    have hcpos : 0 < c := Real.rpow_pos_of_pos hk0 α
    set m := min Z (b / (2 * c)) with hm
    have hmpos : 0 < m := lt_min hZ (div_pos hb0 (by linarith))
    have hsub : Set.Icc (0 : ℝ) m ⊆ Set.Icc 0 Z :=
      Set.Icc_subset_Icc le_rfl (min_le_left _ _)
    have hmono : ∫ z in Set.Icc (0 : ℝ) m, T z ≤ ∫ z in Set.Icc (0 : ℝ) Z, T z :=
      setIntegral_mono_set hTint
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hTnn))
        (Filter.Eventually.of_forall hsub)
    have hon : ∀ z ∈ Set.Icc (0 : ℝ) m, T z = z * c := by
      intro z hz
      have hzm : z * c ≤ b / 2 := by
        have h1 : z ≤ b / (2 * c) := hz.2.trans (min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_right h1 hcpos.le
        rw [div_mul_eq_mul_div, mul_comm 2 c, ← div_div, mul_div_assoc, div_self hcpos.ne',
          mul_one] at h2
        exact h2
      have h : z ∉ S := by
        show ¬ b ≤ z * c
        linarith
      simp [T, Set.indicator_of_notMem h]
    have hval : ∫ z in Set.Icc (0 : ℝ) m, T z = m ^ 2 / 2 * c := by
      rw [setIntegral_congr_fun measurableSet_Icc hon, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hmpos.le, intervalIntegral.integral_mul_const,
        integral_id]
      ring
    have hpos : 0 < ∫ z in Set.Icc (0 : ℝ) Z, T z := by
      have : 0 < m ^ 2 / 2 * c := by positivity
      linarith
    have := mul_pos hZinv hpos
    linarith
