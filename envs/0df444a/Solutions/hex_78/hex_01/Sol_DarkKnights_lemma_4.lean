-- Prove2me | solution 1 for DarkKnights.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:39:25.79375+00:00
-- url     : https://prove2.me/submissions/8e526c78-c96d-40bf-9434-65f9b4cfa45b

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_1c.hex_9a.Def_DarkKnights_ActiveSellerModel

open MeasureTheory DarkKnights

lemma dkl4_act_rep {a d r : ℝ} (hd : d ≤ a) (h : r ≤ a → d ≤ r) :
    defaultAction a d r = Action.repay := by
  unfold defaultAction
  rw [if_pos]
  exact ⟨by linarith, fun hr => by linarith [h hr]⟩

lemma dkl4_act_liq {a d r : ℝ} (har : a < r) (had : a < d) :
    defaultAction a d r = Action.liquidate := by
  unfold defaultAction
  rw [if_neg, if_neg]
  · rintro ⟨h1, -⟩; linarith
  · rintro ⟨h1, -⟩; linarith

lemma dkl4_act_reneg {a d r : ℝ} (hra : r ≤ a) (hrd : r < d) :
    defaultAction a d r = Action.renegotiate := by
  unfold defaultAction
  rw [if_neg, if_pos]
  · exact ⟨hra, by linarith⟩
  · rintro ⟨-, h2⟩; linarith [h2 hra]

lemma dkl4_not_liq {a d r : ℝ} (hra : r ≤ a) : defaultAction a d r ≠ Action.liquidate := by
  unfold defaultAction
  split_ifs with h1 h2
  · nofun
  · nofun
  · exact absurd ⟨hra, by linarith⟩ h2

lemma dkl4_eq_ra {a d r : ℝ} (hra : r ≤ a) (hrd : r ≤ d) : equityPayoff a d r = a - r := by
  rcases eq_or_lt_of_le hrd with h | h
  · subst h
    simp [equityPayoff, dkl4_act_rep hra (fun _ => le_refl r)]
  · simp [equityPayoff, dkl4_act_reneg hra h]

/-- What each action says about `a`, `d`, `r`. -/
lemma dkl4_act_facts (a d r : ℝ) :
    (defaultAction a d r = Action.repay → d ≤ a ∧ (r ≤ a → d ≤ r)) ∧
    (defaultAction a d r = Action.renegotiate → r ≤ a ∧ r < d) ∧
    (defaultAction a d r = Action.liquidate → a < r ∧ a < d) := by
  unfold defaultAction
  split_ifs with h1 h2
  · refine ⟨fun _ => ⟨by linarith [h1.1], fun hr => by linarith [h1.2 hr]⟩, nofun, nofun⟩
  · refine ⟨nofun, fun _ => ⟨h2.1, ?_⟩, nofun⟩
    by_contra hc; push Not at hc
    exact h1 ⟨by linarith [h2.1], fun _ => by linarith⟩
  · refine ⟨nofun, nofun, fun _ => ⟨?_, ?_⟩⟩
    · by_contra hc; push Not at hc; exact h2 ⟨hc, by linarith⟩
    · by_contra hc; push Not at hc
      by_cases hra : r ≤ a
      · exact h2 ⟨hra, by linarith⟩
      · exact h1 ⟨by linarith, fun h' => absurd h' hra⟩

/-- The dealer's payoff from any feasible offer is at most `U`. -/
lemma dkl4_upper (a b h : ℝ) (hb : 0 ≤ b) (hh : 1 / 2 < h) (hh1 : h ≤ 1)
    (o : ℝ × ℝ) (ho : o ∈ offerSet b) :
    dealerPayoff a b h o ≤
      (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) := by
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  have hrb : h * b ≤ b := by nlinarith
  have hbr : b - h * b ≤ h * b := by nlinarith
  have hr0 : 0 ≤ h * b := by nlinarith
  have hU : -(h * b) ≤ (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) := by
    split_ifs <;> linarith
  unfold dealerPayoff faceValue stake injection
  by_cases hacc : accepts a b h (bn, θ)
  · have hacc' := hacc
    unfold accepts at hacc'
    have hE0 : equityPayoff a b (h * b) = if a < h * b then 0 else a - h * b := by
      split_ifs with har
      · simp [equityPayoff, dkl4_act_liq har (lt_of_lt_of_le har hrb)]
      · exact dkl4_eq_ra (not_lt.1 har) hrb
    rw [hE0] at hacc'
    simp only [if_pos hacc]
    simp only at hacc'
    by_cases hbnr : bn ≤ h * b
    · by_cases hbna : bn ≤ a
      · have hact := dkl4_act_rep (r := h * b) hbna (fun _ => hbnr)
        simp only [equityPayoff, liqInd, hact, reduceCtorEq, ↓reduceIte] at hacc' ⊢
        by_cases har : a < h * b
        · have : θ * (a - bn) ≤ a - bn := by nlinarith
          split_ifs <;> linarith
        · push Not at har
          rw [if_neg (not_lt.2 har)] at hacc'
          have hU0 : (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) = 0 := by
            rw [if_neg (by linarith), if_neg (by linarith)]
          rw [hU0]
          nlinarith
      · push Not at hbna
        have hact := dkl4_act_liq (lt_of_lt_of_le hbna hbnr) hbna
        simp only [equityPayoff, liqInd, hact, ↓reduceIte]
        linarith
    · push Not at hbnr
      by_cases har : a < h * b
      · have hact := dkl4_act_liq har (lt_trans har hbnr)
        simp only [equityPayoff, liqInd, hact, ↓reduceIte]
        linarith
      · push Not at har
        have hact := dkl4_act_reneg har hbnr
        rw [if_neg (not_lt.2 har)] at hacc'
        simp only [equityPayoff, liqInd, hact, reduceCtorEq, ↓reduceIte] at hacc' ⊢
        have hU0 : (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) = 0 := by
          rw [if_neg (by linarith), if_neg (by linarith)]
        rw [hU0]
        nlinarith
  · simp only [if_neg hacc]
    by_cases har : a < h * b
    · simp only [liqInd, equityPayoff, dkl4_act_liq har (lt_of_lt_of_le har hrb), ↓reduceIte]
      linarith
    · push Not at har
      have hU0 : (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) = 0 := by
        rw [if_neg (by linarith), if_neg (by linarith)]
      rw [hU0]
      simp only [liqInd, if_neg (dkl4_not_liq har)]
      simp

/-- Some feasible offer gives the dealer `U`. -/
lemma dkl4_lower (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 1 / 2 < h) (hh1 : h ≤ 1) :
    ∃ o ∈ offerSet b, dealerPayoff a b h o =
      (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) := by
  have hrb : h * b ≤ b := by nlinarith
  by_cases h1 : a < b - h * b
  · have har : a < h * b := by nlinarith
    have hliq := dkl4_act_liq har (by linarith : a < b)
    have hacc : accepts a b h (b, 0) := by unfold accepts; simp
    refine ⟨(b, 0), ⟨⟨hb, le_refl _⟩, ⟨le_refl _, zero_le_one⟩⟩, ?_⟩
    rw [if_pos h1]
    simp [dealerPayoff, faceValue, stake, injection, hacc, equityPayoff, liqInd, hliq]
  by_cases h2 : a < h * b
  · have hliq := dkl4_act_liq h2 (lt_of_lt_of_le h2 hrb)
    have hrep := dkl4_act_rep (r := h * b) (le_refl a) (fun h' => absurd h' (not_le.2 h2))
    have hacc : accepts a b h (a, 1) := by
      unfold accepts; simp [equityPayoff, hliq]
    refine ⟨(a, 1), ⟨⟨ha, by linarith⟩, ⟨zero_le_one, le_refl _⟩⟩, ?_⟩
    rw [if_neg h1, if_pos h2]
    simp [dealerPayoff, faceValue, stake, injection, hacc, equityPayoff, liqInd, hrep]
  · push Not at h2
    have hacc : accepts a b h (b, 0) := by unfold accepts; simp
    refine ⟨(b, 0), ⟨⟨hb, le_refl _⟩, ⟨le_refl _, zero_le_one⟩⟩, ?_⟩
    rw [if_neg h1, if_neg (not_lt.2 h2)]
    simp [dealerPayoff, faceValue, stake, injection, hacc, liqInd, dkl4_not_liq h2]

/-- Pointwise payoffs at a dealer-optimal offer: the dealer gets `U`, and away from
`a = b − h b` the lender and dealer together get `0`, `a` or `h b` by region. -/
lemma dkl4_point (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 1 / 2 < h) (hh1 : h ≤ 1)
    (o : ℝ × ℝ) (ho : o ∈ offerSet b)
    (hopt : ∀ o' ∈ offerSet b, dealerPayoff a b h o' ≤ dealerPayoff a b h o) :
    dealerPayoff a b h o =
        (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) ∧
      (a ≠ b - h * b → lenderPayoff a b h o + dealerPayoff a b h o =
        (if a < b - h * b then 0 else if a < h * b then a else h * b)) := by
  have hD : dealerPayoff a b h o =
      (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) := by
    obtain ⟨o', ho', he⟩ := dkl4_lower a b h ha hb hh hh1
    exact le_antisymm (dkl4_upper a b h hb hh hh1 o ho) (he ▸ hopt o' ho')
  refine ⟨hD, fun hne => ?_⟩
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  set r := h * b with hr
  have hrb : r ≤ b := by nlinarith
  have hbr : b - r ≤ r := by nlinarith
  have hr0 : 0 ≤ r := by nlinarith
  have hE0 : equityPayoff a b r = if a < r then 0 else a - r := by
    split_ifs with har
    · simp [equityPayoff, dkl4_act_liq har (lt_of_lt_of_le har hrb)]
    · exact dkl4_eq_ra (not_lt.1 har) hrb
  -- unify accepted and rejected offers: face value `d`, stake `t`, injection `b − d`
  obtain ⟨d, t, hd0, hdb, ht0, ht1, hacc, hDd, hS⟩ : ∃ d t : ℝ, 0 ≤ d ∧ d ≤ b ∧ 0 ≤ t ∧ t ≤ 1 ∧
      equityPayoff a b r ≤ (1 - t) * equityPayoff a d r ∧
      dealerPayoff a b h (bn, θ) = t * equityPayoff a d r - (b - d) - r * liqInd a d r ∧
      lenderPayoff a b h (bn, θ) + dealerPayoff a b h (bn, θ)
        = t * equityPayoff a d r + debtPayoff a d r := by
    unfold dealerPayoff lenderPayoff faceValue stake injection
    by_cases hA : accepts a b h (bn, θ)
    · refine ⟨bn, θ, hbn0, hbnb, hθ0, hθ1, hA, ?_, ?_⟩
      · simp only [if_pos hA, ← hr]
      · simp only [if_pos hA, ← hr]; ring
    · refine ⟨b, 0, hb, le_refl _, le_refl _, zero_le_one, by simp, ?_, ?_⟩
      · simp only [if_neg hA, ← hr]; ring
      · simp only [if_neg hA, ← hr]; ring
  rw [hS]
  rw [hDd] at hD
  rw [hE0] at hacc
  obtain ⟨fRep, fRen, fLiq⟩ := dkl4_act_facts a d r
  rcases hact : defaultAction a d r
  · obtain ⟨hda, hdr⟩ := fRep hact
    simp only [equityPayoff, debtPayoff, liqInd, hact, reduceCtorEq, ↓reduceIte] at hD hacc ⊢
    by_cases h1 : a < b - r
    · exfalso
      rw [if_pos h1] at hD
      have : t * (a - d) ≤ a - d := by nlinarith
      linarith
    by_cases h2 : a < r
    · rw [if_neg h1, if_pos h2] at hD ⊢
      linarith
    · push Not at h2
      rw [if_neg h1, if_neg (not_lt.2 h2)] at hD ⊢
      rw [if_neg (not_lt.2 h2)] at hacc
      have := hdr h2
      nlinarith
  · obtain ⟨hra, hrd⟩ := fRen hact
    simp only [equityPayoff, debtPayoff, liqInd, hact, reduceCtorEq, ↓reduceIte] at hD hacc ⊢
    rw [if_neg (by linarith), if_neg (not_lt.2 hra)] at hD ⊢
    rw [if_neg (not_lt.2 hra)] at hacc
    nlinarith
  · obtain ⟨har, had⟩ := fLiq hact
    simp only [equityPayoff, debtPayoff, liqInd, hact, ↓reduceIte] at hD hacc ⊢
    by_cases h1 : a < b - r
    · rw [if_pos h1]; ring
    · exfalso
      rw [if_neg h1, if_pos har] at hD
      have : b - r < a := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hne)
      linarith

theorem solution (α Z k b h : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hk : 0 < k)
    (hb : 0 ≤ b) (hh : 1 / 2 < h) (hh1 : h ≤ 1) (σ : ℝ → ℝ × ℝ)
    (hσ : IsDealerOptimal α Z k b h σ) :
    let zL : ℝ := (b - h * b) / k ^ α
    let zR : ℝ := h * b / k ^ α
    premium2 α Z k b h σ =
        (1 / Z) * ((∫ z in Set.Icc (0 : ℝ) Z ∩ {z | z < zL}, h * b)
          + ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | zL ≤ z ∧ z < zR}, (b - z * k ^ α)) ∧
      debtValue2 α Z k b h σ =
        (1 / Z) * ((∫ z in Set.Icc (0 : ℝ) Z ∩ {z | zL ≤ z ∧ z < zR}, z * k ^ α)
          + ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | zR ≤ z}, h * b) := by
  intro zL zR
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set A : Set ℝ := {z | z < zL} with hAdef
  set B : Set ℝ := {z | zL ≤ z ∧ z < zR} with hBdef
  set C : Set ℝ := {z | zR ≤ z} with hCdef
  have hAm : MeasurableSet A := measurableSet_lt measurable_id measurable_const
  have hBm : MeasurableSet B :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  have hCm : MeasurableSet C := measurableSet_le measurable_const measurable_id
  have hiL : ∀ z : ℝ, assetValue α z k < b - h * b ↔ z < zL := fun z => (lt_div_iff₀ hkα).symm
  have hiR : ∀ z : ℝ, assetValue α z k < h * b ↔ z < zR := fun z => (lt_div_iff₀ hkα).symm
  let fA : ℝ → ℝ := A.indicator (fun _ => h * b)
  let fB : ℝ → ℝ := B.indicator (fun z => b - z * k ^ α)
  let gB : ℝ → ℝ := B.indicator (fun z => z * k ^ α)
  let gC : ℝ → ℝ := C.indicator (fun _ => h * b)
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) Z,
      dealerPayoff (assetValue α z k) b h (σ z) = -(fA z + fB z) ∧
      (z ≠ zL → lenderPayoff (assetValue α z k) b h (σ z) = gB z + gC z + fA z + fB z) := by
    intro z hz
    have ha : 0 ≤ assetValue α z k := mul_nonneg hz.1 hkα.le
    obtain ⟨h1, h2⟩ := dkl4_point _ b h ha hb hh hh1 (σ z) (hσ z hz).1 (hσ z hz).2
    have hne : z ≠ zL → assetValue α z k ≠ b - h * b := fun hz' he => by
      apply hz'
      simp only [zL, ← he, assetValue]
      field_simp
    simp only [fA, fB, gB, gC]
    by_cases hzA : z < zL
    · have hzR : z < zR := by
        have := (hiL z).2 hzA
        exact (hiR z).1 (by nlinarith)
      have mA : z ∈ A := hzA
      have mB : z ∉ B := fun hm => absurd hm.1 (not_le.2 hzA)
      have mC : z ∉ C := fun hm => absurd hm (not_le.2 hzR)
      rw [if_pos ((hiL z).2 hzA)] at h1 h2
      rw [Set.indicator_of_mem mA, Set.indicator_of_notMem mB, Set.indicator_of_notMem mB,
        Set.indicator_of_notMem mC]
      refine ⟨by rw [h1]; ring, fun hz' => ?_⟩
      have := h2 (hne hz')
      linarith
    · push Not at hzA
      have mA : z ∉ A := fun hm => absurd hm (not_lt.2 hzA)
      rw [if_neg (by rw [hiL]; exact not_lt.2 hzA)] at h1 h2
      rw [Set.indicator_of_notMem mA]
      by_cases hzR : z < zR
      · have mB : z ∈ B := ⟨hzA, hzR⟩
        have mC : z ∉ C := fun hm => absurd hm (not_le.2 hzR)
        rw [if_pos ((hiR z).2 hzR)] at h1 h2
        rw [Set.indicator_of_mem mB, Set.indicator_of_mem mB, Set.indicator_of_notMem mC]
        refine ⟨by rw [h1]; simp [assetValue], fun hz' => ?_⟩
        have := h2 (hne hz')
        simp only [assetValue] at this h1 ⊢
        linarith
      · have mB : z ∉ B := fun hm => hzR hm.2
        have mC : z ∈ C := not_lt.1 hzR
        rw [if_neg (by rw [hiR]; exact hzR)] at h1 h2
        rw [Set.indicator_of_notMem mB, Set.indicator_of_notMem mB, Set.indicator_of_mem mC]
        refine ⟨by rw [h1]; ring, fun hz' => ?_⟩
        have := h2 (hne hz')
        linarith
  have hIA : IntegrableOn fA (Set.Icc 0 Z) := (continuous_const.integrableOn_Icc).indicator hAm
  have hIB : IntegrableOn fB (Set.Icc 0 Z) :=
    ((by fun_prop : Continuous fun z : ℝ => b - z * k ^ α).integrableOn_Icc).indicator hBm
  have hIgB : IntegrableOn gB (Set.Icc 0 Z) :=
    ((by fun_prop : Continuous fun z : ℝ => z * k ^ α).integrableOn_Icc).indicator hBm
  have hIgC : IntegrableOn gC (Set.Icc 0 Z) := (continuous_const.integrableOn_Icc).indicator hCm
  have hD : ∫ z in Set.Icc (0 : ℝ) Z, dealerPayoff (assetValue α z k) b h (σ z)
      = -((∫ z in Set.Icc (0 : ℝ) Z, fA z) + ∫ z in Set.Icc (0 : ℝ) Z, fB z) := by
    rw [← integral_add hIA hIB, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).1)
  have hL : ∫ z in Set.Icc (0 : ℝ) Z, lenderPayoff (assetValue α z k) b h (σ z)
      = (∫ z in Set.Icc (0 : ℝ) Z, gB z) + (∫ z in Set.Icc (0 : ℝ) Z, gC z)
        + (∫ z in Set.Icc (0 : ℝ) Z, fA z) + ∫ z in Set.Icc (0 : ℝ) Z, fB z := by
    have h1 : IntegrableOn (fun z => gB z + gC z) (Set.Icc 0 Z) := hIgB.add hIgC
    have h2 : IntegrableOn (fun z => gB z + gC z + fA z) (Set.Icc 0 Z) := h1.add hIA
    rw [← integral_add hIgB hIgC, ← integral_add h1 hIA, ← integral_add h2 hIB]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [(Set.countable_singleton zL).ae_notMem volume] with z hz hzI
    exact (hpt z hzI).2 hz
  have hP : premium2 α Z k b h σ =
      (1 / Z) * ((∫ z in Set.Icc (0 : ℝ) Z ∩ A, h * b)
        + ∫ z in Set.Icc (0 : ℝ) Z ∩ B, (b - z * k ^ α)) := by
    unfold premium2 expect
    rw [hD, ← setIntegral_indicator hAm, ← setIntegral_indicator hBm]
    ring
  refine ⟨hP, ?_⟩
  unfold debtValue2
  rw [hP]
  unfold expect
  rw [hL]
  simp only [fA, fB, gB, gC]
  rw [setIntegral_indicator hAm, setIntegral_indicator hBm, setIntegral_indicator hBm,
    setIntegral_indicator hCm]
  ring
