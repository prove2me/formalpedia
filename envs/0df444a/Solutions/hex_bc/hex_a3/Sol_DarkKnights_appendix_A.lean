-- Prove2me | solution 1 for DarkKnights.appendix_A
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:32:48.930484+00:00
-- url     : https://prove2.me/submissions/d8bc3e27-8b2b-4286-9b7f-b776d4a651f9

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_1c.hex_9a.Def_DarkKnights_ActiveSellerModel

open MeasureTheory DarkKnights

lemma appA_act_rep {a d r : ℝ} (hd : d ≤ a) (h : r ≤ a → d ≤ r) :
    defaultAction a d r = Action.repay := by
  unfold defaultAction
  rw [if_pos]
  exact ⟨by linarith, fun hr => by linarith [h hr]⟩

lemma appA_act_liq {a d r : ℝ} (har : a < r) (had : a < d) :
    defaultAction a d r = Action.liquidate := by
  unfold defaultAction
  rw [if_neg, if_neg]
  · rintro ⟨h1, -⟩; linarith
  · rintro ⟨h1, -⟩; linarith

lemma appA_point (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 1 ≤ h)
    (o : ℝ × ℝ) (ho : o ∈ offerSet b)
    (hopt : ∀ o' ∈ offerSet b, dealerPayoff a b h o' ≤ dealerPayoff a b h o) :
    dealerPayoff a b h o = (if a < b then a - b else 0) ∧ lenderPayoff a b h o = b := by
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  unfold dealerPayoff lenderPayoff at *
  unfold faceValue stake injection at *
  set r := h * b with hr
  have hbr : b ≤ r := by nlinarith
  by_cases hab : a < b
  · rw [if_pos hab]
    have hstat : equityPayoff a b r = 0 := by
      simp [equityPayoff, appA_act_liq (by linarith : a < r) hab]
    have hacc1 : ((a, 1) : ℝ × ℝ) ∈ offerSet b :=
      ⟨⟨ha, hab.le⟩, ⟨zero_le_one, le_refl (1 : ℝ)⟩⟩
    have hopt1 := hopt _ hacc1
    have hacta : defaultAction a a r = Action.repay :=
      appA_act_rep (le_refl a) (fun _ => by linarith)
    have hA1 : accepts a b h (a, 1) := by
      unfold accepts; rw [← hr, hstat]; simp
    rw [if_pos hA1, if_pos hA1, if_pos hA1] at hopt1
    simp only [equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, hacta] at hopt1
    by_cases hbna : bn ≤ a
    · have hact := appA_act_rep (r := r) hbna (fun _ => by linarith)
      have hacc : accepts a b h (bn, θ) := by
        unfold accepts; rw [← hr, hstat]; simp only [equityPayoff, hact]
        exact mul_nonneg (by linarith) (by linarith)
      simp only [if_pos hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff,
        hact] at hopt1 ⊢
      have : θ * (a - bn) ≤ a - bn := by nlinarith
      norm_num at hopt1 ⊢
      linarith
    · push Not at hbna
      have hact := appA_act_liq (by linarith : a < r) hbna
      have hacc : accepts a b h (bn, θ) := by
        unfold accepts; rw [← hr, hstat]; simp [equityPayoff, hact]
      simp only [if_pos hacc, equityPayoff, liqInd, ↓reduceIte, debtPayoff,
        hact] at hopt1 ⊢
      norm_num at hopt1 ⊢
      constructor <;> linarith
  · rw [if_neg hab]
    push Not at hab
    have hactb : defaultAction a b r = Action.repay := appA_act_rep hab (fun _ => hbr)
    by_cases hacc : accepts a b h (bn, θ)
    · have hacc' := hacc
      unfold accepts at hacc'
      rw [← hr] at hacc'
      have hact := appA_act_rep (r := r) (hbnb.trans hab) (fun _ => hbnb.trans hbr)
      simp only [equityPayoff, hact, hactb] at hacc'
      have hb0 : ((b, 0) : ℝ × ℝ) ∈ offerSet b :=
        ⟨⟨hb, le_refl b⟩, ⟨le_refl (0 : ℝ), zero_le_one⟩⟩
      have hopt0 := hopt _ hb0
      have hB0 : accepts a b h (b, 0) := by unfold accepts; simp
      rw [if_pos hB0, if_pos hB0, if_pos hB0] at hopt0
      simp only [if_pos hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff,
        hact, hactb] at hopt0 ⊢
      have : (1 - θ) * (a - bn) = (a - bn) - θ * (a - bn) := by ring
      norm_num at hopt0 ⊢
      linarith
    · simp only [if_neg hacc, equityPayoff, liqInd, reduceCtorEq, ↓reduceIte, debtPayoff,
        hactb]
      norm_num

lemma appA_values (α Z k b h : ℝ) (hk : 0 < k) (hb : 0 ≤ b) (hh : 1 ≤ h)
    (σ : ℝ → ℝ × ℝ) (hσ : IsDealerOptimal α Z k b h σ) :
    premium2 α Z k b h σ =
        (1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | z < b / k ^ α}, (b - z * k ^ α) ∧
      debtValue2 α Z k b h σ =
        (1 / Z) * ((∫ z in Set.Icc (0 : ℝ) Z ∩ {z | z < b / k ^ α}, z * k ^ α)
          + ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | b / k ^ α ≤ z}, b) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set T : Set ℝ := {z | z < b / k ^ α} with hT
  set S : Set ℝ := {z | b / k ^ α ≤ z} with hS
  have hTm : MeasurableSet T := measurableSet_Iio
  have hSm : MeasurableSet S := measurableSet_Ici
  have hiff : ∀ z : ℝ, assetValue α z k < b ↔ z < b / k ^ α := fun z => (lt_div_iff₀ hkα).symm
  set g : ℝ → ℝ := fun z => b - z * k ^ α with hg
  set f : ℝ → ℝ := fun z => z * k ^ α with hf
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) Z,
      dealerPayoff (assetValue α z k) b h (σ z) = -(T.indicator g z) ∧
      lenderPayoff (assetValue α z k) b h (σ z)
        = T.indicator f z + S.indicator (fun _ => b) z + T.indicator g z := by
    intro z hz
    have ha : 0 ≤ assetValue α z k := mul_nonneg hz.1 hkα.le
    obtain ⟨h1, h2⟩ := appA_point _ b h ha hb hh (σ z) (hσ z hz).1 (hσ z hz).2
    by_cases hzt : z < b / k ^ α
    · have hzT : z ∈ T := hzt
      have hzS : z ∉ S := not_le.2 hzt
      rw [if_pos ((hiff z).2 hzt)] at h1
      rw [Set.indicator_of_mem hzT, Set.indicator_of_mem hzT, Set.indicator_of_notMem hzS, h1, h2]
      simp only [hg, hf, assetValue]
      constructor <;> ring
    · have hn : ¬ assetValue α z k < b := fun h' => hzt ((hiff z).1 h')
      rw [if_neg hn] at h1
      have hzT : z ∉ T := hzt
      have hzS : z ∈ S := not_lt.1 hzt
      rw [Set.indicator_of_notMem hzT, Set.indicator_of_notMem hzT, Set.indicator_of_mem hzS,
        h1, h2]
      simp
  have hcg : Continuous g := by fun_prop
  have hcf : Continuous f := by fun_prop
  have hIg : IntegrableOn (T.indicator g) (Set.Icc 0 Z) := (hcg.integrableOn_Icc).indicator hTm
  have hIf : IntegrableOn (T.indicator f) (Set.Icc 0 Z) := (hcf.integrableOn_Icc).indicator hTm
  have hIS : IntegrableOn (S.indicator (fun _ : ℝ => b)) (Set.Icc 0 Z) :=
    (continuous_const.integrableOn_Icc).indicator hSm
  have hD : ∫ z in Set.Icc (0 : ℝ) Z, dealerPayoff (assetValue α z k) b h (σ z)
      = -∫ z in Set.Icc (0 : ℝ) Z, T.indicator g z := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).1)
  have hL : ∫ z in Set.Icc (0 : ℝ) Z, lenderPayoff (assetValue α z k) b h (σ z)
      = (∫ z in Set.Icc (0 : ℝ) Z, T.indicator f z)
        + (∫ z in Set.Icc (0 : ℝ) Z, S.indicator (fun _ => b) z)
        + ∫ z in Set.Icc (0 : ℝ) Z, T.indicator g z := by
    have hIfS : IntegrableOn (fun z => T.indicator f z + S.indicator (fun _ => b) z)
        (Set.Icc 0 Z) := hIf.add hIS
    rw [← integral_add hIf hIS, ← integral_add hIfS hIg]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (hpt z hz).2)
  have hP : premium2 α Z k b h σ = (1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z ∩ T, g z := by
    unfold premium2 expect
    rw [hD, ← setIntegral_indicator hTm]
    ring
  refine ⟨hP, ?_⟩
  unfold debtValue2
  rw [hP]
  unfold expect
  rw [hL, setIntegral_indicator hTm, setIntegral_indicator hSm, setIntegral_indicator hTm]
  ring

theorem solution (α Z k b h : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hk : 0 < k)
    (hb : 0 ≤ b) (hh : 1 < h) (σ σ' : ℝ → ℝ × ℝ) (hσ : DarkKnights.IsDealerOptimal α Z k b h σ)
    (hσ' : DarkKnights.IsDealerOptimal α Z k b 1 σ') :
    DarkKnights.premium2 α Z k b h σ =
        (1 / Z) * ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | z < b / k ^ α}, (b - z * k ^ α) ∧
      DarkKnights.debtValue2 α Z k b h σ =
        (1 / Z) * ((∫ z in Set.Icc (0 : ℝ) Z ∩ {z | z < b / k ^ α}, z * k ^ α)
          + ∫ z in Set.Icc (0 : ℝ) Z ∩ {z | b / k ^ α ≤ z}, b) ∧
      DarkKnights.debtValue2 α Z k b h σ = DarkKnights.debtValue2 α Z k b 1 σ' := by
  obtain ⟨h1, h2⟩ := appA_values α Z k b h hk hb hh.le σ hσ
  obtain ⟨-, h2'⟩ := appA_values α Z k b 1 hk hb le_rfl σ' hσ'
  exact ⟨h1, h2, h2.trans h2'.symm⟩
