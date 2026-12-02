-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.bellman_potential_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:49.638563+00:00
-- url     : https://prove2.me/submissions/dd6c4ad3-20bc-46e0-b393-bac394412c58

import Mathlib
import Definitions.hex_8f.hex_33.Def_BudgetedAuctionLearning_Robustness_DualPotential

section
open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal ENNReal

namespace BudgetedAuctionLearning.Robustness
namespace Dev.Bellman

lemma payL_le (fmt : AuctionFormat) (bO : ℝ≥0) (bL : ℝ) (hb : 0 ≤ bL) :
    auctionPayL fmt bO bL ≤ bL := by
  unfold auctionPayL
  by_cases h : bL < (bO : ℝ)
  · simp [h, hb]
  · cases fmt <;> simp [h] <;> linarith [not_lt.mp h]

lemma next_nonneg (fmt : AuctionFormat) (ρL η lam : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hlam : 0 ≤ lam) (b : ℝ≥0) (v : ValuePair) :
    0 ≤ nextPacing ρL η lam (roundPayL fmt b v) := by
  have hv0 : (0 : ℝ) ≤ (v.1 : ℝ) := v.1.2.1
  have hv1 : (v.1 : ℝ) ≤ 1 := v.1.2.2
  have hp : roundPayL fmt b v ≤ 1 := (payL_le fmt b _ hv0).trans hv1
  unfold nextPacing
  have h1 : lam * roundPayL fmt b v ≤ lam := by nlinarith
  have h2 : 0 ≤ η * (lam - lam * roundPayL fmt b v) := mul_nonneg hη₀.le (by linarith)
  have h3 : 0 ≤ (1 - η) * lam := mul_nonneg (by linarith) hlam
  nlinarith [mul_pos hη₀ hρL]

lemma bell_nonneg (fmt : AuctionFormat) (D : Measure ValuePair) (ρL η μ : ℝ) (τ : ℕ) (lam : ℝ) :
    0 ≤ bellmanValue fmt D ρL η μ τ lam := by
  cases τ with
  | zero => simp [bellmanValue]
  | succ τ =>
    rw [bellmanValue]
    refine le_trans ?_ (le_iSup _ (⟨fun _ => 0, measurable_const⟩ : FakeValue))
    have h1 : expValue D ⟨fun _ => 0, measurable_const⟩ = 0 := by
      have : ∀ v : ValuePair, ¬ ((v.1 : ℝ) < 0) := fun v => not_lt.mpr v.1.2.1
      unfold expValue roundValue; simp [this]
    have h2 : expPayO fmt D ⟨fun _ => 0, measurable_const⟩ = 0 := by
      unfold expPayO roundPayO auctionPayO
      have : ∀ v : ValuePair, ¬ ((v.1 : ℝ) < 0) := fun v => not_lt.mpr v.1.2.1
      simp [this]
    rw [h1, h2]
    simp
    exact EReal.coe_ennreal_nonneg _

lemma ofReal_ineq (c g : ℝ) (hg : 0 ≤ g) (hr : 0 ≤ c + g) :
    ENNReal.ofReal (c + g) + ENNReal.ofReal (-c) ≤ ENNReal.ofReal c + ENNReal.ofReal g := by
  rcases le_total 0 c with hc | hc
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -c ≤ 0), ENNReal.ofReal_add hc hg]; simp
  · rw [ENNReal.ofReal_of_nonpos hc, ← ENNReal.ofReal_add hr (by linarith)]
    simp

lemma expValue_ne_top (D : Measure ValuePair) [IsProbabilityMeasure D] (a : FakeValue) :
    expValue D a ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂D) (by simp) (lintegral_mono fun v => ?_)
  unfold roundValue
  have h0 := v.2.2.1
  have h1 := v.2.2.2
  have : (v.2 : ℝ) * (if (v.1 : ℝ) < (a.toFun v.2 : ℝ) then 1 else 0) ≤ 1 := by
    split_ifs <;> simp <;> linarith
  simpa using this

lemma bound (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]
    (ρL η μ : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η) (hη₁ : η < 1) (G : ℝ → ℝ) (A : ℝ)
    (hG : PotentialCriterion fmt D ρL η μ G A) :
    ∀ (τ : ℕ) (lam : ℝ), 0 ≤ lam →
      bellmanValue fmt D ρL η μ τ lam ≤ ((A * τ + (1 / η) * G lam : ℝ) : EReal) := by
  intro τ
  induction τ with
  | zero =>
    intro lam hlam
    simp only [bellmanValue, Nat.cast_zero, mul_zero, zero_add]
    exact_mod_cast (by have := hG.nonneg lam hlam; positivity : (0:ℝ) ≤ 1 / η * G lam)
  | succ τ ih =>
    intro lam hlam
    rw [bellmanValue]
    refine iSup_le fun a => ?_
    set e := expValue D a with he
    set pen := ENNReal.ofReal (μ * lam) * expPayO fmt D a with hpen
    set nx : ValuePair → ℝ := fun v => nextPacing ρL η lam (roundPayL fmt (a.toFun v.2) v) with hnx
    set K := ∫⁻ v, ENNReal.ofReal (G (nx v)) ∂D with hK
    set Iv := ∫⁻ v, (bellmanValue fmt D ρL η μ τ (nx v)).toENNReal ∂D with hIv
    have hstep : potentialStep fmt D ρL η μ G lam a ≤ (A : EReal) :=
      (le_iSup (fun a => potentialStep fmt D ρL η μ G lam a) a).trans (hG.step lam hlam)
    have he_top : e ≠ ⊤ := expValue_ne_top D a
    by_cases hp : pen = ⊤
    · rw [hp, EReal.coe_ennreal_top]
      have : ((e : ℝ≥0∞) : EReal) - ⊤ = ⊥ := by
        obtain ⟨e', hee⟩ : ∃ e' : ℝ, ((e : ℝ≥0∞) : EReal) = (e' : EReal) :=
          ⟨e.toReal, (EReal.coe_ennreal_toReal he_top).symm⟩
        rw [hee]; simp
      rw [this, EReal.bot_add]; exact bot_le
    have hstep' : (e : EReal) - (pen : EReal) + ((η⁻¹ : ℝ) : EReal) * ((K : EReal) - ((G lam : ℝ) : EReal)) ≤ (A : EReal) := hstep
    have hE : ((e : ℝ≥0∞) : EReal) = ((e.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal he_top).symm
    have hPn : ((pen : ℝ≥0∞) : EReal) = ((pen.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal hp).symm
    have hηinv : (0 : ℝ) < η⁻¹ := inv_pos.mpr hη₀
    have hKtop : K ≠ ⊤ := by
      intro hKt
      rw [hKt, hE, hPn, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.coe_mul_top_of_pos hηinv] at hstep'
      rw [← EReal.coe_sub, EReal.coe_add_top] at hstep'
      exact absurd hstep' (by simp)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = A * τ := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = η⁻¹ := ⟨_, rfl⟩
    have hwpos : 0 < w := by rw [hw]; exact hηinv
    have hnn : ∀ v, 0 ≤ nx v := fun v => next_nonneg fmt ρL η lam hρL hη₀ hη₁ hlam _ v
    have hr : ∀ v, bellmanValue fmt D ρL η μ τ (nx v) ≤ ((c + w * G (nx v) : ℝ) : EReal) := by
      intro v; rw [hc, hw, ← one_div]; exact ih (nx v) (hnn v)
    have hr0 : ∀ v, 0 ≤ c + w * G (nx v) := fun v =>
      EReal.coe_nonneg.mp ((bell_nonneg fmt D ρL η μ τ (nx v)).trans (hr v))
    have hg : ∀ v, 0 ≤ w * G (nx v) := fun v =>
      mul_nonneg hwpos.le (hG.nonneg (nx v) (hnn v))
    have hpt : ∀ v, (bellmanValue fmt D ρL η μ τ (nx v)).toENNReal + ENNReal.ofReal (-c) ≤
        ENNReal.ofReal c + ENNReal.ofReal w * ENNReal.ofReal (G (nx v)) := by
      intro v
      have h1 : (bellmanValue fmt D ρL η μ τ (nx v)).toENNReal ≤ ENNReal.ofReal (c + w * G (nx v)) := by
        have := EReal.toENNReal_le_toENNReal (hr v)
        rwa [EReal.real_coe_toENNReal] at this
      have h2 := ofReal_ineq c (w * G (nx v)) (hg v) (hr0 v)
      rw [ENNReal.ofReal_mul hwpos.le] at h2
      exact (add_le_add_left h1 _).trans h2
    have h1 : ∫⁻ v, ((bellmanValue fmt D ρL η μ τ (nx v)).toENNReal + ENNReal.ofReal (-c)) ∂D =
        Iv + ENNReal.ofReal (-c) := by
      rw [lintegral_add_right _ measurable_const]; simp; rfl
    have h2 : ∫⁻ v, (ENNReal.ofReal c + ENNReal.ofReal w * ENNReal.ofReal (G (nx v))) ∂D =
        ENNReal.ofReal c + ENNReal.ofReal w * K := by
      rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simp; rfl
    have hA : Iv + ENNReal.ofReal (-c) ≤ ENNReal.ofReal c + ENNReal.ofReal w * K := by
      rw [← h1, ← h2]; exact lintegral_mono hpt
    have hmt : ENNReal.ofReal w * K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKtop
    have hrhs : ENNReal.ofReal c + ENNReal.ofReal w * K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hmt⟩
    have hIvtop : Iv ≠ ⊤ := ne_top_of_le_ne_top hrhs (le_trans le_self_add hA)
    have hA' := ENNReal.toReal_mono hrhs hA
    rw [ENNReal.toReal_add hIvtop ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hmt,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hwpos.le] at hA'
    have hIr : Iv.toReal ≤ c + w * K.toReal := by
      rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at hA'
      rcases le_total 0 c with hc0 | hc0
      · rw [max_eq_right (by linarith : -c ≤ 0), max_eq_left hc0] at hA'; linarith
      · rw [max_eq_left (by linarith : (0:ℝ) ≤ -c), max_eq_right hc0] at hA'; linarith
    rw [hE, hPn, EReal.coe_ennreal_toReal hIvtop |>.symm]
    have hstep2 := hstep'
    rw [hE, hPn, EReal.coe_ennreal_toReal hKtop |>.symm, ← hw] at hstep2
    rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hs3 : (e.toReal - pen.toReal + w * (K.toReal - G lam) : ℝ) ≤ A := by exact_mod_cast hstep2
    have hcast : ((τ + 1 : ℕ) : ℝ) = (τ : ℝ) + 1 := by push_cast; ring
    rw [hcast, one_div, ← hw]
    have : w * (K.toReal - G lam) = w * K.toReal - w * G lam := mul_sub _ _ _
    linarith

end Dev.Bellman

theorem chk_bellman_potential_bound (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]
    (ρL η μ : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η) (hη₁ : η < 1) (hμ : 0 ≤ μ) (G : ℝ → ℝ) (A : ℝ)
    (hG : PotentialCriterion fmt D ρL η μ G A) (τ : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    bellmanValue fmt D ρL η μ τ lam ≤ ((A * τ + (1 / η) * G lam : ℝ) : EReal) :=
  Dev.Bellman.bound fmt D ρL η μ hρL hη₀ hη₁ G A hG τ lam hlam
end BudgetedAuctionLearning.Robustness
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.chk_bellman_potential_bound := @BudgetedAuctionLearning.Robustness.chk_bellman_potential_bound
