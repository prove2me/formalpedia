-- Prove2me | solution 1 for NegativeDP.Stationary.theorem51bce
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:23:12.789367+00:00
-- url     : https://prove2.me/submissions/55ca8f71-7e41-4ac4-9656-bbe45852bd71

import Definitions.hex_b4.hex_c7.Def_NegativeDP_Stationary_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace R9NDPTranslate

theorem pointwise (a : EReal) (c : ℝ) (ha : 0 ≤ a) (hac : 0 ≤ a - (c : EReal)) :
    (a - (c : EReal)).toENNReal + ENNReal.ofReal c = a.toENNReal + ENNReal.ofReal (-c) := by
  induction a with
  | bot => exact absurd ha (by simp)
  | top => simp
  | coe r =>
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    have hr : 0 ≤ r := by exact_mod_cast ha
    have hrc : 0 ≤ r - c := by
      have : ((r - c : ℝ) : EReal) = (r : EReal) - (c : EReal) := EReal.coe_sub r c
      rw [← this] at hac; exact_mod_cast hac
    rcases le_or_gt 0 c with hc | hc
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -c ≤ 0), add_zero, ← ENNReal.ofReal_add hrc hc]
      ring_nf
    · rw [ENNReal.ofReal_of_nonpos hc.le, add_zero, ← ENNReal.ofReal_add hr (by linarith)]
      ring_nf

theorem final (I I' : ℝ≥0∞) (c : ℝ) (h : I' + ENNReal.ofReal c = I + ENNReal.ofReal (-c)) :
    -((I' : EReal)) = -((I : EReal)) + (c : EReal) := by
  by_cases hI : I = ⊤
  · have hI' : I' = ⊤ := by
      rw [hI, top_add] at h
      by_contra hne
      exact ENNReal.add_ne_top.mpr ⟨hne, ENNReal.ofReal_ne_top⟩ h
    rw [hI, hI']
    simp
  · have hI' : I' ≠ ⊤ := by
      intro hI'
      rw [hI', top_add] at h
      exact ENNReal.add_ne_top.mpr ⟨hI, ENNReal.ofReal_ne_top⟩ h.symm
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add hI' ENNReal.ofReal_ne_top, ENNReal.toReal_add hI ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h2
    rw [← EReal.coe_ennreal_toReal hI, ← EReal.coe_ennreal_toReal hI', ← EReal.coe_neg,
      ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have : max c 0 - max (-c) 0 = c := by
      rcases le_or_gt 0 c with hc | hc
      · rw [max_eq_left hc, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hc.le, max_eq_left (by linarith)]; ring
    linarith

end R9NDPTranslate

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan)
open NegativeDP.Stationary

lemma r9ndp_T_mono {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : NegativeDP.Stationary.Problem S A) (f : {g : S → A // Measurable g})
    (u v : S → EReal) (huv : u ≤ v) : T P f u ≤ T P f v := by
  intro s
  unfold T
  rw [EReal.neg_le_neg_iff]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono fun t =>
    add_le_add le_rfl (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (huv t))))


open NegativeDP.Stationary

theorem solution {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] (P : Problem S A) (f : {g : S → A // Measurable g}) :
    (∀ (u : S → EReal) (c : ℝ), IsNegM u → IsNegM (fun s => u s + c) →
      T P f (fun s => u s + c) = fun s => T P f u s + c) ∧
    (∀ uj : ℕ → S → EReal, (∀ j, IsNegM (uj j)) →
      ∀ s, (⨆ j, T P f (uj j) s) ≤ T P f (fun t => ⨆ j, uj j t) s) ∧
    (∀ u : S → EReal, IsNegM u → ∀ s, T P f u s ≤ 0) := by
  constructor
  · intro u c hu huc
    funext s
    haveI := P.q_markov
    unfold T
    apply R9NDPTranslate.final
    have hpt : ∀ t, ENNReal.ofReal (-P.r (s, f.1 s, t)) + (-(u t + (c : EReal))).toENNReal +
        ENNReal.ofReal c = ENNReal.ofReal (-P.r (s, f.1 s, t)) + (-(u t)).toENNReal +
        ENNReal.ofReal (-c) := by
      intro t
      have hneg : -(u t + (c : EReal)) = -(u t) - (c : EReal) :=
        EReal.neg_add (Or.inr (EReal.coe_ne_top c)) (Or.inr (EReal.coe_ne_bot c))
      have ha : 0 ≤ -(u t) := EReal.neg_nonneg.mpr (hu.2 t)
      have hac : 0 ≤ -(u t) - (c : EReal) := by
        rw [← hneg]; exact EReal.neg_nonneg.mpr (huc.2 t)
      rw [hneg, add_assoc, add_assoc, R9NDPTranslate.pointwise _ c ha hac]
    have hprob : ∀ x, IsProbabilityMeasure (P.q x) := fun x => inferInstance
    rw [← mul_one (ENNReal.ofReal c), ← mul_one (ENNReal.ofReal (-c)),
      ← measure_univ (μ := P.q (s, f.1 s)), ← lintegral_const, ← lintegral_const,
      ← lintegral_add_right _ measurable_const, ← lintegral_add_right _ measurable_const]
    exact lintegral_congr hpt
  constructor
  · intro uj huj s
    apply iSup_le
    intro j
    exact r9ndp_T_mono P f (uj j) (fun t => ⨆ k, uj k t) (fun t => le_iSup (fun k => uj k t) j) s
  · intro u hu s
    unfold T
    exact EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)
