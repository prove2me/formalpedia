-- Prove2me | solution 1 for KallMayerSLP.SimpleRecourse.eq_2_53_2_54
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:13:19.689644+00:00
-- url     : https://prove2.me/submissions/334b57f2-cbf2-463a-b5a1-d214389493b7

import Mathlib
import Definitions.hex_1c.hex_e8.Def_KallMayerSLP_SimpleRecourse_srt
import Definitions.hex_be.hex_89.Def_KallMayerSLP_SimpleRecourse_expectedSRT
import Theorems.hex_db.hex_e1.Thm_KallMayerSLP_SimpleRecourse_lemma_2_10

open MeasureTheory
set_option autoImplicit false
open MeasureTheory KallMayerSLP.SimpleRecourse

private theorem round5_srt_jensen
    (α β γ : ℝ) (hαβ : 0 ≤ α + β) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable (fun ξ => ξ) Q) (z : ℝ) :
    srt α β γ z (∫ ξ, ξ ∂Q) ≤ expectedSRT α β γ Q z := by
  have hu : Integrable (fun ξ => ξ - z) Q := hQ.sub (integrable_const z)
  have hp : Integrable (fun ξ => (ξ-z)⁺) Q := hu.pos_part
  have hn : Integrable (fun ξ => (ξ-z)⁻) Q := hu.neg_part
  let A : ℝ := ∫ ξ, (ξ-z)⁺ ∂Q
  let B : ℝ := ∫ ξ, (ξ-z)⁻ ∂Q
  have hA : 0 ≤ A := integral_nonneg (fun ξ => posPart_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun ξ => negPart_nonneg _)
  have hmean : (∫ ξ, ξ ∂Q) - z = A - B := by
    calc
      (∫ ξ, ξ ∂Q) - z = ∫ ξ, ξ-z ∂Q := by
        rw [integral_sub hQ (integrable_const z)]
        simp
      _ = ∫ ξ, (ξ-z)⁺ - (ξ-z)⁻ ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun ξ => (posPart_sub_negPart (ξ-z)).symm)
      _ = A - B := integral_sub hp hn
  unfold expectedSRT srt
  rw [integral_add (hp.const_mul α) (hn.const_mul β), integral_const_mul, integral_const_mul]
  change α * ((∫ ξ, ξ ∂Q) - z)⁺ + β * ((∫ ξ, ξ ∂Q) - z)⁻ - γ ≤ α*A + β*B - γ
  rw [hmean]
  rcases le_total A B with hAB | hBA
  · have hdiff : A-B ≤ 0 := sub_nonpos.mpr hAB
    have hnegdiff : 0 ≤ -(A-B) := neg_nonneg.mpr hdiff
    simp only [posPart_def, negPart_def, sup_eq_right.mpr hdiff, sup_eq_left.mpr hnegdiff]
    nlinarith [mul_nonneg hαβ hA]
  · have hdiff : 0 ≤ A-B := sub_nonneg.mpr hBA
    have hnegdiff : -(A-B) ≤ 0 := neg_nonpos.mpr hdiff
    simp only [posPart_def, negPart_def, sup_eq_left.mpr hdiff, sup_eq_right.mpr hnegdiff]
    nlinarith [mul_nonneg hαβ hB]

private theorem round5_esrt_eq_integral
    (α β γ : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable (fun ξ => ξ) Q) (z : ℝ) :
    expectedSRT α β γ Q z = ∫ ξ, srt α β γ z ξ ∂Q := by
  have hu : Integrable (fun ξ => ξ-z) Q := hQ.sub (integrable_const z)
  have hp : Integrable (fun ξ => (ξ-z)⁺) Q := hu.pos_part
  have hn : Integrable (fun ξ => (ξ-z)⁻) Q := hu.neg_part
  unfold expectedSRT srt
  have hnum : Integrable (fun ξ => α * (ξ-z)⁺ + β * (ξ-z)⁻) Q :=
    (hp.const_mul α).add (hn.const_mul β)
  rw [integral_sub hnum (integrable_const γ)]
  simp

theorem solution (α β γ : ℝ) (hαβ : 0 ≤ α + β) (P : Measure ℝ) [IsProbabilityMeasure P]
    (a b : ℝ) (hsupp : P.support = Set.Icc a b) :
    (∀ z : ℝ, z ≤ a ∨ b ≤ z → expectedSRT α β γ P z = srt α β γ z (∫ ξ, ξ ∂P)) ∧
    (∀ z ∈ Set.Ioo a b,
      srt α β γ z (∫ ξ, ξ ∂P) ≤ expectedSRT α β γ P z ∧
        expectedSRT α β γ P z ≤
          (b - ∫ ξ, ξ ∂P) / (b - a) * srt α β γ z a +
            ((∫ ξ, ξ ∂P) - a) / (b - a) * srt α β γ z b) := by
  have hae : ∀ᵐ ξ ∂P, ξ ∈ Set.Icc a b := by
    change Set.Icc a b ∈ ae P
    rw [← hsupp]
    exact P.support_mem_ae
  have hP : Integrable (fun ξ : ℝ => ξ) P := by
    have hi : IntegrableOn (fun ξ : ℝ => ξ) (Set.Icc a b) P :=
      continuous_id.integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hi
  have hmean_a : a ≤ ∫ ξ, ξ ∂P := by
    have h := integral_mono_ae (integrable_const a) hP (hae.mono (fun ξ hξ => hξ.1))
    simpa using h
  have hmean_b : (∫ ξ, ξ ∂P) ≤ b := by
    have h := integral_mono_ae hP (integrable_const b) (hae.mono (fun ξ hξ => hξ.2))
    simpa using h
  have hint (z : ℝ) : Integrable (fun ξ => srt α β γ z ξ) P := by
    have hu : Integrable (fun ξ : ℝ => ξ-z) P := hP.sub' (integrable_const z)
    have hp : Integrable (fun ξ : ℝ => (ξ-z)⁺) P := hu.pos_part
    have hn : Integrable (fun ξ : ℝ => (ξ-z)⁻) P := hu.neg_part
    exact ((hp.const_mul α).add (hn.const_mul β)).sub (integrable_const γ)
  constructor
  · intro z hz
    rw [round5_esrt_eq_integral α β γ P hP z]
    rcases hz with hza | hbz
    · have hlin : (fun ξ => srt α β γ z ξ) =ᵐ[P] (fun ξ => α*(ξ-z)-γ) := by
        filter_upwards [hae] with ξ hξ
        have hnonneg : 0 ≤ ξ-z := sub_nonneg.mpr (hza.trans hξ.1)
        simp only [srt, posPart_def, negPart_def, max_eq_left hnonneg,
          max_eq_right (neg_nonpos.mpr hnonneg), mul_zero, add_zero]
      rw [integral_congr_ae hlin,
        integral_sub ((hP.sub' (integrable_const z)).const_mul α) (integrable_const γ),
        integral_const_mul, integral_sub hP (integrable_const z)]
      have hnonneg : 0 ≤ (∫ ξ, ξ ∂P)-z := sub_nonneg.mpr (hza.trans hmean_a)
      have hm : z ≤ ∫ ξ, ξ ∂P := hza.trans hmean_a
      simp [srt, posPart_def, negPart_def, max_eq_left hnonneg,
        max_eq_right (sub_nonpos.mpr hm)]
    · have hlin : (fun ξ => srt α β γ z ξ) =ᵐ[P] (fun ξ => β*(z-ξ)-γ) := by
        filter_upwards [hae] with ξ hξ
        have hnonpos : ξ-z ≤ 0 := sub_nonpos.mpr (hξ.2.trans hbz)
        have hnonneg' : 0 ≤ z-ξ := sub_nonneg.mpr (hξ.2.trans hbz)
        simp only [srt, posPart_def, negPart_def, neg_sub, max_eq_right hnonpos,
          max_eq_left hnonneg', mul_zero, zero_add]
      have hd : Integrable (fun ξ : ℝ => z-ξ) P := (integrable_const z).sub' hP
      rw [integral_congr_ae hlin, integral_sub (hd.const_mul β) (integrable_const γ),
        integral_const_mul, integral_sub (integrable_const z) hP]
      have hnonpos : (∫ ξ, ξ ∂P)-z ≤ 0 := sub_nonpos.mpr (hmean_b.trans hbz)
      have hm : (∫ ξ, ξ ∂P) ≤ z := hmean_b.trans hbz
      simp [srt, posPart_def, negPart_def, max_eq_right hnonpos,
        max_eq_left (sub_nonneg.mpr hm)]
  · intro z hz
    refine ⟨round5_srt_jensen α β γ hαβ P hP z, ?_⟩
    have hab : 0 < b-a := sub_pos.mpr (hz.1.trans hz.2)
    have hc := (lemma_2_10 α β γ hαβ P hP).1 z
    have hpoint (ξ : ℝ) (hξ : ξ ∈ Set.Icc a b) :
        srt α β γ z ξ ≤ (b-ξ)/(b-a) * srt α β γ z a +
          (ξ-a)/(b-a) * srt α β γ z b := by
      have ha : 0 ≤ (b-ξ)/(b-a) := div_nonneg (sub_nonneg.mpr hξ.2) hab.le
      have hb : 0 ≤ (ξ-a)/(b-a) := div_nonneg (sub_nonneg.mpr hξ.1) hab.le
      have hw : (b-ξ)/(b-a) + (ξ-a)/(b-a) = 1 := by
        field_simp [ne_of_gt hab]
        ring
      have hv : (b-ξ)/(b-a) * a + (ξ-a)/(b-a) * b = ξ := by
        field_simp [ne_of_gt hab]
        ring
      have h := hc.2 (Set.mem_univ a) (Set.mem_univ b) ha hb hw
      simpa only [smul_eq_mul, hv] using h
    have hA : Integrable (fun ξ : ℝ => (b-ξ)/(b-a) * srt α β γ z a) P :=
      (((integrable_const b).sub' hP).div_const (b-a)).mul_const _
    have hB : Integrable (fun ξ : ℝ => (ξ-a)/(b-a) * srt α β γ z b) P :=
      ((hP.sub' (integrable_const a)).div_const (b-a)).mul_const _
    rw [round5_esrt_eq_integral α β γ P hP z]
    calc
      (∫ ξ, srt α β γ z ξ ∂P) ≤
          ∫ ξ, (b-ξ)/(b-a) * srt α β γ z a + (ξ-a)/(b-a) * srt α β γ z b ∂P :=
        integral_mono_ae (hint z) (hA.add hB) (hae.mono (fun ξ hξ => hpoint ξ hξ))
      _ = _ := by
        rw [integral_add hA hB, integral_mul_const, integral_mul_const,
          integral_div, integral_div, integral_sub (integrable_const b) hP,
          integral_sub hP (integrable_const a)]
        simp
