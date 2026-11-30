-- Prove2me | solution 1 for FoundationsRL.E2DStructured.dec_le_decHull_of_finite_class
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:28.391082+00:00
-- url     : https://prove2.me/submissions/54878c7c-cb39-411b-9c13-4fa4e282be6c

import Mathlib
import Definitions.hex_d1.hex_c9.Def_FoundationsRL_E2DStructured_IsRewardClass
import Definitions.hex_b8.hex_e7.Def_FoundationsRL_E2DStructured_decHull
import Theorems.hex_3f.hex_9b.Thm_FoundationsRL_E2DStructured_finite_convex_alternative

open MeasureTheory
open scoped ENNReal

namespace FoundationsRL.E2DStructured.C4aux

open FoundationsRL.E2DStructured

variable {D : Type*} [MeasurableSpace D]

noncomputable def clampT (t : ℝ) : ℝ := max 0 (min t 1)

lemma clampT_nonneg (t : ℝ) : 0 ≤ clampT t := le_max_left _ _
lemma clampT_le_one (t : ℝ) : clampT t ≤ 1 := max_le zero_le_one (min_le_right _ _)
lemma clampT_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clampT t = t := by
  unfold clampT; rw [min_eq_left h1, max_eq_right h0]

noncomputable def mixPM (t : ℝ) (p q : ProbabilityMeasure D) : ProbabilityMeasure D :=
  ⟨ENNReal.ofReal (clampT t) • (p : Measure D) + ENNReal.ofReal (1 - clampT t) • (q : Measure D),
    ⟨by
      simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (clampT_nonneg t) (by linarith [clampT_le_one t])]
      simp⟩⟩

lemma lintegral_mixPM (t : ℝ) (p q : ProbabilityMeasure D) (h : D → ℝ≥0∞) :
    ∫⁻ x, h x ∂(mixPM t p q : Measure D) =
      ENNReal.ofReal (clampT t) * ∫⁻ x, h x ∂(p : Measure D) +
        ENNReal.ofReal (1 - clampT t) * ∫⁻ x, h x ∂(q : Measure D) := by
  change ∫⁻ x, h x ∂(ENNReal.ofReal (clampT t) • (p : Measure D) +
    ENNReal.ofReal (1 - clampT t) • (q : Measure D)) = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  rfl

lemma decObjective_eq_real (γ : ℝ) (f h : D → ℝ) (p : ProbabilityMeasure D)
    (hg : expectedGap f p ≠ ⊤) (hs : sqError p f h ≠ ⊤) :
    decObjective γ f h p = (((expectedGap f p).toReal - γ * (sqError p f h).toReal : ℝ) : EReal) := by
  unfold decObjective
  rw [← EReal.coe_ennreal_toReal hg, ← EReal.coe_ennreal_toReal hs, ← EReal.coe_mul,
    ← EReal.coe_sub]

lemma maxValue_le {f : D → ℝ} {B : ℝ} [Nonempty D] (hB : ∀ π, |f π| ≤ B) : maxValue f ≤ B :=
  ciSup_le fun π => (abs_le.1 (hB π)).2

lemma expectedGap_le {f : D → ℝ} {B : ℝ} [Nonempty D] (hB : ∀ π, |f π| ≤ B)
    (p : ProbabilityMeasure D) : expectedGap f p ≤ ENNReal.ofReal (2 * B) := by
  unfold expectedGap
  calc ∫⁻ π, ENNReal.ofReal (maxValue f - f π) ∂(p : Measure D)
      ≤ ∫⁻ _, ENNReal.ofReal (2 * B) ∂(p : Measure D) := by
        refine lintegral_mono fun π => ENNReal.ofReal_le_ofReal ?_
        have := maxValue_le hB
        have := (abs_le.1 (hB π)).1
        linarith
    _ = ENNReal.ofReal (2 * B) := by simp

lemma sqError_le {f g : D → ℝ} {B : ℝ} (hf : ∀ π, |f π| ≤ B) (hg : ∀ π, |g π| ≤ B)
    (p : ProbabilityMeasure D) : sqError p f g ≤ ENNReal.ofReal ((2 * B) ^ 2) := by
  unfold sqError
  calc ∫⁻ π, ENNReal.ofReal ((f π - g π) ^ 2) ∂(p : Measure D)
      ≤ ∫⁻ _, ENNReal.ofReal ((2 * B) ^ 2) ∂(p : Measure D) := by
        refine lintegral_mono fun π => ENNReal.ofReal_le_ofReal ?_
        have h1 := abs_le.1 (hf π)
        have h2 := abs_le.1 (hg π)
        have hB : 0 ≤ B := le_trans (abs_nonneg _) (hf π)
        nlinarith
    _ = ENNReal.ofReal ((2 * B) ^ 2) := by simp


lemma sq_identity {ι : Type*} [Fintype ι] (ν : ι → ℝ) (hν1 : ∑ i, ν i = 1) (a : ι → ℝ) (b : ℝ) :
    ∑ i, ν i * (a i - b) ^ 2 =
      ∑ i, ν i * (a i - ∑ j, ν j * a j) ^ 2 + ((∑ j, ν j * a j) - b) ^ 2 := by
  set m := ∑ j, ν j * a j with hm
  have e : ∀ i, ν i * (a i - b) ^ 2 =
      ν i * (a i - m) ^ 2 + (2 * (m - b)) * (ν i * a i) + ν i * (b ^ 2 - m ^ 2) := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hν1, ← hm]
  ring

lemma variance_lintegral {ι : Type*} [Fintype ι] (ν : ι → ℝ) (hν0 : ∀ i, 0 ≤ ν i)
    (hν1 : ∑ i, ν i = 1) (fs : ι → D → ℝ) (hfs : ∀ i, Measurable (fs i)) (h : D → ℝ)
    (hh : Measurable h) (p : ProbabilityMeasure D) :
    ∑ i, ENNReal.ofReal (ν i) * sqError p (fs i) (fun π => ∑ j, ν j * fs j π) ≤
      ∑ i, ENNReal.ofReal (ν i) * sqError p (fs i) h := by
  have hmg : Measurable (fun π => ∑ j, ν j * fs j π) :=
    Finset.measurable_sum _ fun j _ => (hfs j).const_mul _
  unfold sqError
  have key : ∀ (k : D → ℝ), Measurable k →
      ∑ i, ENNReal.ofReal (ν i) * ∫⁻ π, ENNReal.ofReal ((fs i π - k π) ^ 2) ∂(p : Measure D) =
        ∫⁻ π, ENNReal.ofReal (∑ i, ν i * (fs i π - k π) ^ 2) ∂(p : Measure D) := by
    intro k hk
    have hc : ∀ i, ENNReal.ofReal (ν i) * ∫⁻ π, ENNReal.ofReal ((fs i π - k π) ^ 2) ∂(p : Measure D)
        = ∫⁻ π, ENNReal.ofReal (ν i) * ENNReal.ofReal ((fs i π - k π) ^ 2) ∂(p : Measure D) := by
      intro i
      have hm : Measurable fun π => ENNReal.ofReal ((fs i π - k π) ^ 2) :=
        ENNReal.measurable_ofReal.comp (((hfs i).sub hk).pow_const 2)
      exact (lintegral_const_mul _ hm).symm
    rw [Finset.sum_congr rfl (fun i _ => hc i), ← lintegral_finsetSum]
    · congr 1
      funext π
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hν0 i) (sq_nonneg _))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (hν0 i)]
    · intro i _
      exact (ENNReal.measurable_ofReal.comp (((hfs i).sub hk).pow_const 2)).const_mul _
  rw [show (∑ i, ENNReal.ofReal (ν i) * ∫⁻ π, ENNReal.ofReal ((fs i π - ∑ j, ν j * fs j π) ^ 2)
      ∂(p : Measure D)) = _ from key _ hmg, key h hh]
  refine lintegral_mono fun π => ENNReal.ofReal_le_ofReal ?_
  rw [sq_identity ν hν1 (fun i => fs i π) (h π)]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma sq_top_of_sq_top {f0 f h : D → ℝ} {B : ℝ} (hf0m : Measurable f0) (hfm : Measurable f)
    (hhm : Measurable h) (hf0 : ∀ π, |f0 π| ≤ B) (hf : ∀ π, |f π| ≤ B)
    (p : ProbabilityMeasure D) (htop : sqError p f0 h = ⊤) : sqError p f h = ⊤ := by
  by_contra hne
  have hle : sqError p f0 h ≤ 2 * sqError p f h + ENNReal.ofReal (2 * (2 * B) ^ 2) := by
    unfold sqError
    calc ∫⁻ π, ENNReal.ofReal ((f0 π - h π) ^ 2) ∂(p : Measure D)
        ≤ ∫⁻ π, (ENNReal.ofReal (2 * (f π - h π) ^ 2) + ENNReal.ofReal (2 * (f0 π - f π) ^ 2))
            ∂(p : Measure D) := by
          refine lintegral_mono fun π => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [sq_nonneg (f π - h π - (f0 π - f π))]
      _ = ∫⁻ π, ENNReal.ofReal (2 * (f π - h π) ^ 2) ∂(p : Measure D) +
            ∫⁻ π, ENNReal.ofReal (2 * (f0 π - f π) ^ 2) ∂(p : Measure D) :=
          lintegral_add_left (ENNReal.measurable_ofReal.comp
            (((hfm.sub hhm).pow_const 2).const_mul 2)) _
      _ ≤ 2 * ∫⁻ π, ENNReal.ofReal ((f π - h π) ^ 2) ∂(p : Measure D) +
            ENNReal.ofReal (2 * (2 * B) ^ 2) := by
          gcongr
          · have hm : Measurable fun π => ENNReal.ofReal ((f π - h π) ^ 2) :=
              ENNReal.measurable_ofReal.comp ((hfm.sub hhm).pow_const 2)
            rw [← lintegral_const_mul _ hm]
            refine lintegral_mono fun π => ?_
            rw [ENNReal.ofReal_mul (by norm_num)]
            simp
          · calc ∫⁻ π, ENNReal.ofReal (2 * (f0 π - f π) ^ 2) ∂(p : Measure D)
                ≤ ∫⁻ _, ENNReal.ofReal (2 * (2 * B) ^ 2) ∂(p : Measure D) := by
                  refine lintegral_mono fun π => ENNReal.ofReal_le_ofReal ?_
                  have h1 := abs_le.1 (hf0 π)
                  have h2 := abs_le.1 (hf π)
                  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hf π)
                  nlinarith
              _ = _ := by simp
  rw [htop] at hle
  exact (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hne, ENNReal.ofReal_ne_top⟩)
    (top_le_iff.1 hle)

lemma toReal_mix {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b).toReal = t * a.toReal + (1 - t) * b.toReal := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]

end FoundationsRL.E2DStructured.C4aux

open FoundationsRL.E2DStructured FoundationsRL.E2DStructured.C4aux in
theorem solution {D : Type*} [MeasurableSpace D] (F : Set (D → ℝ))
    (hF : IsRewardClass F) (hne : F.Nonempty) (hfinF : F.Finite)
    (hbdd : ∀ f ∈ F, ∃ C : ℝ, ∀ π, |f π| ≤ C)
    (γ : ℝ) (hγ : 0 < γ) (fhat : D → ℝ) (hfhat : Measurable fhat) :
    dec γ F fhat ≤ decHull γ F := by
  classical
  obtain ⟨f0, hf0⟩ := hne
  obtain ⟨B, hB⟩ : ∃ B, ∀ f ∈ F, ∀ π, |f π| ≤ B := by
    let Cf : (D → ℝ) → ℝ := fun f => if h : f ∈ F then Classical.choose (hbdd f h) else 0
    obtain ⟨B, hB⟩ := (hfinF.image Cf).bddAbove
    refine ⟨B, fun f hf π => ?_⟩
    have h1 : |f π| ≤ Cf f := by
      simp only [Cf, dif_pos hf]; exact Classical.choose_spec (hbdd f hf) π
    exact h1.trans (hB ⟨f, hf, rfl⟩)
  have hdecHull : ∀ g ∈ convexHull ℝ F, dec γ F g ≤ decHull γ F := fun g hg =>
    le_iSup₂ (f := fun g (_ : g ∈ convexHull ℝ F) => dec γ F g) g hg
  rcases isEmpty_or_nonempty D with hD | hD
  · have hPM : IsEmpty (ProbabilityMeasure D) := ⟨fun p => by
      have h1 := (p : Measure D).eq_zero_of_isEmpty
      have h2 : (p : Measure D) Set.univ = 1 := measure_univ
      rw [h1] at h2; simp at h2⟩
    have htop : ∀ g, dec γ F g = ⊤ := fun g => by unfold dec; exact iInf_of_empty _
    rw [htop fhat, ← htop f0]
    exact hdecHull f0 (subset_convexHull ℝ F hf0)
  haveI : Nonempty (ProbabilityMeasure D) := ⟨⟨Measure.dirac hD.some, inferInstance⟩⟩
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  induction c using EReal.rec with
  | bot => exact absurd hc not_lt_bot
  | top => exact le_top
  | coe c =>
  by_cases hinf : ∃ p : ProbabilityMeasure D, sqError p f0 fhat = ⊤
  · obtain ⟨p, hp⟩ := hinf
    have hall : ∀ f ∈ F, sqError p f fhat = ⊤ := fun f hf =>
      sq_top_of_sq_top (hF f0 hf0).1 (hF f hf).1 hfhat (hB f0 hf0) (hB f hf) p hp
    have hbot : decGame γ F fhat p = ⊥ := by
      unfold decGame
      refine le_bot_iff.1 (iSup₂_le fun f hf => ?_)
      unfold decObjective
      rw [hall f hf, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hγ, EReal.sub_top]
    exact (iInf_le (fun p => decGame γ F fhat p) p).trans (hbot ▸ bot_le)
  push Not at hinf
  have hfin : ∀ p : ProbabilityMeasure D, ∀ f ∈ F, sqError p f fhat ≠ ⊤ := by
    intro p f hf htop
    exact hinf p (sq_top_of_sq_top (hF f hf).1 (hF f0 hf0).1 hfhat (hB f hf) (hB f0 hf0) p htop)
  have hgap : ∀ p : ProbabilityMeasure D, ∀ f ∈ F, expectedGap f p ≠ ⊤ := fun p f hf =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (expectedGap_le (hB f hf) p)
  haveI : Fintype F := hfinF.fintype
  let φ : F → ProbabilityMeasure D → ℝ := fun f p =>
    (expectedGap (f : D → ℝ) p).toReal - γ * (sqError p (f : D → ℝ) fhat).toReal
  have hmix : ∀ i x y (t : ℝ), 0 ≤ t → t ≤ 1 → φ i (mixPM t x y) ≤ t * φ i x + (1 - t) * φ i y := by
    intro i x y t h0 h1
    have e1 : expectedGap (i : D → ℝ) (mixPM t x y) =
        ENNReal.ofReal t * expectedGap (i : D → ℝ) x + ENNReal.ofReal (1 - t) * expectedGap (i : D → ℝ) y := by
      unfold expectedGap; rw [lintegral_mixPM, clampT_eq h0 h1]
    have e2 : sqError (mixPM t x y) (i : D → ℝ) fhat =
        ENNReal.ofReal t * sqError x (i : D → ℝ) fhat + ENNReal.ofReal (1 - t) * sqError y (i : D → ℝ) fhat := by
      unfold sqError; rw [lintegral_mixPM, clampT_eq h0 h1]
    simp only [φ]
    rw [e1, e2, toReal_mix (hgap x i i.2) (hgap y i i.2) h0 h1,
      toReal_mix (hfin x i i.2) (hfin y i i.2) h0 h1]
    nlinarith
  have hhyp : ∀ ν : F → ℝ, (∀ i, 0 ≤ ν i) → ∑ i, ν i = 1 → ∃ x, ∑ i, ν i * φ i x < c := by
    intro ν hν0 hν1
    set g : D → ℝ := fun π => ∑ j : F, ν j * (j : D → ℝ) π with hg_def
    have hgeq : g = ∑ j : F, ν j • (j : D → ℝ) := by
      funext π; simp [g, Finset.sum_apply]
    have hgmem : g ∈ convexHull ℝ F := by
      rw [hgeq]
      exact (convex_convexHull ℝ F).sum_mem (fun i _ => hν0 i) hν1
        (fun i _ => subset_convexHull ℝ F i.2)
    have hgB : ∀ π, |g π| ≤ B := by
      intro π
      calc |g π| ≤ ∑ j : F, |ν j * (j : D → ℝ) π| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : F, ν j * B := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hν0 j)]
          exact mul_le_mul_of_nonneg_left (hB j j.2 π) (hν0 j)
        _ = B := by rw [← Finset.sum_mul, hν1, one_mul]
    have hdec : dec γ F g < (c : EReal) := lt_of_le_of_lt (hdecHull g hgmem) hc
    obtain ⟨p, hp⟩ := iInf_lt_iff.1 hdec
    refine ⟨p, ?_⟩
    have hsqg : ∀ f ∈ F, sqError p f g ≠ ⊤ := fun f hf =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sqError_le (hB f hf) hgB p)
    have hle0 : decObjective γ f0 g p ≤ decGame γ F g p :=
      le_iSup₂ (f := fun f (_ : f ∈ F) => decObjective γ f g p) f0 hf0
    rw [decObjective_eq_real γ f0 g p (hgap p f0 hf0) (hsqg f0 hf0)] at hle0
    have hne_bot : decGame γ F g p ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle0
    have hne_top : decGame γ F g p ≠ ⊤ := ne_top_of_lt hp
    set m := (decGame γ F g p).toReal with hm_def
    have hm : decGame γ F g p = (m : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
    have hmc : m < c := by rw [hm] at hp; exact EReal.coe_lt_coe_iff.1 hp
    have hψ : ∀ i : F, (expectedGap (i : D → ℝ) p).toReal - γ * (sqError p (i : D → ℝ) g).toReal ≤ m := by
      intro i
      have := le_iSup₂ (f := fun f (_ : f ∈ F) => decObjective γ f g p) (i : D → ℝ) i.2
      change decObjective γ (i : D → ℝ) g p ≤ decGame γ F g p at this
      rw [decObjective_eq_real γ _ g p (hgap p i i.2) (hsqg i i.2), hm] at this
      exact EReal.coe_le_coe_iff.1 this
    have hvarE := variance_lintegral ν hν0 hν1 (fun j : F => (j : D → ℝ)) (fun j => (hF j j.2).1)
      fhat hfhat p
    have hvar : ∑ i : F, ν i * (sqError p (i : D → ℝ) g).toReal ≤
        ∑ i : F, ν i * (sqError p (i : D → ℝ) fhat).toReal := by
      have hR : (∑ i : F, ENNReal.ofReal (ν i) * sqError p (i : D → ℝ) fhat) ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin p i i.2)
      have := ENNReal.toReal_mono hR hvarE
      rw [ENNReal.toReal_sum (fun (i : F) _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin p i i.2)),
        ENNReal.toReal_sum (fun (i : F) _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hsqg i i.2))] at this
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hν0 _)] using this
    calc ∑ i : F, ν i * φ i p
        = ∑ i : F, ν i * (expectedGap (i : D → ℝ) p).toReal -
            γ * ∑ i : F, ν i * (sqError p (i : D → ℝ) fhat).toReal := by
          simp only [φ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ ∑ i : F, ν i * (expectedGap (i : D → ℝ) p).toReal -
            γ * ∑ i : F, ν i * (sqError p (i : D → ℝ) g).toReal := by
          have := mul_le_mul_of_nonneg_left hvar hγ.le
          linarith
      _ = ∑ i : F, ν i * ((expectedGap (i : D → ℝ) p).toReal -
            γ * (sqError p (i : D → ℝ) g).toReal) := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ ∑ i : F, ν i * m := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hψ i) (hν0 i)
      _ = m := by rw [← Finset.sum_mul, hν1, one_mul]
      _ < c := hmc
  obtain ⟨p, hp⟩ := finite_convex_alternative (ι := F) (X := ProbabilityMeasure D) mixPM φ hmix c hhyp
  have : decGame γ F fhat p ≤ (c : EReal) := by
    refine iSup₂_le fun f hf => ?_
    rw [decObjective_eq_real γ f fhat p (hgap p f hf) (hfin p f hf)]
    exact EReal.coe_le_coe_iff.2 (hp ⟨f, hf⟩).le
  exact (iInf_le (fun p => decGame γ F fhat p) p).trans this
