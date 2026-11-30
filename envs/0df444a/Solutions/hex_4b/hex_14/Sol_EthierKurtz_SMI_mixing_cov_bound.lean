-- Prove2me | solution 1 for EthierKurtz.SMI.mixing_cov_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:46:18.864681+00:00
-- url     : https://prove2.me/submissions/98ee46a0-29f8-46b4-8cda-e9007e6bb99d

import Mathlib
import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.MixingCovAux

section


set_option warn.classDefReducibility false in
/-- The past σ-algebra. -/
noncomputable def pastσ {Ω : Type*} (Y : ℤ → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ k : {k : ℤ // k ≤ 0}, MeasurableSpace.comap (Y k.val) inferInstance

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℤ → Ω → ℝ}

lemma condExp_ind_bounds (hG : pastσ Y ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, 0 ≤ P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω ∧
      P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω ≤ 1 := by
  have hint : Integrable (A.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1:ℝ)).indicator hA
  have h0 : 0 ≤ᵐ[P] P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] := by
    apply condExp_nonneg
    exact Eventually.of_forall (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have h1 : P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ≤ᵐ[P] P[(fun _ => (1 : ℝ)) | pastσ Y] := by
    apply condExp_mono hint (integrable_const _)
    exact Eventually.of_forall (fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
  rw [condExp_const hG] at h1
  filter_upwards [h0, h1] with ω a b using ⟨a, b⟩

lemma D_bound (hG : pastσ Y ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, ‖P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real A‖ ≤ 1 := by
  have h1 : P.real A ≤ 1 := measureReal_le_one
  have h0 : 0 ≤ P.real A := measureReal_nonneg
  filter_upwards [condExp_ind_bounds (P := P) hG hA] with ω h
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h.1, h.2]

omit [IsProbabilityMeasure P] in
lemma D_aesm (A : Set Ω) :
    AEStronglyMeasurable (fun ω => P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real A) P :=
  integrable_condExp.aestronglyMeasurable.sub (aestronglyMeasurable_const (b := P.real A))

lemma D_memLp (hG : pastσ Y ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) (q : ℝ≥0∞) :
    MemLp (fun ω => P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real A) q P :=
  MemLp.of_bound (D_aesm A) 1 (D_bound hG hA)

lemma eLpNorm_D_le_one (hG : pastσ Y ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) (q : ℝ≥0∞) :
    eLpNorm (fun ω => P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real A) q P ≤ 1 := by
  refine (eLpNorm_le_of_ae_bound (D_bound hG hA)).trans ?_
  simp

lemma eLpNorm_condExp_ind_le (hG : pastσ Y ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y]) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (P.real A ^ (1 / p)) := by
  have hb := condExp_ind_bounds (P := P) hG hA
  have hmem : MemLp (P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y]) (ENNReal.ofReal p) P := by
    refine MemLp.of_bound integrable_condExp.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with ω h
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2]
  have hp0 : (0:ℝ) < p := by linarith
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by simp; linarith) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  apply ENNReal.ofReal_le_ofReal
  rw [← one_div]
  apply Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) _ (by positivity)
  have hint : Integrable (A.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1:ℝ)).indicator hA
  calc ∫ ω, ‖P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω‖ ^ p ∂P
      ≤ ∫ ω, P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω ∂P := by
        apply integral_mono_ae
        · exact hmem.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top |>.congr
            (Eventually.of_forall (fun ω => by simp [ENNReal.toReal_ofReal hp0.le]))
        · exact integrable_condExp
        · filter_upwards [hb] with ω h
          rw [Real.norm_eq_abs, abs_of_nonneg h.1]
          rcases h.1.lt_or_eq with h0 | h0
          · simpa using Real.rpow_le_rpow_of_exponent_ge h0 h.2 hp
          · rw [← h0, Real.zero_rpow hp0.ne']
    _ = P.real A := by
        rw [integral_condExp hG]
        have := integral_indicator_one (μ := P) hA
        simpa [Pi.one_def] using this

lemma eLpNorm_D_le_two (hG : pastσ Y ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) {p : ℝ}
    (hp : 1 ≤ p) :
    (eLpNorm (fun ω => P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real A)
      (ENNReal.ofReal p) P).toReal ≤ 2 * P.real A ^ (1 / p) := by
  have hp0 : (0:ℝ) < p := by linarith
  have h0 : 0 ≤ P.real A := measureReal_nonneg
  have h1 : P.real A ≤ 1 := measureReal_le_one
  have hle : P.real A ≤ P.real A ^ (1 / p) := by
    rcases h0.lt_or_eq with h0' | h0'
    · simpa using Real.rpow_le_rpow_of_exponent_ge h0' h1 (show 1 / p ≤ 1 by
        rw [div_le_one hp0]; exact hp)
    · rw [← h0', Real.zero_rpow (by positivity)]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have hsub := eLpNorm_sub_le (p := ENNReal.ofReal p) (μ := P)
    (f := P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y]) (g := fun _ => P.real A)
    integrable_condExp.aestronglyMeasurable aestronglyMeasurable_const
    (by simpa using hp)
  refine (le_trans (le_of_eq rfl) hsub).trans ?_
  rw [eLpNorm_const _ (by simp; linarith) (NeZero.ne P)]
  simp only [measure_univ, ENNReal.one_rpow, mul_one]
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  · exact eLpNorm_condExp_ind_le hG hA hp
  · rw [Real.enorm_eq_ofReal h0]; exact ENNReal.ofReal_le_ofReal hle


omit [IsProbabilityMeasure P] in
lemma eLpNorm_toReal_eq {f : Ω → ℝ} {q : ℝ} (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) P) :
    (eLpNorm f (ENNReal.ofReal q) P).toReal = (∫ ω, ‖f ω‖ ^ q ∂P) ^ (1 / q) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simpa using hq) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (by positivity), one_div]

lemma cov_event (hG : pastσ Y ≤ mΩ) {r p : ℝ} (hrp : r.HolderConjugate p) {Z : Ω → ℝ}
    (hZ : Measurable[pastσ Y] Z) (hZm : MemLp Z (ENNReal.ofReal r) P)
    {A : Set Ω} (hA : MeasurableSet A) :
    |∫ ω, Z ω * A.indicator (fun _ => (1 : ℝ)) ω ∂P - (∫ ω, Z ω ∂P) * P.real A| ≤
      (eLpNorm Z (ENNReal.ofReal r) P).toReal *
        (eLpNorm (fun ω => P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real A)
          (ENNReal.ofReal p) P).toReal := by
  have hr1 : 1 < r := hrp.lt
  have hp0 : 0 < p := hrp.symm.pos
  have hZint : Integrable Z P := hZm.integrable (by simp; linarith)
  have hind : Integrable (A.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1:ℝ)).indicator hA
  have hZ1 : Integrable (Z * A.indicator (fun _ => (1 : ℝ))) P := by
    have := hZint.bdd_mul (f := A.indicator (fun _ => (1 : ℝ))) (c := 1)
      hind.aestronglyMeasurable (Eventually.of_forall (fun ω => by
        by_cases h : ω ∈ A <;> simp [h]))
    refine this.congr (Eventually.of_forall (fun ω => ?_))
    simp [mul_comm]
  have hb := condExp_ind_bounds (P := P) hG hA
  have hZc : Integrable (fun ω => Z ω * P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω) P := by
    have := hZint.bdd_mul (f := P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y]) (c := 1)
      integrable_condExp.aestronglyMeasurable (by
        filter_upwards [hb] with ω h
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2])
    refine this.congr (Eventually.of_forall (fun ω => ?_))
    simp [mul_comm]
  have key : ∫ ω, Z ω * A.indicator (fun _ => (1 : ℝ)) ω ∂P =
      ∫ ω, Z ω * P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω ∂P := by
    have h1 := integral_condExp hG (μ := P) (f := Z * A.indicator (fun _ => (1 : ℝ)))
    have h2 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := pastσ Y)
      hZ.stronglyMeasurable hZ1 hind
    rw [integral_congr_ae h2] at h1
    simpa using h1.symm
  have key2 : ∫ ω, Z ω * A.indicator (fun _ => (1 : ℝ)) ω ∂P - (∫ ω, Z ω ∂P) * P.real A =
      ∫ ω, Z ω * (P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real A) ∂P := by
    rw [key, ← integral_mul_const, ← integral_sub hZc (hZint.mul_const _)]
    congr 1; ext ω; ring
  rw [key2]
  have hD := D_memLp (P := P) hG hA (ENNReal.ofReal p)
  calc |∫ ω, Z ω * (P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real A) ∂P|
      ≤ ∫ ω, ‖Z ω‖ * ‖P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real A‖ ∂P := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        congr 1; ext ω; rw [norm_mul]
    _ ≤ _ := integral_mul_norm_le_Lp_mul_Lq hrp hZm hD
    _ = _ := by
        rw [eLpNorm_toReal_eq (by linarith) hZm, eLpNorm_toReal_eq hp0 hD]


end

section


lemma Iio_ind_eq (x c : ℝ) :
    IntegrableOn ((Iio x).indicator (fun _ => c)) (Ioi 0) ∧
    ∫ s in Ioi 0, (Iio x).indicator (fun _ => c) s = c * max x 0 := by
  have hfin : (volume.restrict (Ioi (0:ℝ))) (Iio x) < ∞ := by
    rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  constructor
  · exact (integrable_indicator_iff measurableSet_Iio).2 (integrableOn_const hfin.ne)
  · rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.Iio_inter_Ioi, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal', sub_zero, mul_comm]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma layer_cake {X W : Ω → ℝ} (hX : Measurable X) (hW : Measurable W)
    (hWX : Integrable (fun ω => W ω * max (X ω) 0) P) :
    IntegrableOn (fun s => ∫ ω, W ω * {ω | s < X ω}.indicator (fun _ => (1:ℝ)) ω ∂P) (Ioi 0) ∧
    ∫ s in Ioi 0, (∫ ω, W ω * {ω | s < X ω}.indicator (fun _ => (1:ℝ)) ω ∂P) =
      ∫ ω, W ω * max (X ω) 0 ∂P := by
  set F : Ω × ℝ → ℝ := fun z => W z.1 * {ω | z.2 < X ω}.indicator (fun _ => (1:ℝ)) z.1 with hF
  have hF' : F = {z : Ω × ℝ | z.2 < X z.1}.indicator (fun z => W z.1) := by
    ext z; simp [hF, Set.indicator_apply]
  have hFm : Measurable F := by
    rw [hF']
    exact (hW.comp measurable_fst).indicator
      (measurableSet_lt measurable_snd (hX.comp measurable_fst))
  have hsec : ∀ ω, (fun s => F (ω, s)) = (Iio (X ω)).indicator (fun _ => W ω) := by
    intro ω; ext s; simp [hF, Set.indicator_apply]
  have hsecn : ∀ ω, (fun s => ‖F (ω, s)‖) = (Iio (X ω)).indicator (fun _ => ‖W ω‖) := by
    intro ω; ext s; simp [hF, Set.indicator_apply]; split_ifs <;> simp
  have hFint : Integrable F (P.prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall (fun ω => ?_)
      rw [hsec ω]; exact (Iio_ind_eq (X ω) (W ω)).1
    · have : (fun ω => ∫ s in Ioi 0, ‖F (ω, s)‖) = fun ω => ‖W ω * max (X ω) 0‖ := by
        ext ω
        rw [show (fun s => ‖F (ω, s)‖) = _ from hsecn ω, (Iio_ind_eq _ _).2, norm_mul,
          Real.norm_of_nonneg (le_max_right _ _)]
      rw [this]; exact hWX.norm
  constructor
  · exact hFint.integral_prod_right
  · have := integral_integral_swap (f := fun ω s => F (ω, s)) hFint
    rw [← this]
    congr 1; ext ω
    rw [show (fun s => F (ω, s)) = _ from hsec ω] at *
    exact (Iio_ind_eq (X ω) (W ω)).2


end

section


lemma integral_bound {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) {U u φ δ : ℝ} (hU : 0 ≤ U)
    (hu : 0 ≤ u) (hφ : 0 ≤ φ) (hδ : 0 < δ) (h1 : ∀ s > 0, |g s| ≤ U * φ)
    (h2 : ∀ s > 0, |g s| ≤ U * (2 * (u / s) ^ (1 + δ))) :
    |∫ s in Ioi 0, g s| ≤ 2 * (1 + 1 / δ) * U * u * φ ^ (δ / (1 + δ)) := by
  have hRHS : 0 ≤ 2 * (1 + 1 / δ) * U * u * φ ^ (δ / (1 + δ)) := by positivity
  rcases hφ.lt_or_eq with hφ0 | hφ0
  swap
  · rw [setIntegral_eq_zero_of_forall_eq_zero (fun s hs => by
      have := h1 s hs; rw [← hφ0, mul_zero] at this; exact abs_nonpos_iff.mp this)]
    simpa using hRHS
  rcases hu.lt_or_eq with hu0 | hu0
  swap
  · rw [setIntegral_eq_zero_of_forall_eq_zero (fun s hs => by
      have := h2 s hs
      rw [← hu0, zero_div, Real.zero_rpow (by linarith), mul_zero, mul_zero] at this
      exact abs_nonpos_iff.mp this)]
    simpa using hRHS
  set t := φ ^ (1 / (1 + δ)) with ht
  have ht0 : 0 < t := by positivity
  have hφt : φ = t ^ (1 + δ) := by
    rw [ht, ← Real.rpow_mul hφ]; field_simp; simp
  have htδ : φ ^ (δ / (1 + δ)) = t ^ δ := by
    rw [ht, ← Real.rpow_mul hφ]; congr 1; field_simp
  set s0 := u / t with hs0
  have hs00 : 0 < s0 := by positivity
  have hsplit : ∫ s in Ioi 0, g s = (∫ s in Ioc 0 s0, g s) + ∫ s in Ioi s0, g s := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi hs00.le)),
      Ioc_union_Ioi_eq_Ioi hs00.le]
  have hA : |∫ s in Ioc 0 s0, g s| ≤ U * φ * s0 := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 s0) (f := g)
      (C := U * φ) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      (fun s hs => by rw [Real.norm_eq_abs]; exact h1 s hs.1)
    rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hs00.le, sub_zero] at this
    exact this
  have hint2 : IntegrableOn (fun s : ℝ => 2 * U * u ^ (1 + δ) * s ^ (-(1 + δ))) (Ioi s0) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hs00).const_mul _
  have hB : |∫ s in Ioi s0, g s| ≤ 2 * U * u ^ (1 + δ) * (s0 ^ (-δ) / δ) := by
    have := norm_integral_le_of_norm_le hint2 (by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun s hs => ?_))
      have hs : (0:ℝ) < s := hs00.trans hs
      rw [Real.norm_eq_abs]
      refine (h2 s hs).trans (le_of_eq ?_)
      rw [Real.div_rpow hu hs.le, Real.rpow_neg hs.le]; ring)
    rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs00] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [show -(1 + δ) + 1 = -δ by ring]; field_simp
  have e1 : φ * s0 = u * t ^ δ := by
    rw [hφt, hs0, Real.rpow_add ht0, Real.rpow_one]; field_simp
  have e2 : u ^ (1 + δ) * s0 ^ (-δ) = u * t ^ δ := by
    rw [hs0, Real.div_rpow hu ht0.le, Real.rpow_neg ht0.le, Real.rpow_neg hu, Real.rpow_add hu0,
      Real.rpow_one]
    have : u ^ δ > 0 := by positivity
    have : t ^ δ > 0 := by positivity
    field_simp
  rw [hsplit, htδ]
  calc |(∫ s in Ioc 0 s0, g s) + ∫ s in Ioi s0, g s|
      ≤ |∫ s in Ioc 0 s0, g s| + |∫ s in Ioi s0, g s| := abs_add_le _ _
    _ ≤ U * φ * s0 + 2 * U * u ^ (1 + δ) * (s0 ^ (-δ) / δ) := add_le_add hA hB
    _ = U * (u * t ^ δ) * (1 + 2 / δ) := by
        have : 2 * U * u ^ (1 + δ) * (s0 ^ (-δ) / δ) = 2 * U * (u ^ (1 + δ) * s0 ^ (-δ)) / δ := by
          ring
        rw [mul_assoc U φ s0, e1, this, e2]; ring
    _ ≤ 2 * (1 + 1 / δ) * U * u * t ^ δ := by
        have : 0 ≤ U * (u * t ^ δ) := by positivity
        have : 1 + 2 / δ ≤ 2 * (1 + 1 / δ) := by
          have : 0 < 1 / δ := by positivity
          rw [show 2 / δ = 2 * (1 / δ) by ring]; linarith
        nlinarith


end

section
open EthierKurtz

set_option warn.classDefReducibility false in
/-- The future σ-algebra. -/
noncomputable def futureσ {Ω : Type*} (Y : ℤ → Ω → ℝ) (l : ℕ) : MeasurableSpace Ω :=
  ⨆ k : {k : ℤ // (l : ℤ) ≤ k}, MeasurableSpace.comap (Y k.val) inferInstance

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℤ → Ω → ℝ}

lemma pastσ_le (hY : ∀ k, Measurable (Y k)) : pastσ Y ≤ mΩ :=
  iSup_le fun k => (hY k.val).comap_le

lemma futureσ_le (hY : ∀ k, Measurable (Y k)) (l : ℕ) : futureσ Y l ≤ mΩ :=
  iSup_le fun k => (hY k.val).comap_le

omit [IsProbabilityMeasure P] in
lemma eLpNorm_D_le_phi {p : ℝ} {l : ℕ} {A : Set Ω} (hA : MeasurableSet[futureσ Y l] A) :
    eLpNorm (fun ω => P[A.indicator (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real A)
      (ENNReal.ofReal p) P ≤ stationaryLpMixing P Y p l := by
  unfold stationaryLpMixing
  exact le_iSup (fun B : {B : Set Ω // MeasurableSet[futureσ Y l] B} =>
    eLpNorm (fun ω => P[B.val.indicator (fun _ => (1:ℝ)) | pastσ Y] ω - (P B.val).toReal)
      (ENNReal.ofReal p) P) ⟨A, hA⟩

lemma phi_le_one (hY : ∀ k, Measurable (Y k)) (p : ℝ) (l : ℕ) :
    stationaryLpMixing P Y p l ≤ 1 := by
  unfold stationaryLpMixing
  exact iSup_le fun B => eLpNorm_D_le_one (P := P) (pastσ_le hY) (futureσ_le hY l B.val B.2) _

end

section
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℤ → Ω → ℝ}

lemma holder_r_p {δ : ℝ} (hδ : 0 < δ) : (2 + δ).HolderConjugate ((2 + δ) / (1 + δ)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith, ?_⟩
  have h1 : (2 + δ) ≠ 0 := by positivity
  have h2 : (1 + δ) ≠ 0 := by positivity
  rw [inv_div]; field_simp; ring

lemma markov_tail {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hXm : MemLp X (ENNReal.ofReal r) P)
    {s : ℝ} (hs : 0 < s) :
    P.real {ω | s < X ω} ≤ ((eLpNorm X (ENNReal.ofReal r) P).toReal / s) ^ r := by
  set u := (eLpNorm X (ENNReal.ofReal r) P).toReal with hu
  have hint : Integrable (fun ω => ‖X ω‖ ^ r) P := by
    have := hXm.integrable_norm_rpow (by simpa using hr) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hr.le] using this
  have hur : u ^ r = ∫ ω, ‖X ω‖ ^ r ∂P := by
    rw [hu, eLpNorm_toReal_eq hr hXm, one_div,
      Real.rpow_inv_rpow (integral_nonneg (fun _ => by positivity)) hr.ne']
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall (fun ω => by positivity)) hint (s ^ r)
  have hsub : P.real {ω | s < X ω} ≤ P.real {ω | s ^ r ≤ ‖X ω‖ ^ r} := by
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    apply Real.rpow_le_rpow hs.le _ hr.le
    rw [Real.norm_eq_abs]; exact (hω.le).trans (le_abs_self _)
  have hsr : 0 < s ^ r := by positivity
  rw [Real.div_rpow (by positivity) hs.le, hur, le_div_iff₀ hsr]
  nlinarith

end

section
open EthierKurtz

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℤ → Ω → ℝ}

lemma half_bound (hY : ∀ k, Measurable (Y k)) {δ : ℝ} (hδ : 0 < δ) {l : ℕ} {Z : Ω → ℝ}
    (hZ : Measurable[pastσ Y] Z) (hZm : MemLp Z (ENNReal.ofReal (2 + δ)) P)
    {X : Ω → ℝ} (hXF : Measurable[futureσ Y l] X) (hXm : MemLp X (ENNReal.ofReal (2 + δ)) P) :
    |∫ ω, Z ω * max (X ω) 0 ∂P - (∫ ω, Z ω ∂P) * ∫ ω, max (X ω) 0 ∂P| ≤
      2 * (1 + 1 / δ) * (eLpNorm Z (ENNReal.ofReal (2 + δ)) P).toReal *
        (eLpNorm X (ENNReal.ofReal (2 + δ)) P).toReal *
        ((stationaryLpMixing P Y ((2 + δ) / (1 + δ)) l).toReal) ^ (δ / (1 + δ)) := by
  have hG := pastσ_le (mΩ := mΩ) hY
  have hF := futureσ_le (mΩ := mΩ) hY l
  have hX : Measurable X := hXF.mono hF le_rfl
  have hZmeas : Measurable Z := hZ.mono hG le_rfl
  set r : ℝ := 2 + δ with hr
  set p : ℝ := (2 + δ) / (1 + δ) with hp
  have hrp : r.HolderConjugate p := holder_r_p hδ
  have hr0 : 0 < r := by rw [hr]; linarith
  have hp1 : 1 ≤ p := by
    rw [hp, le_div_iff₀ (by linarith)]; linarith
  set φ := stationaryLpMixing P Y p l with hφ
  have hφtop : φ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (phi_le_one hY p l)
  set U := (eLpNorm Z (ENNReal.ofReal r) P).toReal
  set u := (eLpNorm X (ENNReal.ofReal r) P).toReal
  -- integrability
  have h2r : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hXpm : MemLp (fun ω => max (X ω) 0) (ENNReal.ofReal r) P :=
    hXm.mono (hX.max measurable_const).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        simp only [Real.norm_eq_abs]
        rcases le_total (X ω) 0 with h | h
        · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
        · rw [max_eq_left h]))
  have hZX : Integrable (fun ω => Z ω * max (X ω) 0) P :=
    (hZm.mono_exponent h2r).integrable_mul (hXpm.mono_exponent h2r)
  have h1X : Integrable (fun ω => (fun _ => (1:ℝ)) ω * max (X ω) 0) P := by
    simpa using hXpm.integrable (by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      exact ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨hIZ, hEZ⟩ := layer_cake (P := P) hX hZmeas hZX
  obtain ⟨hI1, hE1⟩ := layer_cake (P := P) hX measurable_const h1X
  have hP1 : ∀ s : ℝ, ∫ ω, (fun _ => (1:ℝ)) ω * {ω | s < X ω}.indicator (fun _ => (1:ℝ)) ω ∂P
      = P.real {ω | s < X ω} := by
    intro s
    simp [integral_indicator (measurableSet_lt measurable_const hX)]
  simp only [hP1] at hI1 hE1
  set g : ℝ → ℝ := fun s => ∫ ω, Z ω * {ω | s < X ω}.indicator (fun _ => (1:ℝ)) ω ∂P -
    (∫ ω, Z ω ∂P) * P.real {ω | s < X ω} with hg
  have hgI : IntegrableOn g (Ioi 0) := hIZ.sub (hI1.const_mul _)
  have hgE : ∫ s in Ioi 0, g s =
      ∫ ω, Z ω * max (X ω) 0 ∂P - (∫ ω, Z ω ∂P) * ∫ ω, max (X ω) 0 ∂P := by
    rw [hg, integral_sub hIZ (hI1.const_mul _), integral_const_mul, hEZ, hE1]
    simp
  rw [← hgE]
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  have hev : ∀ s > (0:ℝ), |g s| ≤ U * (eLpNorm (fun ω => P[{ω | s < X ω}.indicator
      (fun _ => (1 : ℝ)) | pastσ Y] ω - P.real {ω | s < X ω}) (ENNReal.ofReal p) P).toReal :=
    fun s _ => cov_event hG hrp hZ hZm (measurableSet_lt measurable_const hX)
  have hfut : ∀ s : ℝ, MeasurableSet[futureσ Y l] {ω | s < X ω} :=
    fun s => measurableSet_lt measurable_const hXF
  have hpow : r * (1 / p) = 1 + δ := by
    rw [hr, hp]; field_simp
  have hrδ : δ / (1 + δ) = δ / (1 + δ) := rfl
  have := integral_bound hgI hU0 ENNReal.toReal_nonneg ENNReal.toReal_nonneg hδ
    (U := U) (u := u) (φ := φ.toReal)
    (fun s hs => (hev s hs).trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hφtop (eLpNorm_D_le_phi (hfut s))) hU0))
    (fun s hs => (hev s hs).trans (mul_le_mul_of_nonneg_left (by
      refine (eLpNorm_D_le_two hG (measurableSet_lt measurable_const hX) hp1).trans ?_
      gcongr
      refine (Real.rpow_le_rpow measureReal_nonneg (markov_tail hr0 hXm hs)
        (by positivity)).trans (le_of_eq ?_)
      rw [← Real.rpow_mul (by positivity), hpow]) hU0))
  exact this

end

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma posPart_integrable {δ : ℝ} (hδ : 0 < δ) {Z X : Ω → ℝ} (hX : Measurable X)
    (hZm : MemLp Z (ENNReal.ofReal (2 + δ)) P) (hXm : MemLp X (ENNReal.ofReal (2 + δ)) P) :
    Integrable (fun ω => Z ω * max (X ω) 0) P ∧ Integrable (fun ω => max (X ω) 0) P := by
  have h2r : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hXpm : MemLp (fun ω => max (X ω) 0) (ENNReal.ofReal (2 + δ)) P :=
    hXm.mono (hX.max measurable_const).aestronglyMeasurable
      (Eventually.of_forall (fun ω => by
        simp only [Real.norm_eq_abs]
        rcases le_total (X ω) 0 with h | h
        · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
        · rw [max_eq_left h]))
  refine ⟨(hZm.mono_exponent h2r).integrable_mul (hXpm.mono_exponent h2r), ?_⟩
  exact hXpm.integrable (by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      exact ENNReal.ofReal_le_ofReal (by linarith))

end

end EthierKurtz.SMI.MixingCovAux

open EthierKurtz EthierKurtz.SMI.MixingCovAux in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℤ → Ω → ℝ) (hY : ∀ k, Measurable (Y k)) (δ : ℝ) (hδ : 0 < δ) (l : ℕ)
    (hYl : MemLp (Y l) (ENNReal.ofReal (2 + δ)) P) (Z : Ω → ℝ)
    (hZ : Measurable[⨆ k : {k : ℤ // k ≤ 0}, MeasurableSpace.comap (Y k.val) inferInstance] Z)
    (hZm : MemLp Z (ENNReal.ofReal (2 + δ)) P) :
    |∫ ω, Z ω * Y l ω ∂P - (∫ ω, Z ω ∂P) * ∫ ω, Y l ω ∂P| ≤
      4 * (1 + 1 / δ) * (eLpNorm Z (ENNReal.ofReal (2 + δ)) P).toReal *
        (eLpNorm (Y l) (ENNReal.ofReal (2 + δ)) P).toReal *
        ((stationaryLpMixing P Y ((2 + δ) / (1 + δ)) l).toReal) ^ (δ / (1 + δ)) := by
  have hYF : Measurable[futureσ Y l] (Y l) :=
    (comap_measurable (Y l)).mono
      (le_iSup (fun k : {k : ℤ // (l : ℤ) ≤ k} => MeasurableSpace.comap (Y k.val) inferInstance)
        ⟨(l : ℤ), le_rfl⟩) le_rfl
  have hnegF : Measurable[futureσ Y l] (fun ω => -Y l ω) := hYF.neg
  have hnegm : MemLp (fun ω => -Y l ω) (ENNReal.ofReal (2 + δ)) P := hYl.neg
  have h1 := half_bound hY hδ hZ hZm hYF hYl
  have h2 := half_bound hY hδ hZ hZm hnegF hnegm
  rw [show (fun ω => -Y l ω) = -Y l from rfl, eLpNorm_neg] at h2
  obtain ⟨i1, j1⟩ := posPart_integrable hδ (hY l) hZm hYl
  obtain ⟨i2, j2⟩ := posPart_integrable (X := fun ω => -Y l ω) hδ (hY l).neg hZm hnegm
  have hdec : ∀ x : ℝ, x = max x 0 - max (-x) 0 := by
    intro x; rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have eZY : ∫ ω, Z ω * Y l ω ∂P =
      ∫ ω, Z ω * max (Y l ω) 0 ∂P - ∫ ω, Z ω * max (-Y l ω) 0 ∂P := by
    rw [← integral_sub i1 i2]; congr 1; ext ω
    conv_lhs => rw [hdec (Y l ω)]
    ring
  have eY : ∫ ω, Y l ω ∂P = ∫ ω, max (Y l ω) 0 ∂P - ∫ ω, max (-Y l ω) 0 ∂P := by
    rw [← integral_sub j1 j2]; congr 1; ext ω
    exact hdec (Y l ω)
  rw [eZY, eY]
  calc _ = |(∫ ω, Z ω * max (Y l ω) 0 ∂P - (∫ ω, Z ω ∂P) * ∫ ω, max (Y l ω) 0 ∂P) -
        (∫ ω, Z ω * max (-Y l ω) 0 ∂P - (∫ ω, Z ω ∂P) * ∫ ω, max (-Y l ω) 0 ∂P)| := by
        congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring
