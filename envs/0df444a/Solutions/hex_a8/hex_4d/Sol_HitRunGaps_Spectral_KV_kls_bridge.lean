-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.kls_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:05.446805+00:00
-- url     : https://prove2.me/submissions/72e7b39d-a269-4784-a5d7-28890184cf6d

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert
import Theorems.hex_c4.hex_e9.Thm_FunctionalInequalities_KLS_kls_readable
import Theorems.hex_aa.hex_e8.Thm_FunctionalInequalities_Energy_LocalSlope_apply_eq_norm_gradient_readable
import Theorems.hex_a9.hex_72.Thm_brunn_minkowski_euclideanSpace
import Theorems.hex_e5.hex_54.Thm_HitRunGaps_Spectral_KV_mollify_weakDeriv
import Theorems.hex_d1.hex_89.Thm_MeasureTheory_tendsto_eLpNorm_sub_normed_convolution

open MeasureTheory ProbabilityTheory Filter
open scoped Pointwise Topology Convolution
open FunctionalInequalities HitRunGaps.Spectral

namespace KVAux_kls

lemma norm_gradient_eq {n : ℕ} (F : Space n → ℝ) (x : Space n) :
    ‖gradient F x‖ = ‖fderiv ℝ F x‖ := by
  unfold gradient; exact LinearIsometryEquiv.norm_map _ _

lemma slope_comp_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y] (ι : X → Y)
    (hι : Isometry ι) (F : Y → ℝ) (x : X) :
    Energy.LocalSlope.apply (F ∘ ι) x ≤ Energy.LocalSlope.apply F (ι x) := by
  unfold Energy.LocalSlope.apply
  refine iInf₂_mono fun r hr => ?_
  refine iSup₂_le fun y hy => ?_
  have h : dist (ι y) (ι x) = dist y x := hι.dist_eq y x
  refine le_iSup₂_of_le (ι y) (by rw [h]; exact hy) ?_
  rw [Function.comp_apply, Function.comp_apply, h]

lemma holds_of_lt {n : ℕ} (μ : ProbabilityMeasure (Space n)) (a : ENNReal)
    (h : Poincare.LocalSlope.Intrinsic.constant μ ≤ a) (D : NNReal) (hD : a < D) :
    Poincare.LocalSlope.Holds (Probability.intrinsicMeasure μ) D := by
  have h' : Poincare.LocalSlope.Intrinsic.constant μ < D := h.trans_lt hD
  unfold Poincare.LocalSlope.Intrinsic.constant at h'
  obtain ⟨⟨C, hC⟩, hCD⟩ := iInf_lt_iff.mp h'
  intro f hf
  calc evariance f _ ≤ (C : ENNReal) * _ := hC f hf
    _ ≤ (D : ENNReal) * _ := mul_le_mul_left (le_of_lt hCD) _

theorem transfer {n : ℕ} (μ : ProbabilityMeasure (Space n)) (D : NNReal)
    (hD : Poincare.LocalSlope.Holds (Probability.intrinsicMeasure μ) D)
    (F : Space n → ℝ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    evariance F (μ : Measure (Space n)) ≤
      (D : ENNReal) * ∫⁻ x, ENNReal.ofReal ‖gradient F x‖ ^ 2 ∂(μ : Measure (Space n)) := by
  set ν := Probability.intrinsicMeasure μ
  set ι := Probability.reconstruct μ
  have hmp := Probability.measurePreserving_reconstruct μ
  have hFcont : Continuous F := hF.continuous
  have hdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hfd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  obtain ⟨M, hM⟩ := hfd.bounded_above_of_compact_support (hFc.fderiv ℝ)
  obtain ⟨B, hB⟩ := hFcont.bounded_above_of_compact_support hFc
  have hι : Isometry ι := ι.isometry
  have hslope : ∀ v, Energy.LocalSlope.apply (F ∘ ι) v ≤ ENNReal.ofReal ‖gradient F (ι v)‖ :=
    fun v => (slope_comp_isometry ι hι F v).trans
      (le_of_eq (Energy.LocalSlope.apply_eq_norm_gradient_readable F (ι v) (hdiff _)))
  have hgeq : (fun x => ENNReal.ofReal ‖gradient F x‖ ^ 2) =
      fun x => ENNReal.ofReal ‖fderiv ℝ F x‖ ^ 2 := by
    funext x; rw [norm_gradient_eq]
  have hgm : Measurable (fun x => ENNReal.ofReal ‖gradient F x‖ ^ 2) := by
    rw [hgeq]; exact (hfd.norm.measurable.ennreal_ofReal).pow_const 2
  have hen : Energy.LocalSlope.energy ν (F ∘ ι) ≤
      ∫⁻ x, ENNReal.ofReal ‖gradient F x‖ ^ 2 ∂(μ : Measure (Space n)) := by
    unfold Energy.LocalSlope.energy
    calc ∫⁻ v, Energy.LocalSlope.apply (F ∘ ι) v ^ 2 ∂(ν : Measure _)
        ≤ ∫⁻ v, ENNReal.ofReal ‖gradient F (ι v)‖ ^ 2 ∂(ν : Measure _) :=
          lintegral_mono fun v => pow_le_pow_left' (hslope v) 2
      _ = _ := hmp.lintegral_comp hgm
  have hfin : ∫⁻ x, ENNReal.ofReal ‖gradient F x‖ ^ 2 ∂(μ : Measure (Space n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal M ^ 2 ∂(μ : Measure (Space n))) ?_ ?_
    · rw [lintegral_const]; simp
    · refine lintegral_mono fun x => pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 2
      rw [norm_gradient_eq]; exact hM x
  have hadm : Energy.LocalSlope.Admissible ν (F ∘ ι) :=
    { locallyLipschitz := hF.locallyLipschitz.comp ι.lipschitz.locallyLipschitz
      memLp_two := MemLp.of_bound (hFcont.comp ι.continuous).aestronglyMeasurable B
        (ae_of_all _ fun v => hB (ι v))
      finite_energy := ne_top_of_le_ne_top hfin hen }
  have hint : ∫ v, (F ∘ ι) v ∂(ν : Measure _) = ∫ x, F x ∂(μ : Measure (Space n)) := by
    have := integral_map (μ := (ν : Measure _)) hmp.measurable.aemeasurable
      hFcont.aestronglyMeasurable (f := F)
    rw [hmp.map_eq] at this
    exact this.symm
  have hvar : evariance (F ∘ ι) (ν : Measure _) = evariance F (μ : Measure (Space n)) := by
    unfold evariance
    rw [hint]
    exact hmp.lintegral_comp (f := fun x => ‖F x - ∫ x, F x ∂(μ : Measure (Space n))‖ₑ ^ 2)
      ((hFcont.sub continuous_const).measurable.enorm.pow_const 2)
  rw [← hvar]
  exact (hD _ hadm).trans (by gcongr)

lemma meas_comb {n : ℕ} (K0 K1 K : Set (Space n)) (h0 : IsCompact K0) (h1 : IsCompact K1)
    (hK : IsOpen K) (t s : ℝ) : MeasurableSet (t • (K0 ∩ K) + s • (K1 ∩ K)) := by
  have hσ : IsSigmaCompact K := by
    rw [isSigmaCompact_iff_sigmaCompactSpace]
    have := hK.locallyCompactSpace
    infer_instance
  obtain ⟨C, hC, hCU⟩ := hσ
  rw [← hCU]
  simp only [Set.inter_iUnion, Set.smul_set_iUnion, Set.iUnion_add, Set.add_iUnion]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  exact (((h0.inter_right (hC j).isClosed).smul t).add
    ((h1.inter_right (hC i).isClosed).smul s)).isClosed.measurableSet

lemma bm_core {d : ℕ} (A B : Set (Space (d+1))) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hS : MeasurableSet (t • A + (1-t) • B))
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) :
    volume A ^ t * volume B ^ (1-t) ≤ volume (t • A + (1-t) • B) := by
  rcases A.eq_empty_or_nonempty with rfl | hAn
  · simp [ENNReal.zero_rpow_of_pos ht0]
  rcases B.eq_empty_or_nonempty with rfl | hBn
  · simp [ENNReal.zero_rpow_of_pos (sub_pos.2 ht1)]
  by_cases hSf : volume (t • A + (1-t) • B) = ⊤
  · rw [hSf]; exact le_top
  have ht1' : (1 - t) ≠ 0 := by linarith
  have bm := brunn_minkowski_euclideanSpace (hAn.smul_set (a := t))
    (hA.const_smul_of_ne_zero ht0.ne') (hBn.smul_set (a := 1 - t))
    (hB.const_smul_of_ne_zero ht1') hS
  rw [Measure.addHaar_smul, Measure.addHaar_smul, finrank_euclideanSpace_fin] at bm
  set p : ℝ := ((d:ℝ)+1)⁻¹ with hp
  have hp0 : 0 ≤ p := by positivity
  have hpn : p = (((d+1 : ℕ) : ℝ))⁻¹ := by push_cast; rfl
  set a := (volume A).toReal with ha_def
  set b := (volume B).toReal with hb_def
  set z := (volume (t • A + (1-t) • B)).toReal with hz_def
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  have ha : volume A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAf).symm
  have hb : volume B = ENNReal.ofReal b := (ENNReal.ofReal_toReal hBf).symm
  have hz : volume (t • A + (1-t) • B) = ENNReal.ofReal z := (ENNReal.ofReal_toReal hSf).symm
  rw [ha, hb, hz] at bm ⊢
  have ht1p : 0 ≤ 1 - t := by linarith
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
    ENNReal.ofReal_rpow_of_nonneg hz0 hp0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at bm
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) ha0, Real.mul_rpow (by positivity) hb0, hpn,
    Real.pow_rpow_inv_natCast ht0.le (by omega), Real.pow_rpow_inv_natCast ht1p (by omega)] at bm
  rw [← hpn] at bm
  have amgm := Real.geom_mean_le_arith_mean2_weighted ht0.le ht1p (Real.rpow_nonneg ha0 p)
    (Real.rpow_nonneg hb0 p) (by ring)
  have key : (a ^ p) ^ t * (b ^ p) ^ (1 - t) ≤ z ^ p := amgm.trans bm
  have key2 := pow_le_pow_left₀ (by positivity) key (d+1)
  rw [mul_pow, ← Real.rpow_mul ha0, ← Real.rpow_mul hb0, ← Real.rpow_mul_natCast ha0,
    ← Real.rpow_mul_natCast hb0, hpn, Real.rpow_inv_natCast_pow hz0 (by omega)] at key2
  have e1 : ((((d + 1 : ℕ) : ℝ))⁻¹ * t * ((d + 1 : ℕ) : ℝ)) = t := by
    field_simp
  have e2 : ((((d + 1 : ℕ) : ℝ))⁻¹ * (1 - t) * ((d + 1 : ℕ) : ℝ)) = 1 - t := by
    field_simp
  rw [e1, e2] at key2
  rw [ENNReal.ofReal_rpow_of_nonneg ha0 ht0.le, ENNReal.ofReal_rpow_of_nonneg hb0 ht1p,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key2


lemma logConcave_uniform {d : ℕ} (K : Set (Space (d+1))) (hopen : IsOpen K) (hconv : Convex ℝ K)
    (hfin : volume K ≠ ⊤) [hP : IsProbabilityMeasure (uniform K)] :
    KLS.LogConcave (⟨uniform K, hP⟩ : ProbabilityMeasure (Space (d+1))) := by
  intro K0 K1 hK0 hK1 t ht0 ht1
  have hKm : MeasurableSet K := hopen.measurableSet
  change uniform K K0 ^ t * uniform K K1 ^ (1 - t) ≤ uniform K _
  simp only [uniform, Measure.smul_apply, Measure.restrict_apply' hKm, smul_eq_mul]
  set Z := {z | ∃ x ∈ K0, ∃ y ∈ K1, z = t • x + (1 - t) • y}
  have hsub : t • (K0 ∩ K) + (1 - t) • (K1 ∩ K) ⊆ Z ∩ K := by
    rintro _ ⟨_, ⟨x, ⟨hx0, hxK⟩, rfl⟩, _, ⟨y, ⟨hy1, hyK⟩, rfl⟩, rfl⟩
    exact ⟨⟨x, hx0, y, hy1, rfl⟩, hconv hxK hyK ht0.le (by linarith) (by ring)⟩
  have core := bm_core (K0 ∩ K) (K1 ∩ K) t ht0 ht1 (hK0.isClosed.measurableSet.inter hKm)
    (hK1.isClosed.measurableSet.inter hKm) (meas_comb K0 K1 K hK0 hK1 hopen t (1 - t))
    (ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_right))
    (ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_right))
  have h0 : volume K ≠ 0 := by
    intro h; have := hP.measure_univ; simp [uniform, h] at this
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  calc (volume K)⁻¹ ^ t * volume (K0 ∩ K) ^ t * ((volume K)⁻¹ ^ (1 - t) * volume (K1 ∩ K) ^ (1 - t))
      = ((volume K)⁻¹ ^ t * (volume K)⁻¹ ^ (1 - t)) *
          (volume (K0 ∩ K) ^ t * volume (K1 ∩ K) ^ (1 - t)) := by ring
    _ = (volume K)⁻¹ * (volume (K0 ∩ K) ^ t * volume (K1 ∩ K) ^ (1 - t)) := by
        rw [← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.2 hfin) (ENNReal.inv_ne_top.2 h0),
          add_sub_cancel, ENNReal.rpow_one]
    _ ≤ (volume K)⁻¹ * volume (Z ∩ K) := by
        gcongr; exact core.trans (measure_mono hsub)

lemma memLp_id_uniform {n : ℕ} (K : Set (Space n)) (hKm : MeasurableSet K)
    (hbdd : Bornology.IsBounded K) [IsProbabilityMeasure (uniform K)] :
    MemLp id 2 (uniform K) := by
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  refine MemLp.of_bound aestronglyMeasurable_id R ?_
  have : ∀ᵐ x ∂(volume.restrict K), x ∈ K := ae_restrict_mem hKm
  have h2 : ∀ᵐ x ∂(uniform K), x ∈ K := by
    unfold uniform; exact Measure.ae_smul_measure this _
  filter_upwards [h2] with x hx using hR x hx

lemma intOn_cont {n : ℕ} (K : Set (Space n)) (hbdd : Bornology.IsBounded K)
    (g : Space n → ℝ) (hg : Continuous g) : IntegrableOn g K :=
  (hg.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

theorem smooth_kls (C0 : NNReal)
    (hC0 : ∀ (n : ℕ) (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      KLS.LogConcave μ → MemLp id 2 (μ : Measure (EuclideanSpace ℝ (Fin n))) →
      Poincare.LocalSlope.Intrinsic.constant μ ≤ (C0 : ENNReal) *
        ENNReal.ofReal ‖Covariance.operator (μ : Measure (EuclideanSpace ℝ (Fin n)))‖)
    {d : ℕ} (K : Set (Space (d+1))) (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (hne : K.Nonempty)
    (F : Space (d+1) → ℝ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x in K, (F x - (volume K).toReal⁻¹ * ∫ y in K, F y) ^ 2 ≤
      ((C0 : ℝ) * ‖Covariance.operator (uniform K)‖) * ∫ x in K, ‖gradient F x‖ ^ 2 := by
  have hKm := hopen.measurableSet
  have h0 : volume K ≠ 0 := (hopen.measure_pos volume hne).ne'
  have htop : volume K ≠ ⊤ := hbdd.measure_lt_top.ne
  haveI hP : IsProbabilityMeasure (uniform K) :=
    ⟨by simp [uniform, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel h0 htop]⟩
  have hconst := hC0 (d+1) ⟨uniform K, hP⟩ (logConcave_uniform K hopen hconv htop)
    (memLp_id_uniform K hKm hbdd)
  change _ ≤ _ * ENNReal.ofReal ‖Covariance.operator (uniform K)‖ at hconst
  set s := ‖Covariance.operator (uniform K)‖ with hs
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 htop
  set m := (volume K).toReal⁻¹ * ∫ y in K, F y with hm
  set X := ∫ x in K, (F x - m) ^ 2 with hX
  set Y := ∫ x in K, ‖gradient F x‖ ^ 2 with hY
  have hFcont : Continuous F := hF.continuous
  have hgc : Continuous (fun x => ‖gradient F x‖) := by
    have : (fun x => ‖gradient F x‖) = fun x => ‖fderiv ℝ F x‖ := by
      funext x; exact norm_gradient_eq F x
    rw [this]; exact (hF.continuous_fderiv (by norm_num)).norm
  have hY0 : 0 ≤ Y := setIntegral_nonneg hKm (fun x _ => sq_nonneg _)
  have hX0 : 0 ≤ X := setIntegral_nonneg hKm (fun x _ => sq_nonneg _)
  have key : ∀ D : ℝ, (C0 : ℝ) * s < D → X ≤ D * Y := by
    intro D hD
    have hD0 : 0 ≤ D := le_trans (by positivity) hD.le
    have hH := holds_of_lt _ _ hconst D.toNNReal (by
      rw [show ((D.toNNReal : NNReal) : ENNReal) = ENNReal.ofReal D from rfl,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [show (0:ℝ) ≤ C0 * s by positivity])).2 hD)
    have ht := transfer _ D.toNNReal hH F hF hFc
    change evariance F (uniform K) ≤ _ * ∫⁻ x, _ ∂(uniform K) at ht
    unfold evariance uniform at ht
    rw [lintegral_smul_measure, lintegral_smul_measure, integral_smul_measure,
      ENNReal.toReal_inv] at ht
    simp only [smul_eq_mul] at ht
    rw [mul_left_comm, ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2 htop)
      (ENNReal.inv_ne_top.2 h0)] at ht
    rw [← hm] at ht
    have e1 : ∫⁻ x in K, ‖F x - m‖ₑ ^ 2 = ENNReal.ofReal X := by
      rw [hX, ofReal_integral_eq_lintegral_ofReal
        (intOn_cont K hbdd (fun x => (F x - m) ^ 2) ((hFcont.sub continuous_const).pow 2))
        (ae_of_all _ fun x => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have e2 : ∫⁻ x in K, ENNReal.ofReal ‖gradient F x‖ ^ 2 = ENNReal.ofReal Y := by
      rw [hY, ofReal_integral_eq_lintegral_ofReal (intOn_cont K hbdd (fun x => ‖gradient F x‖ ^ 2) (hgc.pow 2))
        (ae_of_all _ fun x => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [e1, e2, show ((D.toNNReal : NNReal) : ENNReal) = ENNReal.ofReal D from rfl,
      ← ENNReal.ofReal_mul hD0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
    exact ht
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have h1 := key ((C0 : ℝ) * s + ε / (Y + 1)) (by
    have : 0 < ε / (Y + 1) := by positivity
    linarith)
  have h2 : ε / (Y + 1) * Y < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith


noncomputable def cvar {n : ℕ} (A : Set (Space n)) (h : Space n → ℝ) : ℝ :=
  ∫ x in A, (h x - (volume A).toReal⁻¹ * ∫ y in A, h y) ^ 2

def shrink {n : ℕ} (K : Set (Space n)) (σ : ℝ) (c : Space n) : Set (Space n) :=
  {y | σ⁻¹ • (y - (1 - σ) • c) ∈ K}

lemma cvar_eq {n : ℕ} (A : Set (Space n)) (hAf : volume A ≠ ⊤) (h : Space n → ℝ)
    (h1 : IntegrableOn h A) (h2 : IntegrableOn (fun x => h x ^ 2) A) :
    cvar A h = (∫ x in A, h x ^ 2) - (∫ x in A, h x) ^ 2 / (volume A).toReal := by
  unfold cvar
  haveI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf
  set m := (volume A).toReal⁻¹ * ∫ y in A, h y with hm
  have e : (fun x => (h x - m) ^ 2) = fun x => (h x ^ 2 - (2 * m) * h x) + m ^ 2 := by
    funext x; ring
  have i2 : Integrable (fun x => h x ^ 2) (volume.restrict A) := h2
  have i1' : Integrable (fun x => 2 * m * h x) (volume.restrict A) := h1.const_mul _
  have i12 : Integrable (fun x => h x ^ 2 - 2 * m * h x) (volume.restrict A) := i2.sub i1'
  rw [e, integral_add i12 (integrable_const _), integral_sub i2 i1', integral_const_mul,
    integral_const, smul_eq_mul]
  simp only [Measure.real, Measure.restrict_apply_univ]
  rw [hm]
  rcases eq_or_ne (volume A).toReal 0 with hM | hM
  · simp [hM]
  · field_simp; ring

lemma conv_integrals {n : ℕ} (A : Set (Space n)) (hAf : volume A ≠ ⊤) (u : ℕ → Space n → ℝ)
    (v : Space n → ℝ) (hu : ∀ k, MemLp (u k) 2 (volume.restrict A))
    (hv : MemLp v 2 (volume.restrict A))
    (hc : Tendsto (fun k => eLpNorm (u k - v) 2 (volume.restrict A)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in A, u k x ^ 2) atTop (𝓝 (∫ x in A, v x ^ 2)) ∧
    Tendsto (fun k => ∫ x in A, u k x) atTop (𝓝 (∫ x in A, v x)) := by
  haveI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf
  have hUV : Tendsto (fun k => (hu k).toLp) atTop (𝓝 hv.toLp) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hc.congr fun k => ?_
    exact eLpNorm_congr_ae (((hu k).coeFn_toLp).sub hv.coeFn_toLp).symm
  have hsq : ∀ (w : Space n → ℝ) (hw : MemLp w 2 (volume.restrict A)),
      inner ℝ hw.toLp hw.toLp = ∫ x in A, w x ^ 2 := by
    intro w hw
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hlin : ∀ (w : Space n → ℝ) (hw : MemLp w 2 (volume.restrict A)),
      inner ℝ (memLp_const (1:ℝ)).toLp hw.toLp = ∫ x in A, w x := by
    intro w hw
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp, (memLp_const (μ := volume.restrict A) (1:ℝ)).coeFn_toLp]
      with x hx h1
    rw [hx, h1]; simp
  constructor
  · have := hUV.inner (𝕜 := ℝ) hUV
    simpa only [hsq] using this
  · have := (tendsto_const_nhds (x := (memLp_const (μ := volume.restrict A) (1:ℝ)).toLp)).inner (𝕜 := ℝ) hUV
    simpa only [hlin] using this

lemma grad_sq {n : ℕ} (F : Space n → ℝ) (x : Space n) :
    ‖gradient F x‖ ^ 2 = ∑ i, (HunterPDE.Shared.partialDeriv F i x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  congr 1
  have h1 := EuclideanSpace.inner_single_left i (1:ℝ) (gradient F x)
  simp at h1
  rw [← h1]
  rfl

lemma measurableSet_shrink {n : ℕ} (K : Set (Space n)) (hKm : MeasurableSet K) (σ : ℝ)
    (c : Space n) : MeasurableSet (shrink K σ c) :=
  hKm.preimage (by fun_prop)

lemma cv {n : ℕ} (K : Set (Space n)) (hKm : MeasurableSet K) (σ : ℝ) (hσ : 0 < σ)
    (c : Space n) (u : Space n → ℝ) :
    ∫ x in K, u (σ • x + (1 - σ) • c) = (σ ^ n)⁻¹ * ∫ y in shrink K σ c, u y := by
  rw [← integral_indicator hKm, ← integral_indicator (measurableSet_shrink K hKm σ c)]
  have hmem : ∀ x, x ∈ K ↔ σ • x + (1 - σ) • c ∈ shrink K σ c := by
    intro x
    show _ ↔ σ⁻¹ • (σ • x + (1 - σ) • c - (1 - σ) • c) ∈ K
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
  have e : K.indicator (fun x => u (σ • x + (1 - σ) • c)) =
      fun x => (shrink K σ c).indicator u (σ • (x + σ⁻¹ • ((1 - σ) • c))) := by
    funext x
    have hx : σ • (x + σ⁻¹ • ((1 - σ) • c)) = σ • x + (1 - σ) • c := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
    rw [hx]
    by_cases h : x ∈ K
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem x).1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hmem x).2 h'))]
  rw [e]
  have h2 := integral_add_right_eq_self (μ := (volume : Measure (Space n)))
    (fun y => (shrink K σ c).indicator u (σ • y)) (σ⁻¹ • ((1 - σ) • c))
  rw [h2, Measure.integral_comp_smul, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity)]

theorem pullback {n : ℕ} (K : Set (Space n)) (hKm : MeasurableSet K) (L : ℝ) (hL : 0 ≤ L)
    (hS1 : ∀ F : Space n → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
      cvar K F ≤ L * ∫ x in K, ‖gradient F x‖ ^ 2)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (c : Space n)
    (F : Space n → ℝ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    cvar (shrink K σ c) F ≤ L * ∫ x in shrink K σ c, ‖gradient F x‖ ^ 2 := by
  let Φ : Space n ≃ₜ Space n :=
    (Homeomorph.smulOfNeZero σ hσ0.ne').trans (Homeomorph.addRight ((1 - σ) • c))
  set G : Space n → ℝ := fun x => F (σ • x + (1 - σ) • c) with hGdef
  have hG : ContDiff ℝ 1 G := hF.comp ((contDiff_id.const_smul σ).add contDiff_const)
  have hGc : HasCompactSupport G := hFc.comp_homeomorph Φ
  have hgrad : ∀ x, ‖gradient G x‖ ^ 2 = σ ^ 2 * ‖gradient F (σ • x + (1 - σ) • c)‖ ^ 2 := by
    intro x
    have h1 : HasFDerivAt (fun y : Space n => σ • y + (1 - σ) • c)
        (σ • ContinuousLinearMap.id ℝ (Space n)) x :=
      ((hasFDerivAt_id x).const_smul σ).add_const _
    have hd : HasFDerivAt G ((fderiv ℝ F (σ • x + (1 - σ) • c)).comp
        (σ • ContinuousLinearMap.id ℝ (Space n))) x :=
      ((hF.differentiable (by norm_num) _).hasFDerivAt).comp x h1
    have e : (fderiv ℝ F (σ • x + (1 - σ) • c)).comp (σ • ContinuousLinearMap.id ℝ (Space n)) =
        σ • fderiv ℝ F (σ • x + (1 - σ) • c) := by
      ext v; simp
    rw [norm_gradient_eq, hd.fderiv, e, norm_smul, Real.norm_of_nonneg hσ0.le, mul_pow,
      norm_gradient_eq]
  have h := hS1 G hG hGc
  set S := shrink K σ c
  have hp : 0 < (σ ^ n)⁻¹ := by positivity
  have hvol : (volume K).toReal = (σ ^ n)⁻¹ * (volume S).toReal := by
    have := cv K hKm σ hσ0 c (fun _ => (1:ℝ))
    simpa [Measure.real] using this
  have hmean : (volume K).toReal⁻¹ * ∫ x in K, G x = (volume S).toReal⁻¹ * ∫ y in S, F y := by
    rw [show (∫ x in K, G x) = _ from cv K hKm σ hσ0 c F, hvol, mul_inv, inv_inv]
    field_simp
    all_goals rfl
  unfold cvar at h ⊢
  rw [hmean] at h
  set mS := (volume S).toReal⁻¹ * ∫ y in S, F y
  have e1 : ∫ x in K, (G x - mS) ^ 2 = (σ ^ n)⁻¹ * ∫ y in S, (F y - mS) ^ 2 :=
    cv K hKm σ hσ0 c (fun y => (F y - mS) ^ 2)
  have e2 : ∫ x in K, ‖gradient G x‖ ^ 2 =
      σ ^ 2 * ((σ ^ n)⁻¹ * ∫ y in S, ‖gradient F y‖ ^ 2) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hgrad), integral_const_mul,
      cv K hKm σ hσ0 c (fun y => ‖gradient F y‖ ^ 2)]
  rw [e1, e2] at h
  have hB : 0 ≤ ∫ y in S, ‖gradient F y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
  have h' : ∫ y in S, (F y - mS) ^ 2 ≤ L * σ ^ 2 * ∫ y in S, ‖gradient F y‖ ^ 2 := by
    have : (σ ^ n)⁻¹ * ∫ y in S, (F y - mS) ^ 2 ≤
        (σ ^ n)⁻¹ * (L * σ ^ 2 * ∫ y in S, ‖gradient F y‖ ^ 2) := by
      calc _ ≤ _ := h
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hp
  calc _ ≤ L * σ ^ 2 * ∫ y in S, ‖gradient F y‖ ^ 2 := h'
    _ ≤ L * 1 * ∫ y in S, ‖gradient F y‖ ^ 2 := by gcongr
    _ = _ := by ring


lemma l2_norm_sq {n : ℕ} {K : Set (Space n)} (u : L2 K) : ‖u‖ ^ 2 = ∫ x in K, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem mollify_step {n : ℕ} (K : Set (Space n)) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K)
    (A : Set (Space n)) (hAm : MeasurableSet A) (hAK : A ⊆ K) (ρ : ℝ) (hρ : 0 < ρ)
    (hmargin : ∀ x ∈ A, Metric.closedBall x ρ ⊆ K) (L : ℝ) (hL : 0 ≤ L)
    (hS2 : ∀ F : Space n → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
      cvar A F ≤ L * ∫ x in A, ‖gradient F x‖ ^ 2)
    (f : H1 K) :
    cvar A (fun y => f.val y) ≤ L * ∑ i, ‖f.grad i‖ ^ 2 := by
  have hKm := hopen.measurableSet
  have hKf : volume K ≠ ⊤ := hbdd.measure_lt_top.ne
  have hAf : volume A ≠ ⊤ := ne_top_of_le_ne_top hKf (measure_mono hAK)
  haveI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf
  set g : Space n → ℝ := K.indicator (fun y => f.val y) with hg
  set G : Fin n → Space n → ℝ := fun i => K.indicator (fun y => f.grad i y) with hG
  have hgL : MemLp g 2 volume := (memLp_indicator_iff_restrict hKm).2 (Lp.memLp f.val)
  have hGL : ∀ i, MemLp (G i) 2 volume :=
    fun i => (memLp_indicator_iff_restrict hKm).2 (Lp.memLp (f.grad i))
  have hcK : IsCompact (closure K) := hbdd.isCompact_closure
  have hgc : HasCompactSupport g := HasCompactSupport.intro hcK
    (fun x hx => Set.indicator_of_notMem (fun h => hx (subset_closure h)) _)
  have hGc : ∀ i, HasCompactSupport (G i) := fun i => HasCompactSupport.intro hcK
    (fun x hx => Set.indicator_of_notMem (fun h => hx (subset_closure h)) _)
  let ψ : ℕ → ContDiffBump (0 : Space n) := fun k =>
    ⟨ρ / (2 * ((k : ℝ) + 2)), ρ / ((k : ℝ) + 2), by positivity, by
      rw [div_lt_div_iff_of_pos_left hρ (by positivity) (by positivity)]; linarith⟩
  have hrout : ∀ k, (ψ k).rOut = ρ / ((k : ℝ) + 2) := fun k => rfl
  have hψ : Tendsto (fun k => (ψ k).rOut) atTop (𝓝 0) := by
    simp only [hrout]
    have : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact this.const_div_atTop ρ
  have hroutle : ∀ k, (ψ k).rOut ≤ ρ := by
    intro k; rw [hrout, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  set Fk : ℕ → Space n → ℝ := fun k =>
    (ψ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hFk
  set Gk : ℕ → Fin n → Space n → ℝ := fun k i =>
    (ψ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G i with hGk
  have hFsm : ∀ k, ContDiff ℝ 1 (Fk k) := fun k =>
    (ψ k).hasCompactSupport_normed.contDiff_convolution_left (n := 1) _ (ψ k).contDiff_normed
      (hgL.locallyIntegrable (by norm_num))
  have hGsm : ∀ k i, ContDiff ℝ 1 (Gk k i) := fun k i =>
    (ψ k).hasCompactSupport_normed.contDiff_convolution_left (n := 1) _ (ψ k).contDiff_normed
      ((hGL i).locallyIntegrable (by norm_num))
  have hFc : ∀ k, HasCompactSupport (Fk k) := fun k =>
    (ψ k).hasCompactSupport_normed.convolution _ hgc
  have hGcc : ∀ k i, HasCompactSupport (Gk k i) := fun k i =>
    (ψ k).hasCompactSupport_normed.convolution _ (hGc i)
  have hgradA : ∀ k, ∀ x ∈ A, ‖gradient (Fk k) x‖ ^ 2 = ∑ i, Gk k i x ^ 2 := by
    intro k x hx
    rw [grad_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [HitRunGaps.Spectral.KV.mollify_weakDeriv hopen hbdd f (ψ k)
      ((Metric.closedBall_subset_closedBall (hroutle k)).trans (hmargin x hx)) i]
  have hIA : ∀ u : Space n → ℝ, Continuous u → IntegrableOn u A := fun u hu =>
    ((hu.continuousOn.integrableOn_compact hcK).mono_set subset_closure).mono_set hAK
  have hstep : ∀ k, cvar A (Fk k) ≤ L * ∑ i, ∫ x in A, Gk k i x ^ 2 := by
    intro k
    have h := hS2 (Fk k) (hFsm k) (hFc k)
    rw [setIntegral_congr_fun hAm (hgradA k),
      integral_finsetSum (f := fun i x => Gk k i x ^ 2) _ (fun i _ => hIA _ ((hGsm k i).continuous.pow 2))] at h
    exact h
  have hconv : ∀ (u : Space n → ℝ), MemLp u 2 volume → ∀ (uk : ℕ → Space n → ℝ),
      (∀ k, uk k = (ψ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) →
      Tendsto (fun k => eLpNorm (uk k - u) 2 (volume.restrict A)) atTop (𝓝 0) := by
    intro u hu uk huk
    have h0 := MeasureTheory.tendsto_eLpNorm_sub_normed_convolution (p := 2) (by norm_num)
      (by norm_num) ψ hψ u hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => bot_le) (fun k => ?_)
    calc eLpNorm (uk k - u) 2 (volume.restrict A) ≤ eLpNorm (uk k - u) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = _ := by rw [eLpNorm_sub_comm, huk k]
  obtain ⟨hsqF, hlinF⟩ := conv_integrals A hAf Fk g
    (fun k => ((hFsm k).continuous.memLp_of_hasCompactSupport (hFc k)).restrict A)
    (hgL.restrict A) (hconv g hgL Fk (fun k => rfl))
  have hsqG : ∀ i, Tendsto (fun k => ∫ x in A, Gk k i x ^ 2) atTop (𝓝 (∫ x in A, G i x ^ 2)) :=
    fun i => (conv_integrals A hAf (fun k => Gk k i) (G i)
      (fun k => ((hGsm k i).continuous.memLp_of_hasCompactSupport (hGcc k i)).restrict A)
      ((hGL i).restrict A) (hconv (G i) (hGL i) (fun k => Gk k i) (fun k => rfl))).1
  have hcv : Tendsto (fun k => cvar A (Fk k)) atTop (𝓝 (cvar A g)) := by
    have e1 : ∀ k, cvar A (Fk k) = (∫ x in A, Fk k x ^ 2) - (∫ x in A, Fk k x) ^ 2 /
        (volume A).toReal := fun k =>
      cvar_eq A hAf _ (hIA _ (hFsm k).continuous) (hIA _ ((hFsm k).continuous.pow 2))
    rw [cvar_eq A hAf g ((hgL.restrict A).integrable (by norm_num)) (hgL.restrict A).integrable_sq]
    simp only [e1]
    exact hsqF.sub ((hlinF.pow 2).div_const _)
  have hR : Tendsto (fun k => L * ∑ i, ∫ x in A, Gk k i x ^ 2) atTop
      (𝓝 (L * ∑ i, ∫ x in A, G i x ^ 2)) :=
    (tendsto_finsetSum _ (fun i _ => hsqG i)).const_mul L
  have hlim : cvar A g ≤ L * ∑ i, ∫ x in A, G i x ^ 2 := le_of_tendsto_of_tendsto' hcv hR hstep
  have e : ∀ x ∈ A, g x = f.val x := fun x hx => Set.indicator_of_mem (hAK hx) _
  have hcg : cvar A g = cvar A (fun y => f.val y) := by
    unfold cvar
    rw [setIntegral_congr_fun hAm e]
    exact setIntegral_congr_fun hAm (fun x hx => by simp only; rw [e x hx])
  have hGb : ∀ i, ∫ x in A, G i x ^ 2 ≤ ‖f.grad i‖ ^ 2 := by
    intro i
    rw [l2_norm_sq, setIntegral_congr_fun hAm (fun x hx => by
      simp only [hG]; rw [Set.indicator_of_mem (hAK hx)])]
    exact setIntegral_mono_set (Lp.memLp (f.grad i)).integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _) hAK.eventuallyLE
  rw [← hcg]
  exact hlim.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hGb i) hL)


lemma shrink_eq {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (c y : Space n) :
    y = σ • (σ⁻¹ • (y - (1 - σ) • c)) + (1 - σ) • c := by
  rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, sub_add_cancel]

lemma shrink_subset {n : ℕ} (K : Set (Space n)) (hconv : Convex ℝ K) (c : Space n) (hc : c ∈ K)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) : shrink K σ c ⊆ K := by
  intro y hy
  rw [shrink_eq hσ0 c y]
  exact hconv hy hc hσ0.le (by linarith) (by ring)

lemma shrink_mono {n : ℕ} (K : Set (Space n)) (hconv : Convex ℝ K) (c : Space n) (hc : c ∈ K)
    (σ σ' : ℝ) (hσ0 : 0 < σ) (hσσ' : σ ≤ σ') : shrink K σ c ⊆ shrink K σ' c := by
  intro y hy
  have hσ'0 : 0 < σ' := lt_of_lt_of_le hσ0 hσσ'
  set w := σ⁻¹ • (y - (1 - σ) • c) with hw
  have hy' := shrink_eq hσ0 c y
  show σ'⁻¹ • (y - (1 - σ') • c) ∈ K
  have e : σ'⁻¹ • (y - (1 - σ') • c) = (σ / σ') • w + (1 - σ / σ') • c := by
    rw [hy']
    rw [← hw]
    match_scalars <;> field_simp <;> ring
  rw [e]
  exact hconv hy hc (by positivity) (by rw [sub_nonneg, div_le_one hσ'0]; exact hσσ') (by ring)

lemma shrink_margin {n : ℕ} (K : Set (Space n)) (hconv : Convex ℝ K) (c : Space n) (r : ℝ)
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∀ x ∈ shrink K σ c, Metric.closedBall x ((1 - σ) * (r / 2)) ⊆ K := by
  intro x hx z hz
  set w := σ⁻¹ • (x - (1 - σ) • c) with hw
  have hx' := shrink_eq hσ0 c x
  rw [← hw] at hx'
  have h1 : 0 < 1 - σ := by linarith
  set v := c + (1 - σ)⁻¹ • (z - x) with hv
  have hvK : v ∈ K := by
    apply hball
    rw [Metric.mem_ball, hv, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 h1.le), ← dist_eq_norm]
    rw [Metric.mem_closedBall] at hz
    calc (1 - σ)⁻¹ * dist z x ≤ (1 - σ)⁻¹ * ((1 - σ) * (r / 2)) := by gcongr
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have e : z = σ • w + (1 - σ) • v := by
    rw [hv, smul_add, ← add_assoc, ← hx', smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
    abel
  rw [e]
  exact hconv hx hvK hσ0.le h1.le (by ring)

lemma shrink_iUnion {n : ℕ} (K : Set (Space n)) (hopen : IsOpen K) (hconv : Convex ℝ K)
    (c : Space n) (hc : c ∈ K) :
    ⋃ k : ℕ, shrink K (1 - 1 / ((k : ℝ) + 2)) c = K := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun k => shrink_subset K hconv c hc _ ?_ ?_
    · have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    · have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
  · intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y hy
    obtain ⟨k, hk⟩ := exists_nat_gt (‖y - c‖ / ε)
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    show (1 - 1 / ((k : ℝ) + 2))⁻¹ • (y - (1 - (1 - 1 / ((k : ℝ) + 2))) • c) ∈ K
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hs : (1 - 1 / ((k : ℝ) + 2)) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      field_simp; ring
    have e : (1 - 1 / ((k : ℝ) + 2))⁻¹ • (y - (1 - (1 - 1 / ((k : ℝ) + 2))) • c) - y =
        (1 / ((k : ℝ) + 1)) • (y - c) := by
      rw [hs]
      match_scalars <;> field_simp <;> ring
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [div_lt_iff₀ hε] at hk
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    nlinarith

theorem limit_step {n : ℕ} (K : Set (Space n)) (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (c : Space n) (hc : c ∈ K) (h : Space n → ℝ)
    (hh : MemLp h 2 (volume.restrict K)) (B : ℝ)
    (hA : ∀ k : ℕ, cvar (shrink K (1 - 1 / ((k : ℝ) + 2)) c) h ≤ B) : cvar K h ≤ B := by
  have hKm := hopen.measurableSet
  have hKf : volume K ≠ ⊤ := hbdd.measure_lt_top.ne
  have hK0 : (volume K).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hopen.measure_pos volume ⟨c, hc⟩).ne' hKf).ne'
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKf
  set S : ℕ → Set (Space n) := fun k => shrink K (1 - 1 / ((k : ℝ) + 2)) c with hS
  have hσ0 : ∀ k : ℕ, 0 < 1 - 1 / ((k : ℝ) + 2) := by
    intro k
    have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hσ1 : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 2) ≤ 1 := by
    intro k; have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hmono : Monotone S := by
    intro k l hkl
    refine shrink_mono K hconv c hc _ _ (hσ0 k) ?_
    have : 1 / ((l : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      linarith
    linarith
  have hmeas : ∀ k, MeasurableSet (S k) := fun k => measurableSet_shrink K hKm _ c
  have hU : ⋃ k, S k = K := shrink_iUnion K hopen hconv c hc
  have hsub : ∀ k, S k ⊆ K := fun k => shrink_subset K hconv c hc _ (hσ0 k) (hσ1 k)
  have i1 : IntegrableOn h K := hh.integrable (by norm_num)
  have i2 : IntegrableOn (fun x => h x ^ 2) K := hh.integrable_sq
  have t2 : Tendsto (fun k => ∫ x in S k, h x ^ 2) atTop (𝓝 (∫ x in K, h x ^ 2)) := by
    have := tendsto_setIntegral_of_monotone hmeas hmono (by rw [hU]; exact i2)
    rwa [hU] at this
  have t1 : Tendsto (fun k => ∫ x in S k, h x) atTop (𝓝 (∫ x in K, h x)) := by
    have := tendsto_setIntegral_of_monotone hmeas hmono (by rw [hU]; exact i1)
    rwa [hU] at this
  have tv : Tendsto (fun k => (volume (S k)).toReal) atTop (𝓝 (volume K).toReal) := by
    have := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hU] at this
    exact (ENNReal.tendsto_toReal hKf).comp this
  have hcv : ∀ k, cvar (S k) h = (∫ x in S k, h x ^ 2) - (∫ x in S k, h x) ^ 2 /
      (volume (S k)).toReal := fun k =>
    cvar_eq (S k) (ne_top_of_le_ne_top hKf (measure_mono (hsub k))) h (i1.mono_set (hsub k))
      (i2.mono_set (hsub k))
  have tlim : Tendsto (fun k => cvar (S k) h) atTop (𝓝 (cvar K h)) := by
    rw [cvar_eq K hKf h i1 i2]
    simp only [hcv]
    exact t2.sub ((t1.pow 2).div tv hK0)
  exact le_of_tendsto' tlim hA

theorem real_bound (C0 : NNReal)
    (hC0 : ∀ (n : ℕ) (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      KLS.LogConcave μ → MemLp id 2 (μ : Measure (EuclideanSpace ℝ (Fin n))) →
      Poincare.LocalSlope.Intrinsic.constant μ ≤ (C0 : ENNReal) *
        ENNReal.ofReal ‖Covariance.operator (μ : Measure (EuclideanSpace ℝ (Fin n)))‖)
    {d : ℕ} (K : Set (Space (d+1))) (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) (f : H1 K) :
    cvar K (fun y => f.val y) ≤
      ((C0 : ℝ) * ‖Covariance.operator (uniform K)‖) * ∑ i, ‖f.grad i‖ ^ 2 := by
  have hKm := hopen.measurableSet
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen c hc
  set L := (C0 : ℝ) * ‖Covariance.operator (uniform K)‖ with hLdef
  have hL : 0 ≤ L := by positivity
  have hS1 : ∀ F : Space (d+1) → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
      cvar K F ≤ L * ∫ x in K, ‖gradient F x‖ ^ 2 := fun F hF hFc =>
    smooth_kls C0 hC0 K hopen hbdd hconv ⟨c, hc⟩ F hF hFc
  refine limit_step K hopen hbdd hconv c hc _ (Lp.memLp f.val) _ fun k => ?_
  have hσ0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
    have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hσ1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hρ : 0 < (1 - (1 - 1 / ((k : ℝ) + 2))) * (r / 2) := by
    have : 0 < 1 - (1 - 1 / ((k : ℝ) + 2)) := by linarith
    positivity
  exact mollify_step K hopen hbdd _ (measurableSet_shrink K hKm _ c)
    (shrink_subset K hconv c hc _ hσ0 hσ1.le) _ hρ
    (shrink_margin K hconv c r hr hball _ hσ0 hσ1) L hL
    (fun F hF hFc => pullback K hKm L hL hS1 _ hσ0 hσ1.le c F hF hFc) f

end KVAux_kls

open HitRunGaps.Spectral HitRunGaps.Spectral.KV

theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ K : Set (Space n),
    IsOpen K → Bornology.IsBounded K → Convex ℝ K → K.Nonempty →
    poincare K ≤ ENNReal.ofReal C * covarianceNorm K := by
  obtain ⟨C0, hC0⟩ := FunctionalInequalities.KLS.kls_readable
  refine ⟨(C0 : ℝ) + 1, by positivity, ?_⟩
  intro n hn K hopen hbdd hconv hne
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hKf : volume K ≠ ⊤ := hbdd.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKf
  set s := ‖FunctionalInequalities.Covariance.operator (uniform K)‖ with hs
  have hle : poincare K ≤ ENNReal.ofReal ((C0 : ℝ) * s) := by
    apply sInf_le
    intro f
    have main := KVAux_kls.real_bound C0 hC0 K hopen hbdd hconv hne f
    set m := (volume K).toReal⁻¹ * ∫ x in K, f.val x with hm
    have hint : Integrable (fun x => (f.val x - m) ^ 2) (volume.restrict K) :=
      ((Lp.memLp f.val).sub (memLp_const m)).integrable_sq
    have ev : HitRunGaps.Spectral.variance f.val =
        ENNReal.ofReal (KVAux_kls.cvar K (fun y => f.val y)) := by
      show ∫⁻ x in K, ENNReal.ofReal ((f.val x - m) ^ 2) = _
      rw [KVAux_kls.cvar, ← hm, ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x => sq_nonneg _)]
    have ee : scalarEnergy f = ENNReal.ofReal (∑ i, ‖f.grad i‖ ^ 2) := by
      rw [scalarEnergy, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    rw [ev, ee, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal main
  refine hle.trans ?_
  rw [covarianceNorm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ s := norm_nonneg _
  nlinarith
