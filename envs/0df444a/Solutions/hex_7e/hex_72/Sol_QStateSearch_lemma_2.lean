-- Prove2me | solution 1 for QStateSearch.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:16:10.866645+00:00
-- url     : https://prove2.me/submissions/5859120e-d0e2-4ce1-89ec-e708f188d3d6

import Mathlib
import Definitions.hex_96.hex_91.Def_OptimalSpectrum_Entangled_uniformSphere
import Definitions.hex_3f.hex_f6.Def_QStateSearch_IsPUniform
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

-- ===== from Solutions/QS4_HaarLib.lean =====

open MeasureTheory OptimalSpectrum.Entangled Metric Set Filter Topology

namespace QStateSearch.QS4


theorem uniformSphere_facts (D : ℕ) :
    (∀ᵐ ψ ∂(uniformSphere D), ‖ψ‖ = 1) ∧ IsFiniteMeasure (uniformSphere D) ∧
      (1 ≤ D → IsProbabilityMeasure (uniformSphere D)) := by
  set μ : Measure (EuclideanSpace ℂ (Fin D)) := volume
  have hval : Measurable (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin D)) 1 → _) :=
    measurable_subtype_coe
  have huniv : uniformSphere D univ = (μ.toSphere univ)⁻¹ * μ.toSphere univ := by
    simp only [uniformSphere]
    rw [Measure.map_apply hval MeasurableSet.univ]
    simp [μ]
  have hfin : μ.toSphere univ ≠ ⊤ := measure_ne_top _ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [uniformSphere]
    rw [ae_map_iff hval.aemeasurable]
    · exact Filter.Eventually.of_forall fun x => by simp
    · exact measurableSet_eq_fun measurable_norm measurable_const
  · constructor
    rw [huniv]
    by_cases h0 : μ.toSphere univ = 0
    · simp [h0]
    · rw [ENNReal.inv_mul_cancel h0 hfin]; exact ENNReal.one_lt_top
  · intro hD
    constructor
    have : Nontrivial (EuclideanSpace ℂ (Fin D)) := by
      have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
      infer_instance
    have h0 : μ.toSphere univ ≠ 0 := by
      intro h
      exact Measure.toSphere_ne_zero μ (Measure.measure_univ_eq_zero.mp h)
    rw [huniv, ENNReal.inv_mul_cancel h0 hfin]


section Polar

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem gauss_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : F => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := F) (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

theorem gauss_lintegral {b : ℝ} (hb : 0 < b) :
    ∫⁻ v : F, ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) =
      ENNReal.ofReal ((Real.pi / b) ^ ((Module.finrank ℝ F : ℝ) / 2)) := by
  rw [← GaussianFourier.integral_rexp_neg_mul_sq_norm hb, ofReal_integral_eq_lintegral_ofReal (gauss_integrable hb)
    (Filter.Eventually.of_forall fun v => (Real.exp_pos _).le)]

/-- Polar decomposition of a Gaussian-weighted direction integral. -/
theorem polar_gauss [Nontrivial F] (A : Set F) (hA : MeasurableSet A) :
    ∫⁻ x, A.indicator 1 (‖x‖⁻¹ • x) * ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) =
      (volume : Measure F).toSphere (Subtype.val ⁻¹' A) *
        ∫⁻ r, ENNReal.ofReal (Real.exp (-(r : ℝ) ^ 2))
          ∂(Measure.volumeIoiPow (Module.finrank ℝ F - 1)) := by
  set g : sphere (0 : F) 1 × Ioi (0 : ℝ) → ENNReal :=
    fun y => A.indicator 1 (y.1 : F) * ENNReal.ofReal (Real.exp (-(y.2 : ℝ) ^ 2)) with hg
  have hgm1 : Measurable fun s : sphere (0 : F) 1 => A.indicator (1 : F → ENNReal) (s : F) :=
    (measurable_one.indicator hA).comp measurable_subtype_coe
  have hgm2 : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (-(r : ℝ) ^ 2)) := by
    fun_prop
  conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure F)) 0]
  rw [← lintegral_subtype_comap (measurableSet_singleton 0).compl]
  have key := (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure F)).lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) g
  have hfg : ∀ x : ({0}ᶜ : Set F),
      A.indicator 1 (‖(x : F)‖⁻¹ • (x : F)) * ENNReal.ofReal (Real.exp (-‖(x : F)‖ ^ 2)) =
        g (homeomorphUnitSphereProd F x) := by
    intro x
    simp [hg, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
  simp_rw [hfg]
  rw [key, hg, lintegral_prod_mul hgm1.aemeasurable hgm2.aemeasurable]
  congr 1
  have : (fun s : sphere (0 : F) 1 => A.indicator (1 : F → ENNReal) (s : F)) =
      (Subtype.val ⁻¹' A).indicator 1 := by
    funext s
    by_cases h : (s : F) ∈ A <;> simp [Set.indicator, h]
  rw [this, lintegral_indicator_one (measurable_subtype_coe hA)]

end Polar



/-- Split `ℂ^(n+1)` into its first coordinate and the rest (a real linear equivalence). -/
noncomputable def splitLE (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ₗ[ℝ] WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n)) where
  toFun y := WithLp.toLp 2 (y 0, WithLp.toLp 2 (fun i => y i.succ))
  invFun p := WithLp.toLp 2 (fun i => Fin.cases (WithLp.ofLp p).1 (fun j => (WithLp.ofLp p).2 j) i)
  map_add' y y' := by
    apply WithLp.ofLp_injective
    ext <;> simp
  map_smul' c y := by
    apply WithLp.ofLp_injective
    ext <;> simp
  left_inv y := by
    ext i
    cases i using Fin.cases <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective
    ext <;> simp

theorem splitLE_norm (n : ℕ) (y : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖splitLE n y‖ = ‖y‖ := by
  rw [WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Fin.sum_univ_succ]
  simp only [splitLE, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp

/-- An isometry adapted to a unit vector `e`: first coordinate is `⟪e, x⟫`. -/
theorem exists_adapted_isometry (n : ℕ) (e : EuclideanSpace ℂ (Fin (n + 1))) (he : ‖e‖ = 1) :
    ∃ L : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n)),
      ∀ x, (WithLp.ofLp (L x)).1 = inner ℂ e x := by
  have hv : Orthonormal ℂ (({0} : Set (Fin (n + 1))).restrict (fun _ => e)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    show inner ℂ e e = _
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K, he]
    simp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin (n + 1))) (ι := Fin (n + 1)) (by simp) hv
  have hb0 : b 0 = e := hb 0 rfl
  let Lin : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗ[ℝ] WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n)) :=
    (b.repr.toLinearEquiv.restrictScalars ℝ).trans (splitLE n)
  refine ⟨{ Lin with norm_map' := fun x => ?_ }, fun x => ?_⟩
  · show ‖splitLE n (b.repr x)‖ = ‖x‖
    rw [splitLE_norm, LinearIsometryEquiv.norm_map]
  · show (WithLp.ofLp (splitLE n (b.repr x))).1 = _
    simp [splitLE, OrthonormalBasis.repr_apply_apply, hb0]

theorem split_norm_sq (n : ℕ) (p : WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n))) :
    ‖p‖ ^ 2 = ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]
  rfl



theorem ioi_mul_exp_tail {a : ℝ} (ha : 0 ≤ a) :
    ∫ y in Ioi a, y * Real.exp (-y ^ 2) = Real.exp (-a ^ 2) / 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := a) (m := 0)
    (f := fun y => -Real.exp (-y ^ 2) / 2) (f' := fun y => y * Real.exp (-y ^ 2))
    (by fun_prop) (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => -y ^ 2) (-(2 * x)) x :=
        (((hasDerivAt_pow 2 x).const_mul (-1 : ℝ)).congr_deriv (by norm_num <;> ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by show -y ^ 2 = -1 * y ^ 2; ring)
      exact ((h1.exp.const_mul (-1 / 2 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by
            show -Real.exp (-y ^ 2) / 2 = -1 / 2 * Real.exp (-y ^ 2); ring))
    ((integrable_mul_exp_neg_mul_sq (b := 1) one_pos).integrableOn.congr_fun
      (fun x _ => by simp) measurableSet_Ioi) ?_
  · rw [h]; ring
  · have : Tendsto (fun y : ℝ => Real.exp (-y ^ 2)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (n := 2) two_ne_zero)
      simpa [Function.comp_def] using this
    simpa using (this.neg.div_const 2)

/-- Gaussian tail of `|z|²` on `ℂ`: `∫ 1{c ≤ |z|²} e^{-|z|²} dz = π e^{-c}`. -/
theorem complex_gauss_tail {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ z : ℂ, {z : ℂ | c ≤ ‖z‖ ^ 2}.indicator (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))) z =
      ENNReal.ofReal (Real.pi * Real.exp (-c)) := by
  set f : ℝ → ℝ := fun y => if c ≤ y ^ 2 then Real.exp (-y ^ 2) else 0 with hf
  have hpt : ∀ z : ℂ, {z : ℂ | c ≤ ‖z‖ ^ 2}.indicator
      (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))) z = ENNReal.ofReal (f ‖z‖) := by
    intro z
    simp only [Set.indicator, Set.mem_setOf_eq, hf]
    split_ifs <;> simp
  simp_rw [hpt]
  have hfm : Measurable f := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_le measurable_const (by fun_prop)
  have hint : Integrable (fun z : ℂ => f ‖z‖) := by
    have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (1 : ℂ)) (by simp) 0 0).norm
    refine hg.mono' (hfm.comp measurable_norm).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simp only [hf, Function.comp_apply, zero_mul, add_zero, Complex.norm_exp]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp [← Complex.ofReal_pow]
    · simp [Real.exp_nonneg]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => by simp only [hf]; split_ifs <;> positivity)]
  congr 1
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) f]
  have hball : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [hball]
  simp only [Complex.finrank_real_complex, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  have hint2 : ∫ y in Ioi (0 : ℝ), y * f y = ∫ y in Ioi (Real.sqrt c), y * Real.exp (-y ^ 2) := by
    have hsub : Ioi (Real.sqrt c) ⊆ Ioi 0 ∪ {0} := fun y hy => by
      left; exact lt_of_le_of_lt (Real.sqrt_nonneg c) hy
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    have : ∀ᵐ y : ℝ, y ≠ Real.sqrt c := Measure.ae_ne volume (Real.sqrt c)
    filter_upwards [this] with y hy
    simp only [Set.indicator, Set.mem_Ioi, hf]
    by_cases hy0 : 0 < y
    · have hiff : c ≤ y ^ 2 ↔ Real.sqrt c < y := by
        rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq hy0.le]
        exact ⟨fun h => lt_of_le_of_ne h hy.symm, le_of_lt⟩
      by_cases h1 : c ≤ y ^ 2
      · simp [hy0, h1, hiff.mp h1]
      · simp [hy0, h1, show ¬ Real.sqrt c < y from fun h => h1 (hiff.mpr h)]
    · have : ¬ Real.sqrt c < y := fun h => hy0 (lt_of_le_of_lt (Real.sqrt_nonneg c) h)
      simp [hy0, this]
  rw [hint2, ioi_mul_exp_tail (Real.sqrt_nonneg c), Real.sq_sqrt hc]
  ring


section Tail

theorem finrank_real_euclidean_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), Complex.finrank_real_complex,
    finrank_euclideanSpace, Fintype.card_fin]

theorem N_formula (n : ℕ) (e : EuclideanSpace ℂ (Fin (n + 1))) (he : ‖e‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∫⁻ x : EuclideanSpace ℂ (Fin (n + 1)),
      {x : EuclideanSpace ℂ (Fin (n + 1)) | t * ‖x‖ ^ 2 ≤ ‖inner ℂ e x‖ ^ 2}.indicator
        (fun x => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2))) x
      = ENNReal.ofReal Real.pi * ENNReal.ofReal ((Real.pi * (1 - t)) ^ n) := by
  obtain ⟨L, hL⟩ := exists_adapted_isometry n e he
  set G : ℂ × EuclideanSpace ℂ (Fin n) → ENNReal := fun p =>
    {p : ℂ × EuclideanSpace ℂ (Fin n) | t * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ ‖p.1‖ ^ 2}.indicator
      (fun p => ENNReal.ofReal (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) p with hG
  have hGm : Measurable G := by
    refine Measurable.indicator (by fun_prop) ?_
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hmp : MeasurePreserving (fun x => WithLp.ofLp (L x)) volume volume :=
    (WithLp.volume_preserving_ofLp ℂ (EuclideanSpace ℂ (Fin n))).comp L.measurePreserving
  have hpt : ∀ x : EuclideanSpace ℂ (Fin (n + 1)),
      {x : EuclideanSpace ℂ (Fin (n + 1)) | t * ‖x‖ ^ 2 ≤ ‖inner ℂ e x‖ ^ 2}.indicator
        (fun x => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2))) x = G (WithLp.ofLp (L x)) := by
    intro x
    have h2 : ‖x‖ ^ 2 = ‖(WithLp.ofLp (L x)).1‖ ^ 2 + ‖(WithLp.ofLp (L x)).2‖ ^ 2 := by
      rw [← split_norm_sq, L.norm_map]
    simp only [hG, Set.indicator, Set.mem_setOf_eq, ← hL x, ← h2]
  simp_rw [hpt]
  rw [hmp.lintegral_comp hGm, Measure.volume_eq_prod, lintegral_prod_symm _ hGm.aemeasurable]
  have hinner : ∀ w : EuclideanSpace ℂ (Fin n), ∫⁻ z : ℂ, G (z, w) =
      ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.exp (-(1 / (1 - t)) * ‖w‖ ^ 2)) := by
    intro w
    have hpt2 : ∀ z : ℂ, G (z, w) = ENNReal.ofReal (Real.exp (-‖w‖ ^ 2)) *
        {z : ℂ | t * ‖w‖ ^ 2 / (1 - t) ≤ ‖z‖ ^ 2}.indicator
          (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))) z := by
      intro z
      simp only [hG, Set.indicator, Set.mem_setOf_eq]
      have hiff : t * (‖z‖ ^ 2 + ‖w‖ ^ 2) ≤ ‖z‖ ^ 2 ↔ t * ‖w‖ ^ 2 / (1 - t) ≤ ‖z‖ ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        constructor <;> intro h <;> nlinarith
      split_ifs with h1 h2 h2
      · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · simp
    simp_rw [hpt2]
    rw [lintegral_const_mul _ (Measurable.indicator (by fun_prop)
      (measurableSet_le measurable_const (by fun_prop))),
      complex_gauss_tail (by have : 0 < 1 - t := by linarith
                             positivity)]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1
    have h1t : (1 - t) ≠ 0 := by linarith
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [hinner]
  rw [lintegral_const_mul _ (by fun_prop), gauss_lintegral (by
    have : 0 < 1 - t := by linarith
    positivity)]
  congr 2
  rw [finrank_real_euclidean_complex, one_div, div_inv_eq_mul]
  push_cast
  rw [show (2 * (n : ℝ)) / 2 = (n : ℝ) by ring, Real.rpow_natCast]

theorem measurableSet_tail {D : ℕ} (e : EuclideanSpace ℂ (Fin D)) (t : ℝ) :
    MeasurableSet {ψ : EuclideanSpace ℂ (Fin D) | t ≤ ‖inner ℂ e ψ‖ ^ 2} :=
  measurableSet_le measurable_const (by fun_prop)

theorem polar_tail (n : ℕ) (e : EuclideanSpace ℂ (Fin (n + 1))) (he : ‖e‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∫⁻ x : EuclideanSpace ℂ (Fin (n + 1)),
      {ψ : EuclideanSpace ℂ (Fin (n + 1)) | t ≤ ‖inner ℂ e ψ‖ ^ 2}.indicator 1 (‖x‖⁻¹ • x) *
        ENNReal.ofReal (Real.exp (-‖x‖ ^ 2))
      = ENNReal.ofReal Real.pi * ENNReal.ofReal ((Real.pi * (1 - t)) ^ n) := by
  rw [← N_formula n e he ht0 ht1]
  have h0 : ∀ᵐ x : EuclideanSpace ℂ (Fin (n + 1)), x ≠ 0 := Measure.ae_ne volume 0
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with x hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hin : ‖inner ℂ e (‖x‖⁻¹ • x)‖ ^ 2 = ‖inner ℂ e x‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, norm_mul, mul_pow]
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxpos)]
    field_simp
  simp only [Set.indicator, Set.mem_setOf_eq, hin, Pi.one_apply]
  have hiff : t ≤ ‖inner ℂ e x‖ ^ 2 / ‖x‖ ^ 2 ↔ t * ‖x‖ ^ 2 ≤ ‖inner ℂ e x‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
  by_cases h : t * ‖x‖ ^ 2 ≤ ‖inner ℂ e x‖ ^ 2
  · simp [h, hiff.mpr h]
  · simp [h, show ¬ (t ≤ ‖inner ℂ e x‖ ^ 2 / ‖x‖ ^ 2) from fun h' => h (hiff.mp h')]

/-- Exact Haar tail of `|⟨e, Ψ⟩|²` on the complex unit sphere of `ℂ^(n+1)`. -/
theorem haar_tail_inner (n : ℕ) (e : EuclideanSpace ℂ (Fin (n + 1))) (he : ‖e‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (uniformSphere (n + 1) {ψ | t ≤ ‖inner ℂ e ψ‖ ^ 2}).toReal = (1 - t) ^ n := by
  set μ : Measure (EuclideanSpace ℂ (Fin (n + 1))) := volume
  set K := ∫⁻ r, ENNReal.ofReal (Real.exp (-(r : ℝ) ^ 2))
    ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) - 1))
  have hA := measurableSet_tail e t
  have hpt := polar_gauss _ hA
  rw [polar_tail n e he ht0 ht1] at hpt
  have hp0 := polar_gauss _ (measurableSet_tail e 0)
  rw [polar_tail n e he le_rfl (by norm_num)] at hp0
  have huniv : {ψ : EuclideanSpace ℂ (Fin (n + 1)) | (0 : ℝ) ≤ ‖inner ℂ e ψ‖ ^ 2} = univ := by
    ext; simp [sq_nonneg]
  rw [huniv, Set.preimage_univ] at hp0
  -- hp0 : ofReal π * ofReal (π*(1-0))^n = μ.toSphere univ * K
  have hval : Measurable (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _) :=
    measurable_subtype_coe
  have hu : uniformSphere (n + 1) {ψ | t ≤ ‖inner ℂ e ψ‖ ^ 2} =
      (μ.toSphere univ)⁻¹ * μ.toSphere (Subtype.val ⁻¹' {ψ | t ≤ ‖inner ℂ e ψ‖ ^ 2}) := by
    simp only [uniformSphere]
    rw [Measure.map_apply hval hA]
    simp [μ]
  have hcK_ne_top : μ.toSphere univ * K ≠ ⊤ := by
    rw [← hp0]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hcK_pos : (μ.toSphere univ * K).toReal = Real.pi * (Real.pi * (1 - 0)) ^ n := by
    rw [← hp0, ← ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.toReal_ofReal (by positivity)]
  have hsK : (μ.toSphere (Subtype.val ⁻¹' {ψ | t ≤ ‖inner ℂ e ψ‖ ^ 2}) * K).toReal =
      Real.pi * (Real.pi * (1 - t)) ^ n := by
    rw [← hpt, ← ENNReal.ofReal_mul Real.pi_pos.le]
    exact ENNReal.toReal_ofReal (by have : 0 ≤ 1 - t := by linarith
                                    positivity)
  rw [hu, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [ENNReal.toReal_mul] at hcK_pos hsK
  have hKpos : 0 < K.toReal := by
    rcases (eq_or_lt_of_le (ENNReal.toReal_nonneg (a := K))) with h | h
    · rw [← h, mul_zero] at hcK_pos
      have : 0 < Real.pi * (Real.pi * (1 - 0)) ^ n := by positivity
      linarith
    · exact h
  have hcpos : 0 < (μ.toSphere univ).toReal := by
    rcases (eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ.toSphere univ))) with h | h
    · rw [← h, zero_mul] at hcK_pos
      have : 0 < Real.pi * (Real.pi * (1 - 0)) ^ n := by positivity
      linarith
    · exact h
  have : (μ.toSphere (Subtype.val ⁻¹' {ψ | t ≤ ‖inner ℂ e ψ‖ ^ 2})).toReal =
      Real.pi * (Real.pi * (1 - t)) ^ n / K.toReal := by
    rw [← hsK]; field_simp
  rw [this]
  have hc : (μ.toSphere univ).toReal = Real.pi * (Real.pi * (1 - 0)) ^ n / K.toReal := by
    rw [← hcK_pos]; field_simp
  rw [hc]
  field_simp
  simp only [sub_zero, mul_one, mul_pow]

end Tail

theorem sum_star_mul_eq_inner {D : ℕ} (e ψ : EuclideanSpace ℂ (Fin D)) :
    (∑ i, star (e i) * ψ i) = inner ℂ e ψ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Complex.star_def]

/-- Haar tail of `|⟨e, Ψ⟩|²` on the unit sphere of `ℂ^D`: `μ_D(t ≤ |⟨e,Ψ⟩|²) ≤ (1-t)^{D-1}`. -/
theorem haar_tail {D : ℕ} (hD : 1 ≤ D) (e : EuclideanSpace ℂ (Fin D)) (he : ‖e‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (uniformSphere D {ψ | t ≤ ‖∑ i, star (e i) * ψ i‖ ^ 2}).toReal ≤ (1 - t) ^ (D - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  simp only [sum_star_mul_eq_inner, Nat.add_sub_cancel]
  rcases lt_or_eq_of_le ht1 with h | h
  · exact (haar_tail_inner n e he ht0 h).le
  · subst h
    haveI := (uniformSphere_facts (n + 1)).2.2 (by omega)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [pow_zero]
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one
        |>.trans (by simp)
    · rw [sub_self, zero_pow hn.ne']
      by_contra hcon
      push_neg at hcon
      set x := (uniformSphere (n + 1) {ψ | 1 ≤ ‖inner ℂ e ψ‖ ^ 2}).toReal with hx
      set ε := min (x / 2) (1 / 2) with hεdef
      have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε1 : ε ≤ 1 / 2 := min_le_right _ _
      have hεx : ε ≤ x / 2 := min_le_left _ _
      have hmono : x ≤ (uniformSphere (n + 1) {ψ | 1 - ε ≤ ‖inner ℂ e ψ‖ ^ 2}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono fun ψ hψ => by
            simp only [Set.mem_setOf_eq] at hψ ⊢; linarith)
      rw [haar_tail_inner n e he (by linarith) (by linarith), sub_sub_cancel] at hmono
      have := pow_le_of_le_one hε0.le (by linarith) hn.ne' (M₀ := ℝ) (a := ε)
      linarith

/-- **Lemma 2 (vector form).** If `ν` is `p`-uniform w.r.t. the Haar measure on the unit sphere
of `ℂ^D` and `e` is a unit vector, then `E_ν |⟨e,Ψ⟩|² ≤ (1 + ln(1/p))/D`. -/
theorem lemma2_vec (D : ℕ) (hD : 1 ≤ D) (p : ℝ) (ν : Measure (EuclideanSpace ℂ (Fin D)))
    (hν : IsPUniform (uniformSphere D) ν p) (e : EuclideanSpace ℂ (Fin D)) (he : ‖e‖ = 1) :
    Integrable (fun ψ => ‖∑ i, star (e i) * ψ i‖ ^ 2) ν ∧
      ∫ ψ, ‖∑ i, star (e i) * ψ i‖ ^ 2 ∂ν ≤ (1 + Real.log (1 / p)) / D := by
  obtain ⟨hp0, hp1, hprob, hle⟩ := hν
  obtain ⟨hsph, hfinμ, hprobμ⟩ := uniformSphere_facts D
  haveI := hprobμ hD
  set μ := uniformSphere D
  set X : EuclideanSpace ℂ (Fin D) → ℝ := fun ψ => ‖∑ i, star (e i) * ψ i‖ ^ 2 with hXdef
  have hX : ∀ ψ, X ψ = ‖inner ℂ e ψ‖ ^ 2 := fun ψ => by simp only [hXdef]; rw [sum_star_mul_eq_inner]
  have hXc : Continuous X := by
    have : X = fun ψ => ‖inner ℂ e ψ‖ ^ 2 := funext hX
    rw [this]; fun_prop
  -- domination
  have hdom : ∀ s, p * ν.real s ≤ μ.real s := by
    intro s
    have h1 : ENNReal.ofReal p * ν s ≤ μ s := by
      have := (Measure.le_iff'.mp hle) s
      simpa using this
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0.le] at h2
  -- ν lives on the sphere
  have hνsph : ∀ᵐ ψ ∂ν, ‖ψ‖ = 1 := by
    rw [ae_iff] at hsph ⊢
    have h1 : ENNReal.ofReal p * ν {a | ¬‖a‖ = 1} ≤ μ {a | ¬‖a‖ = 1} := by
      have := (Measure.le_iff'.mp hle) {a | ¬‖a‖ = 1}
      simpa using this
    rw [hsph] at h1
    have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
    exact (mul_eq_zero.mp (le_antisymm h1 bot_le)).resolve_left hpne
  have hXle : ∀ᵐ ψ ∂ν, X ψ ≤ 1 := by
    filter_upwards [hνsph] with ψ hψ
    rw [hX]
    have := norm_inner_le_norm (𝕜 := ℂ) e ψ
    rw [he, hψ, one_mul] at this
    nlinarith [norm_nonneg (inner ℂ e ψ)]
  have hX0 : ∀ ψ, 0 ≤ X ψ := fun ψ => by positivity
  have hint : Integrable X ν := by
    refine Integrable.of_bound hXc.aestronglyMeasurable 1 ?_
    filter_upwards [hXle] with ψ hψ
    rw [Real.norm_eq_abs, abs_of_nonneg (hX0 ψ)]; exact hψ
  refine ⟨hint, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  -- layer cake
  rw [hint.integral_eq_integral_meas_lt (Eventually.of_forall hX0)]
  set h : ℝ → ℝ := fun t => ν.real {a | t < X a} with hhdef
  have hanti : Antitone h := by
    intro a b hab
    exact measureReal_mono (fun ψ hψ => by simp only [Set.mem_setOf_eq] at hψ ⊢; linarith)
  have hzero : ∀ t, 1 ≤ t → h t = 0 := by
    intro t ht
    have : ν {a | t < X a} = 0 :=
      measure_mono_null (fun a ha => by
        have ha' : t < X a := ha
        show ¬ X a ≤ 1
        intro h'; linarith) (ae_iff.mp hXle)
    simp [hhdef, Measure.real, this]
  have h_le_one : ∀ t, h t ≤ 1 := fun t => by
    simp only [hhdef]
    exact measureReal_le_one
  have h_tail : ∀ t, 0 ≤ t → t ≤ 1 → h t ≤ (1 - t) ^ n / p := by
    intro t ht0 ht1
    have h1 : p * h t ≤ μ.real {a | t ≤ X a} :=
      (hdom _).trans (measureReal_mono (fun ψ hψ => by
        simp only [Set.mem_setOf_eq] at hψ ⊢; linarith))
    have h2 := haar_tail (D := n + 1) (by omega) e he ht0 ht1
    simp only [Nat.add_sub_cancel] at h2
    rw [le_div_iff₀ hp0]
    have : μ.real {a | t ≤ X a} = (μ {ψ | t ≤ ‖∑ i, star (e i) * ψ i‖ ^ 2}).toReal := rfl
    linarith
  have hI1 : IntegrableOn h (Ioc 0 1) := (hanti.intervalIntegrable (a := 0) (b := 1)).1
  have hI2 : IntegrableOn h (Ioi 1) :=
    (integrableOn_zero).congr_fun (fun t ht => (hzero t (le_of_lt ht)).symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2,
    setIntegral_eq_zero_of_forall_eq_zero (fun t (ht : t ∈ Ioi (1:ℝ)) => hzero t (le_of_lt ht)),
    add_zero,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hbound : ∀ s, 0 ≤ s → s ≤ 1 →
      ∫ t in (0:ℝ)..1, h t ≤ s + (1 - s) ^ (n + 1) / ((n + 1) * p) := by
    intro s hs0 hs1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) hanti.intervalIntegrable
      hanti.intervalIntegrable]
    have hA : ∫ t in (0:ℝ)..s, h t ≤ ∫ t in (0:ℝ)..s, (1:ℝ) :=
      intervalIntegral.integral_mono_on hs0 hanti.intervalIntegrable intervalIntegrable_const
        (fun t _ => h_le_one t)
    have hB : ∫ t in s..1, h t ≤ ∫ t in s..1, (1 - t) ^ n / p :=
      intervalIntegral.integral_mono_on hs1 hanti.intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun t ht => h_tail t (hs0.trans ht.1) ht.2)
    have hC : ∫ t in s..1, (1 - t) ^ n / p = (1 - s) ^ (n + 1) / ((n + 1) * p) := by
      have h1 : ∫ t in s..1, (1 - t) ^ n = ∫ x in (1 - 1)..(1 - s), x ^ n :=
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) 1
      rw [intervalIntegral.integral_div, h1, integral_pow, sub_self,
        zero_pow (Nat.succ_ne_zero n), sub_zero]
      field_simp
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hA
    linarith
  have hD' : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hD']
  have hlogp : 0 ≤ Real.log (1 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have := hbound 1 zero_le_one le_rfl
    simp only [sub_self, zero_add, pow_one, zero_div, add_zero, Nat.cast_zero] at this ⊢
    rw [div_one]
    linarith
  · set q := p ^ ((1:ℝ) / n) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hp0 _
    have hq1 : q ≤ 1 := Real.rpow_le_one hp0.le hp1 (by positivity)
    have hqn : q ^ n = p := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, one_div,
        inv_mul_cancel₀ (by positivity), Real.rpow_one]
    have hlog : Real.log (1 / p) = -(n * Real.log q) := by
      rw [one_div, Real.log_inv, ← hqn, Real.log_pow]
    have hlq : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq0
    have := hbound (1 - q) (by linarith) (by linarith)
    rw [sub_sub_cancel] at this
    have hq' : q ^ (n + 1) / ((n + 1) * p) = q / (n + 1) := by
      rw [pow_succ, hqn]; field_simp
    rw [hq'] at this
    rw [hlog, le_div_iff₀ (by positivity)]
    have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : (1 - q + q / (n + 1)) * (n + 1) = n + 1 - n * q := by field_simp; ring
    have h3 := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ n + 1)
    nlinarith [mul_le_mul_of_nonneg_left hlq hnn]

end QStateSearch.QS4

-- ===== from Solutions/QS4_HaarL2.lean =====

open Matrix MeasureTheory OptimalSpectrum.Entangled
open scoped ComplexOrder

namespace QStateSearch.QS4

theorem quad_form_spectral {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) (hH : ρ.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin D)) :
    (star (⇑ψ) ⬝ᵥ (ρ *ᵥ ⇑ψ)).re =
      ∑ i, hH.eigenvalues i * ‖∑ j, star (hH.eigenvectorBasis i j) * ψ j‖ ^ 2 := by
  have hψ : (⇑ψ : Fin D → ℂ) = ∑ i, inner ℂ (hH.eigenvectorBasis i) ψ • ⇑(hH.eigenvectorBasis i) := by
    conv_lhs => rw [← hH.eigenvectorBasis.sum_repr' ψ]
    simp
  have hdot : ∀ i, star (⇑ψ) ⬝ᵥ ⇑(hH.eigenvectorBasis i) = star (inner ℂ (hH.eigenvectorBasis i) ψ) := by
    intro i
    rw [← sum_star_mul_eq_inner (hH.eigenvectorBasis i) ψ]
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  conv_lhs => rw [hψ]
  rw [Matrix.mulVec_sum, ← hψ]
  simp only [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis, dotProduct_sum, dotProduct_smul,
    hdot, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_star_mul_eq_inner]
  rw [smul_eq_mul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  set z := inner ℂ (hH.eigenvectorBasis i) ψ
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

end QStateSearch.QS4

open QStateSearch QStateSearch.QS4 Matrix MeasureTheory OptimalSpectrum.Entangled in
theorem solution (D : ℕ) (hD : 2 ≤ D) (p : ℝ) (ν : Measure (EuclideanSpace ℂ (Fin D)))
    (hν : IsPUniform (uniformSphere D) ν p) (ρ : Matrix (Fin D) (Fin D) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) :
    Integrable (fun ψ : EuclideanSpace ℂ (Fin D) => (star (⇑ψ) ⬝ᵥ (ρ *ᵥ ⇑ψ)).re) ν ∧
      ∫ ψ, (star (⇑ψ) ⬝ᵥ (ρ *ᵥ ⇑ψ)).re ∂ν ≤ (1 + Real.log (1 / p)) / D := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hfun : (fun ψ : EuclideanSpace ℂ (Fin D) => (star (⇑ψ) ⬝ᵥ (ρ *ᵥ ⇑ψ)).re) =
      fun ψ => ∑ i, hH.eigenvalues i * ‖∑ j, star (hH.eigenvectorBasis i j) * ψ j‖ ^ 2 :=
    funext fun ψ => quad_form_spectral ρ hH ψ
  have hv : ∀ i, ‖hH.eigenvectorBasis i‖ = 1 := fun i => hH.eigenvectorBasis.orthonormal.1 i
  have hL := fun i => lemma2_vec D (by omega) p ν hν (hH.eigenvectorBasis i) (hv i)
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h1
    apply Complex.ofReal_injective
    push_cast
    exact h1.symm
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hρ.1.eigenvalues_nonneg i
  rw [hfun]
  refine ⟨integrable_finset_sum _ fun i _ => (hL i).1.const_mul _, ?_⟩
  rw [integral_finset_sum _ fun i _ => (hL i).1.const_mul _]
  simp_rw [integral_const_mul]
  calc ∑ i, hH.eigenvalues i * ∫ ψ, ‖∑ j, star (hH.eigenvectorBasis i j) * ψ j‖ ^ 2 ∂ν
      ≤ ∑ i, hH.eigenvalues i * ((1 + Real.log (1 / p)) / D) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL i).2 (hnn i)
    _ = (1 + Real.log (1 / p)) / D := by rw [← Finset.sum_mul, hsum, one_mul]
