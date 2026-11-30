-- Prove2me | solution 1 for ContrastiveDuality.sphere_inner_beta
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:55:23.615029+00:00
-- url     : https://prove2.me/submissions/858f00d8-dad4-428e-a7fc-dbeef8d6729a

import Mathlib
import Definitions.hex_54.hex_90.Def_ContrastiveDuality_Basic

open MeasureTheory ProbabilityTheory Matrix

namespace ContrastiveDuality

theorem _root_.solution {D : ℕ} (hD : 2 ≤ D) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → EuclideanSpace ℝ (Fin D))
    (hX : Measurable X) (hY : Measurable Y)
    (hXlaw : P.map X = uniformSphere D) (hYlaw : P.map Y = uniformSphere D)
    (hXY : IndepFun X Y P) :
    P.map (fun ω => (inner ℝ (X ω) (Y ω) + 1) / 2) =
      betaMeasure (((D : ℝ) - 1) / 2) (((D : ℝ) - 1) / 2) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
  let D := d+1
  haveI : NeZero d := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin D)
  let F : E × E → ℝ := fun p => (inner ℝ p.1 p.2 + 1) / 2
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hj := hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  rw [hXlaw, hYlaw] at hj
  change P.map (F ∘ fun ω => (X ω, Y ω)) = _
  rw [← Measure.map_map hF (hX.prodMk hY), hj]
  have hs : ∀ᵐ z ∂uniformSphere D, ‖z‖ = 1 := by
    unfold uniformSphere
    apply Measure.ae_smul_measure
    apply (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_eq_fun continuous_norm.measurable measurable_const)).2
    exact Filter.Eventually.of_forall fun z => by simpa [Metric.mem_sphere] using z.property
  have hrot (T : E ≃ₗᵢ[ℝ] E) : MeasurePreserving T (uniformSphere D) (uniformSphere D) := by
    refine ⟨T.continuous.measurable, ?_⟩
    ext s hsm
    rw [Measure.map_apply T.continuous.measurable hsm]
    unfold uniformSphere
    simp only [Measure.smul_apply, Measure.map_apply measurable_subtype_coe hsm,
      Measure.map_apply measurable_subtype_coe (T.continuous.measurable hsm)]
    congr 1
    rw [Measure.toSphere_apply' _ (measurable_subtype_coe (T.continuous.measurable hsm)),
      Measure.toSphere_apply' _ (measurable_subtype_coe hsm)]
    congr 1
    refine Eq.trans ?_ (T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding _)
    apply congrArg (volume : Measure E)
    ext x
    constructor
    · rintro ⟨a, ha, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨a, ha, T z, ⟨⟨T z, by rw [Metric.mem_sphere, dist_zero_right, T.norm_map]; exact mem_sphere_zero_iff_norm.mp z.property⟩, hz, rfl⟩,
        (T.map_smul a z).symm⟩
    · rintro ⟨a, ha, _, ⟨z, hz, rfl⟩, he⟩
      refine ⟨a, ha, T.symm z, ⟨⟨T.symm z, by rw [Metric.mem_sphere, dist_zero_right, T.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp z.property⟩,
        by simpa using hz, rfl⟩, T.injective ?_⟩
      simpa using he
  let μ := uniformSphere D
  haveI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (uniformSphere D)
    rw [← hXlaw]
    exact Measure.isProbabilityMeasure_map hX.aemeasurable
  let i : Fin D := ⟨0, by omega⟩
  let e := EuclideanSpace.basisFun (ι := Fin D) (𝕜 := ℝ) i
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (ι := Fin D) (𝕜 := ℝ)).orthonormal.norm_eq_one i
  let g (x y : E) := (inner ℝ x y + 1) / 2
  have hg (x : E) : Measurable (g x) := by dsimp [g]; fun_prop
  have hslice (x : E) (hx : ‖x‖ = 1) : μ.map (g x) = μ.map (g e) := by
    let T := (Submodule.span ℝ {x - e})ᗮ.reflection
    have ht : T x = e := Submodule.reflection_sub (hx.trans he.symm)
    calc
      _ = μ.map (g e ∘ T) := by
        congr 1
        funext y
        simp [g, Function.comp_def, ← ht, T.inner_map_map]
      _ = (μ.map T).map (g e) := (Measure.map_map (hg e) T.continuous.measurable).symm
      _ = _ := by rw [(hrot T).map_eq]
  have hfixed : (μ.prod μ).map F = μ.map (g e) := by
    ext s hsm
    rw [Measure.map_apply hF hsm, Measure.prod_apply (hF hsm)]
    calc
      _ = ∫⁻ _ : EuclideanSpace ℝ (Fin D), μ.map (g e) s ∂μ := lintegral_congr_ae (by
        filter_upwards [hs] with x hx
        rw [← hslice x hx, Measure.map_apply (hg x) hsm]
        rfl)
      _ = _ := by rw [lintegral_const]; simp
  rw [hfixed]
  let α : ℝ := ((D:ℝ)-1)/2
  have hα : 0 < α := by
    have : 0 < (d:ℝ) := by exact_mod_cast (NeZero.pos d)
    dsimp [α,D]
    push_cast
    linarith
  let C := ENNReal.ofReal ((2:ℝ)^(d+1)/4 * beta α α)
  let J := ∫⁻ y : EuclideanSpace ℝ (Fin d) in {y | ‖y‖ < 1}, ENNReal.ofReal ‖y‖
  let K := (((volume : Measure E).toSphere.map Subtype.val) Set.univ)⁻¹ *
    (Module.finrank ℝ E : ENNReal) * (C*J)
  have hCDF (t : ℝ) : μ.map (g e) (Set.Iic t) = K * betaMeasure α α (Set.Iic t) := by
    rw [Measure.map_apply (hg e) measurableSet_Iic, betaMeasure,
      withDensity_apply _ measurableSet_Iic]
    dsimp only [μ, uniformSphere]
    rw [Measure.smul_apply, Measure.map_apply measurable_subtype_coe ((hg e) measurableSet_Iic),
      Measure.toSphere_apply' _ (measurable_subtype_coe ((hg e) measurableSet_Iic))]
    have hcone : Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1)
        (Subtype.val '' ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹'
          ((g e) ⁻¹' Set.Iic t))) =
        {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ inner ℝ e x ≤ (2*t-1)*‖x‖} := by
      ext x
      constructor
      · rintro ⟨a, ha, _, ⟨z, hz, rfl⟩, rfl⟩
        have hn := mem_sphere_zero_iff_norm.mp z.property
        change (inner ℝ e (z : E) + 1) / 2 ≤ t at hz
        change 0 < ‖a • (z : E)‖ ∧ ‖a • (z : E)‖ < 1 ∧ _
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha.1, hn, mul_one,
          real_inner_smul_right]
        exact ⟨ha.1, ha.2, by nlinarith [mul_nonneg ha.1.le (show 0 ≤ 2*t-1-inner ℝ e (z : E) by linarith)]⟩
      · rintro ⟨hp, hl, hc⟩
        let z : Metric.sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
            inv_mul_cancel₀ hp.ne']⟩
        refine ⟨‖x‖, ⟨hp,hl⟩, z.val, ⟨z, ?_, rfl⟩, ?_⟩
        · change (inner ℝ e (‖x‖⁻¹ • x) + 1) / 2 ≤ t
          rw [real_inner_smul_right, ← div_eq_inv_mul]
          have := (div_le_iff₀ hp).mpr hc
          linarith
        · change ‖x‖ • ‖x‖⁻¹ • x = x
          rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    change _ • (_ * volume (Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1) (Subtype.val '' ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' ((g e) ⁻¹' Set.Iic t))))) = _
    rw [hcone]
    simp only [e, EuclideanSpace.basisFun_inner]
    let q (u : ℝ) := Real.sqrt (u * (1-u))
    let axial (b u : ℝ) := b * (2*u-1) / (2*q u)
    have hq {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) : 0 < q u :=
      Real.sqrt_pos.2 (mul_pos hu.1 (sub_pos.2 hu.2))
    have hq2 {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) : q u ^ 2 = u*(1-u) :=
      Real.sq_sqrt (mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le))
    have hax (b : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
        HasDerivAt (axial b) (b / (4 * q u ^ 3)) u := by
      have hd := (hasDerivAt_id u).mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u))
      have hdq := hd.sqrt (mul_pos hu.1 (sub_pos.2 hu.2)).ne'
      have hn := (((hasDerivAt_id u).const_mul 2).sub_const 1).const_mul b
      apply HasDerivAt.congr_deriv (hn.div (hdq.const_mul 2) (by change 2*q u ≠ 0; exact mul_ne_zero (by norm_num) (hq hu).ne'))
      change (b*(2*1)*(2*q u)-b*(2*u-1)*(2*((1*(1-u)+u*(0-1))/(2*q u)))) / (2*q u)^2 = _
      field_simp [(hq hu).ne']
      grind only [hq2 hu]
    have hlen {b u : ℝ} (hb : 0 < b) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
        Real.sqrt ((axial b u)^2+b^2) = b/(2*q u) := by
      apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (div_nonneg hb.le (mul_nonneg (by norm_num) (hq hu).le))).2
      dsimp only [axial]
      field_simp [(hq hu).ne']
      nlinarith only [hq2 hu]
    have himg {b : ℝ} (hb : 0 < b) : axial b '' Set.Ioo 0 1 = Set.univ := by
      apply Set.eq_univ_of_forall
      intro a
      let r := Real.sqrt (a^2+b^2)
      have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
      have hr2 : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
      have ha : -r < a ∧ a < r := by constructor <;> nlinarith [sq_pos_of_pos hb]
      let u := (a/r+1)/2
      have hu : u ∈ Set.Ioo (0:ℝ) 1 := by
        have h₁ : -1 < a/r := (lt_div_iff₀ hr).2 (by linarith [ha.1])
        have h₂ : a/r < 1 := (div_lt_iff₀ hr).2 (by linarith [ha.2])
        constructor <;> dsimp [u] <;> linarith
      have hqu : q u = b/(2*r) := by
        apply (sq_eq_sq₀ (hq hu).le (by positivity)).mp
        rw [hq2 hu]
        dsimp [u]
        field_simp
        nlinarith
      refine ⟨u, hu, ?_⟩
      dsimp only [axial]
      rw [hqu]
      dsimp [u]
      field_simp
      <;> ring
    have hVolSlice {b : ℝ} (hb : 0 < b) :
        volume {a : ℝ | Real.sqrt (a^2+b^2) < 1 ∧ a ≤ (2*t-1)*Real.sqrt (a^2+b^2)} =
          ∫⁻ u in {u : ℝ | u ∈ Set.Ioo 0 1 ∧ b < 2*q u ∧ u ≤ t},
            ENNReal.ofReal (b/(4*q u^3)) := by
      let s := {u : ℝ | u ∈ Set.Ioo 0 1 ∧ b < 2*q u ∧ u ≤ t}
      have hqm : Measurable (fun u : ℝ => 2*q u) := by dsimp [q]; fun_prop
      have hsm : MeasurableSet s :=
        measurableSet_Ioo.inter ((measurableSet_lt measurable_const hqm).inter measurableSet_Iic)
      have hm : StrictMonoOn (axial b) (Set.Ioo 0 1) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioo ..) (fun u hu => (hax b hu).continuousAt.continuousWithinAt)
        intro u hu
        have h := interior_subset hu
        rw [(hax b h).deriv]
        exact div_pos hb (mul_pos (by norm_num) (pow_pos (hq h) _))
      have hi : axial b '' s =
          {a : ℝ | Real.sqrt (a^2+b^2) < 1 ∧ a ≤ (2*t-1)*Real.sqrt (a^2+b^2)} := by
        have iff_mem (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
            axial b u ∈ {a : ℝ | Real.sqrt (a^2+b^2) < 1 ∧ a ≤ (2*t-1)*Real.sqrt (a^2+b^2)} ↔ u ∈ s := by
          change _ < 1 ∧ _ ≤ _ ↔ _ ∧ _ ∧ _
          rw [hlen hb hu, and_iff_right hu, div_lt_iff₀ (mul_pos two_pos (hq hu)), one_mul]
          apply and_congr_right
          intro _
          dsimp [axial]
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right (mul_pos two_pos (hq hu))]
          constructor <;> intro h <;> nlinarith
        ext a
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact (iff_mem u hu.1).2 hu
        · intro ha
          obtain ⟨u, hu, rfl⟩ := (show a ∈ axial b '' Set.Ioo 0 1 by rw [himg hb]; trivial)
          exact ⟨u, (iff_mem u hu).1 ha, rfl⟩
      rw [← hi]
      exact (lintegral_deriv_eq_volume_image_of_monotoneOn hsm
        (fun u hu => (hax b hu.1).hasDerivWithinAt) (hm.monotoneOn.mono fun _ hu => hu.1)).symm
    have hsplit (n : ℕ) [NeZero n] (j : Fin (n+1)) :
        volume {x : EuclideanSpace ℝ (Fin (n+1)) | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ x j ≤ (2*t-1)*‖x‖} =
        ∫⁻ y : EuclideanSpace ℝ (Fin n), ∫⁻ u in
          {u : ℝ | u ∈ Set.Ioo 0 1 ∧ ‖y‖ < 2*q u ∧ u ≤ t}, ENNReal.ofReal (‖y‖/(4*q u^3)) := by
      let A := EuclideanSpace ℝ (Fin (n+1))
      let B := EuclideanSpace ℝ (Fin n)
      let L : ℝ × B → A := fun p => WithLp.toLp 2 (j.insertNth p.1 (WithLp.ofLp p.2))
      have hL : MeasurePreserving L := by
        apply (PiLp.volume_preserving_toLp (Fin (n+1))).comp
        exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
          (PiLp.volume_preserving_ofLp (Fin n))) |> (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm.comp
      let s : Set A := {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ x j ≤ (2*t-1)*‖x‖}
      have hsm : MeasurableSet s := by
        apply MeasurableSet.inter (measurableSet_lt measurable_const continuous_norm.measurable)
        apply MeasurableSet.inter (measurableSet_lt continuous_norm.measurable measurable_const)
        exact measurableSet_le (by dsimp [A]; fun_prop : Measurable (fun x : A => x j)) (by fun_prop : Measurable (fun x : A => (2*t-1)*‖x‖))
      change volume s = _
      rw [← hL.measure_preimage hsm.nullMeasurableSet]
      change (volume.prod volume) (L ⁻¹' s) = _
      rw [Measure.prod_apply_symm (hL.measurable hsm)]
      apply lintegral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure B) 0] with y hy
      have hb := norm_pos_iff.mpr hy
      rw [← hVolSlice hb]
      apply congrArg (volume : Measure ℝ)
      ext a
      have hnorm : ‖L (a,y)‖ = Real.sqrt (a^2+‖y‖^2) := by
        rw [← Real.sqrt_sq (norm_nonneg (L (a,y))), EuclideanSpace.real_norm_sq_eq,
          j.sum_univ_succAbove, EuclideanSpace.real_norm_sq_eq]
        simp [L]
      change (0 < ‖L (a,y)‖ ∧ ‖L (a,y)‖ < 1 ∧ L (a,y) j ≤ _) ↔ _
      rw [hnorm, and_iff_right (Real.sqrt_pos.2 (by positivity))]
      simp [L]
    have hscale (n : ℕ) (R : ℝ) (hR : 0 < R) :
        (∫⁻ y : EuclideanSpace ℝ (Fin n) in {y | ‖y‖ < R}, ENNReal.ofReal ‖y‖) =
          ENNReal.ofReal (R^(n+1)) *
          ∫⁻ y : EuclideanSpace ℝ (Fin n) in {y | ‖y‖ < 1}, ENNReal.ofReal ‖y‖ := by
      let B := EuclideanSpace ℝ (Fin n)
      let f : B → B := fun y => R⁻¹ • y
      let s : Set B := {y | ‖y‖ < 1}
      have hpre : f ⁻¹' s = {y | ‖y‖ < R} := by
        ext y
        change ‖R⁻¹ • y‖ < 1 ↔ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), ← div_eq_inv_mul, div_lt_iff₀ hR, one_mul]
        rfl
      have hpush := setLIntegral_map (μ := (volume : Measure B)) (g := f)
        (s := s) (f := fun y : B => ENNReal.ofReal (R*‖y‖))
        (measurableSet_lt continuous_norm.measurable measurable_const)
        (by fun_prop) (by dsimp [f]; fun_prop)
      rw [hpre] at hpush
      have heq (y : B) : R * ‖f y‖ = ‖y‖ := by
        simp [f, norm_smul, abs_of_pos hR, ← mul_assoc, hR.ne']
      simp_rw [heq] at hpush
      rw [← hpush]
      change (∫⁻ y in s, ENNReal.ofReal (R*‖y‖) ∂(volume.map (R⁻¹ • ·))) = _
      rw [Measure.map_addHaar_smul _ (inv_ne_zero hR.ne'), Measure.restrict_smul,
        lintegral_smul_measure]
      simp only [B, finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hR.le _),
        ENNReal.ofReal_mul hR.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        pow_succ, ENNReal.ofReal_mul (pow_nonneg hR.le _), mul_assoc, s, smul_eq_mul]
    let I := Set.Ioo (0:ℝ) 1 ∩ Set.Iic t
    have hIm : MeasurableSet I := measurableSet_Ioo.inter measurableSet_Iic
    have hswap (n : ℕ) :
        (∫⁻ y : EuclideanSpace ℝ (Fin n), ∫⁻ u in
          {u : ℝ | u ∈ Set.Ioo 0 1 ∧ ‖y‖ < 2*q u ∧ u ≤ t}, ENNReal.ofReal (‖y‖/(4*q u^3))) =
        ∫⁻ u in I, ENNReal.ofReal ((2*q u)^(n+1) / (4*q u^3)) *
          ∫⁻ y : EuclideanSpace ℝ (Fin n) in {y | ‖y‖ < 1}, ENNReal.ofReal ‖y‖ := by
      let B := EuclideanSpace ℝ (Fin n)
      let fn (y : B) (u : ℝ) := if ‖y‖ < 2*q u then ENNReal.ofReal (‖y‖/(4*q u^3)) else 0
      have hfn : Measurable (Function.uncurry fn) := by
        dsimp [Function.uncurry, fn]
        apply Measurable.ite (measurableSet_lt (by fun_prop : Measurable (fun z : B × ℝ => ‖z.1‖))
          (by dsimp [q]; fun_prop : Measurable (fun z : B × ℝ => 2*q z.2))) <;> try dsimp [q]
        all_goals fun_prop
      calc
        _ = ∫⁻ y : B, ∫⁻ u in I, fn y u := by
          apply lintegral_congr
          intro y
          let A := {u : ℝ | ‖y‖ < 2*q u}
          have hAm : MeasurableSet A := measurableSet_lt measurable_const (by dsimp [q]; fun_prop : Measurable fun u : ℝ => 2*q u)
          change _ = ∫⁻ u in I, A.indicator (fun u => ENNReal.ofReal (‖y‖/(4*q u^3))) u
          rw [lintegral_indicator hAm, Measure.restrict_restrict hAm]
          congr 2
          ext u
          exact and_left_comm
        _ = ∫⁻ u in I, ∫⁻ y : B, fn y u := lintegral_lintegral_swap hfn.aemeasurable
        _ = _ := by
          apply setLIntegral_congr_fun hIm
          intro u hu
          have hpos := hq hu.1
          have hAm : MeasurableSet {y : B | ‖y‖ < 2*q u} :=
            measurableSet_lt continuous_norm.measurable measurable_const
          change (∫⁻ y : B, {y : B | ‖y‖ < 2*q u}.indicator
            (fun y => ENNReal.ofReal (‖y‖/(4*q u^3))) y) = _
          rw [lintegral_indicator hAm]
          simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (norm_nonneg _)]
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hscale n (2*q u) (mul_pos two_pos hpos),
            ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
          ac_rfl
    have hpdf {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
        ENNReal.ofReal ((2*q u)^(d+1)/(4*q u^3)) = C * betaPDF α α u := by
      have hpower : q u^(d+1) / q u^3 = u^(α-1)*(1-u)^(α-1) := by
        rw [← Real.mul_rpow hu.1.le (sub_nonneg.2 hu.2.le), ← hq2 hu,
          ← Real.rpow_natCast_mul (hq hu).le, ← Real.rpow_natCast (q u) (d+1),
          ← Real.rpow_natCast (q u) 3, ← Real.rpow_sub (hq hu)]
        congr 1
        dsimp [α, D]
        push_cast
        ring
      rw [betaPDF_of_pos_lt_one hu.1 hu.2]
      dsimp only [C]
      have hbpos := beta_pos hα hα
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^(d+1)/4 * beta α α)]
      congr 1
      rw [mul_pow]
      calc
        _ = (2:ℝ)^(d+1)/4 * (q u^(d+1)/q u^3) := by ring
        _ = _ := by rw [hpower]; field_simp [(beta_pos hα hα).ne']
    rw [hsplit d i, hswap]
    have hpdfInt : (∫⁻ u in I, betaPDF α α u) = ∫⁻ u in Set.Iic t, betaPDF α α u := by
      change (∫⁻ u in Set.Ioo 0 1 ∩ Set.Iic t, betaPDF α α u) = _
      rw [← Measure.restrict_restrict measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro u
      by_cases hu : u ∈ Set.Ioo (0:ℝ) 1
      · simp [hu]
      · simp [hu, betaPDF_eq, show ¬ (0 < u ∧ u < 1) from hu]
    have hpI := setLIntegral_congr_fun (μ := volume) (f := fun u => ENNReal.ofReal ((2*q u)^(d+1)/(4*q u^3))*J) (g := fun u => C * betaPDF α α u * J) hIm (fun u hu => congrArg
      (fun v => v * J) (hpdf hu.1))
    change _ * (_ * (∫⁻ u in I, ENNReal.ofReal ((2*q u)^(d+1)/(4*q u^3)) * J)) = _
    rw [hpI]
    have hmβ : Measurable (betaPDF α α) := (measurable_betaPDFReal α α).ennreal_ofReal
    simp_rw [show ∀ u, C * betaPDF α α u * J = (C*J)*betaPDF α α u by intro u; ac_rfl]
    rw [lintegral_const_mul _ hmβ, hpdfInt]
    dsimp only [K]
    simp only [mul_assoc]
    rfl

  have hleft : μ.map (g e) (Set.Iic 1) = 1 := by
    rw [Measure.map_apply (hg e) measurableSet_Iic]
    have hae : ∀ᵐ z ∂μ, z ∈ (g e) ⁻¹' Set.Iic 1 := by
      filter_upwards [hs] with z hz
      change (inner ℝ e z + 1)/2 ≤ 1
      have h := real_inner_le_norm e z
      rw [he,hz,one_mul] at h
      linarith
    exact (measure_congr (ae_eq_univ.mpr hae)).trans measure_univ
  haveI : IsProbabilityMeasure (betaMeasure α α) := isProbabilityMeasureBeta hα hα
  have hr : betaMeasure α α (Set.Iic 1) = 1 := by
    rw [← measure_univ (μ := betaMeasure α α), betaMeasure, withDensity_apply _ measurableSet_Iic,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ Set.Iic (1:ℝ)
    · simp [hu]
    · simp [hu, betaPDF_eq_zero_of_one_le (le_of_not_ge hu)]
  have hk := hCDF 1
  rw [hleft, hr, mul_one] at hk
  apply Measure.ext_of_Iic
  intro t
  simpa only [← hk, one_mul] using hCDF t

end ContrastiveDuality
