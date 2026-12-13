-- Prove2me | solution 1 for KLP2012.Bridges.causalZeroExtendedDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:52:13.960813+00:00
-- url     : https://prove2.me/submissions/70c9e63a-0381-4aa3-ada6-8c043a0d04ba

import Mathlib
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section

theorem solution (K G D : ℝ → ℝ) (hKm : Measurable K) (hKn : ∀ x,0≤K x)
    (hKmon : MonotoneOn K (Ici 0)) (hGm : Measurable G) (hDm : Measurable D)
    (h0 : ∀ y≤0,G y=0) (hD0 : ∀ y<0,D y=0)
    (hLip : ∀ t>0,∃ C : ℝ≥0,LipschitzOnWith C G (Iic t))
    (hD : ∀ t>0,HasDerivAt G (D t) t) (x : ℝ) :
    HasDerivAt (fun a=>∫ y in Ioi (0:ℝ), K y*G (a-y))
      (∫ y in Ioi (0:ℝ),K y*D (x-y)) x := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let R := max (x+1) 1
  have hR : 0<R := zero_lt_one.trans_le (le_max_right _ _)
  have hxR : x<R := (lt_add_one _).trans_le (le_max_left _ _)
  obtain ⟨C,hC⟩ := hLip R hR
  let f (z y : ℝ) := K y*G (z-y)
  let L (z : ℝ) := ∫ y,f z y ∂μ
  let M : ℝ → ℝ := (Ioc (0:ℝ) R).indicator (fun _ : ℝ=>K R*(C:ℝ))
  have hb (y : ℝ) (hy : 0<y) (hR' : y≤R) : K y≤K R :=
    hKmon hy.le hR.le hR'
  have hB (u v : ℝ) (hu : u≤R) (hv : v≤R) : |G u-G v| ≤ C*|u-v| := by
    simpa only [Real.dist_eq] using hC.dist_le_mul (x:=u) (y:=v) hu hv
  have hG0 : G 0=0 := h0 _ le_rfl
  have hi (z : ℝ) (hz : z≤R) : Integrable (f z) μ := by
    have hBnd : Integrable ((Ioc 0 R).indicator (fun _ : ℝ=>K R*C*R)) μ :=
      ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))).restrict
    have hm : Measurable (f z) := hKm.mul (hGm.comp (measurable_const.sub measurable_id))
    apply hBnd.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
    have hy0 : 0<y := hy
    by_cases hyR : y≤R
    · have hz' : z-y≤R := by linarith
      have hG : |G (z-y)|≤C*R := by
        by_cases H : 0≤z-y
        · have K' := hB (z-y) 0 hz' hR.le
          rw [hG0,sub_zero,sub_zero,abs_of_nonneg H] at K'
          exact K'.trans (mul_le_mul_of_nonneg_left hz' C.2)
        · rw [h0 _ (le_of_not_ge H),abs_zero]
          positivity
      rw [indicator_of_mem (show y∈Ioc (0:ℝ) R from ⟨hy0,hyR⟩)]
      change ‖K y*G (z-y)‖≤K R*C*R
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hKn y),mul_assoc]
      exact mul_le_mul (hb y hy0 hyR) hG (abs_nonneg _) (hKn R)
    · have hZZ : z-y≤0 := by linarith
      rw [indicator_of_notMem (fun h=>hyR h.2)]
      simp [f,h0 _ hZZ]
  have hMi : Integrable M μ := by
    have H : IntegrableOn (fun _ : ℝ=>K R*(C:ℝ)) (Ioc (0:ℝ) R) :=
      integrableOn_const measure_Ioc_lt_top.ne
    exact ((integrable_indicator_iff measurableSet_Ioc).2 H).restrict
  let S (z y : ℝ) := K y*slope G (x-y) (z-y)
  have hmS (z : ℝ) : AEStronglyMeasurable (S z) μ := by
    unfold S
    simp_rw [slope_fun_def_field]
    fun_prop
  have hLIM : Tendsto (fun z=>∫ y,S z y ∂μ) (𝓝[≠] x) (𝓝 (∫ y,K y*D (x-y) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence M
    · exact Eventually.of_forall hmS
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxR),self_mem_nhdsWithin] with z hz hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
      have hzy : z-y≤R := by linarith [mem_Ioi.mp hy,mem_Iio.mp hz]
      have hxy : x-y≤R := by linarith [mem_Ioi.mp hy]
      have hne : z-x≠0 := sub_ne_zero.mpr (by simpa using hn)
      by_cases hyR : y≤R
      · have H := hB (z-y) (x-y) hzy hxy
        simp only [show z-y-(x-y)=z-x by ring] at H
        have hD' : |(G (z-y)-G (x-y))/(z-x)|≤C := by
          rw [abs_div,div_le_iff₀ (abs_pos.mpr hne)]
          exact H
        rw [show M y=K R*C from indicator_of_mem (show y∈Ioc (0:ℝ) R from ⟨hy,hyR⟩) _]
        dsimp only [S]
        rw [slope_fun_def_field]
        change ‖K y*((G (z-y)-G (x-y))/(z-y-(x-y)))‖≤_
        rw [show z-y-(x-y)=z-x by ring,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hKn y)]
        exact mul_le_mul (hb y hy hyR) hD' (abs_nonneg _) (hKn R)
      · have hGx : G (x-y)=0 := h0 _ (by linarith)
        have hGz : G (z-y)=0 := h0 _ (by linarith [mem_Iio.mp hz])
        simp [S,M,slope_fun_def_field,hGx,hGz,indicator_of_notMem (fun h : y∈Ioc 0 R=>hyR h.2)]
    · exact hMi
    · filter_upwards [μ.ae_ne x] with y hy
      have ht : Tendsto (fun z : ℝ=>z-y) (𝓝[≠] x) (𝓝[≠] (x-y)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_id.sub continuous_const).tendsto x).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        intro H
        apply hz
        change z-y=x-y at H
        change z=x
        linarith only [H]
      have hd : HasDerivAt G (D (x-y)) (x-y) := by
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr (Ne.symm hy)) with h|h
        · rw [hD0 _ h]
          apply (hasDerivAt_const (x-y) (0:ℝ)).congr_of_eventuallyEq
          filter_upwards [Iio_mem_nhds h] with z hz
          exact h0 z (mem_Iio.mp hz).le
        · exact hD _ h
      exact tendsto_const_nhds.mul (hd.tendsto_slope.comp ht)
  change HasDerivAt L _ x
  rw [hasDerivAt_iff_tendsto_slope]
  refine hLIM.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxR)] with z hz
  rw [slope_fun_def_field]
  dsimp only [S,L]
  have eq (y : ℝ) : K y*slope G (x-y) (z-y) = (f z y-f x y)/(z-x) := by
    rw [slope_fun_def_field]
    change K y*((G (z-y)-G (x-y))/(z-y-(x-y)))=_
    rw [show z-y-(x-y)=z-x by ring]
    dsimp only [f]; ring
  simp_rw [eq]
  rw [integral_div,integral_sub (hi z (mem_Iio.mp hz).le) (hi x hxR.le)]
