-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_finite_cap_clip_candidate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:09:21.415169+00:00
-- url     : https://prove2.me/submissions/470a13dd-df2f-49e0-abe7-ebbacbd49148

import Mathlib
import Theorems.hex_a4.hex_67.Thm_AvramDividend_Classical_avram_wave5_04b_positive_ennreal_cap_extension_global_secant
import Theorems.hex_39.hex_b5.Thm_AvramDividend_Classical_avram_locmoll_clip_monotone_excess
import Theorems.hex_3b.hex_71.Thm_AvramDividend_Classical_avram_locmoll_monotone_positive_C2_generator_integrable
import Theorems.hex_8f.hex_73.Thm_AvramDividend_Classical_generator_boundary_left_order_of_matching_jets
import Theorems.hex_de.hex_1c.Thm_AvramDividend_Classical_avram_wave4_04_cap_linear_extension_source_generator_eq_interior
import Theorems.hex_76.hex_78.Thm_AvramDividend_Classical_avram_wave4_04_cap_linear_extension_source_generatorIntegrable_iff
import Theorems.hex_21.hex_2e.Thm_AvramDividend_Classical_avram_locmoll_concave_transform_generator_upper
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Smoothly truncate the excess above unit dividend slope. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 ≤ q) (w : ℝ → ℝ) (c b : ℝ)
    (hc : 0 < c) (hb : c/2 ≤ b) (hbc : b < c)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w (Ioo 0 c))
    (hw_gen : ∀ y ∈ Ioo (0:ℝ) c,
      X.GeneratorIntegrable w y ∧ X.generator w y-q*w y ≤ 0)
    (hw_grad : ∀ y ∈ Ioo (0:ℝ) c, 1 ≤ deriv w y)
    (K : ℝ) (hK : 0 ≤ K)
    (hl : ∀ y : ℝ, c/2 ≤ y → X.GeneratorIntegrable (fun t => max 0 t) y ∧
      X.generator (fun t => max 0 t) y-q*max 0 y ≤ K) :
    ∃ V : ℝ → ℝ, ContDiffOn ℝ 2 V (Ioi 0) ∧ Monotone V ∧
      (∀ y, 0 ≤ V y) ∧ (∀ y < 0, V y = 0) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v-u ≤ V v-V u) ∧
      (∀ y : ℝ, y ≤ c → V y ≤ w y ∧ w y-V y ≤ w c-c-(w b-b)) ∧
      (∀ y : ℝ, 0 < y → X.GeneratorIntegrable V y ∧
        X.generator V y-q*V y ≤ if y ≤ b then 0 else K) := by
  let C := ENNReal.ofReal c
  have hC : 0 < C := ENNReal.ofReal_pos.mpr hc
  have hCfin : C ≠ ⊤ := ENNReal.ofReal_ne_top
  let U : ℝ → ℝ := fun y => if y ≤ c then w y else w c+(y-c)
  let l : ℝ → ℝ := fun y => max 0 y
  let e : ℝ → ℝ := fun y => U y-l y
  have hsm : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C} :=
    (hw_smooth.of_le (by norm_num)).mono (fun y hy =>
      ⟨hy.1,(ENNReal.ofReal_lt_ofReal_iff hc).mp hy.2⟩)
  have hsec := avram_wave5_04b_positive_ennreal_cap_extension_global_secant C hC w U
    hw_cont hsm (fun y hy hyc => hw_grad y ⟨hy,(ENNReal.ofReal_lt_ofReal_iff hc).mp hyc⟩)
    (fun h => (hCfin h).elim) (by intro _ y; simp [C,U,Real.toNNReal_of_nonneg,hc.le])
  have hzero (y : ℝ) (hy : y < 0) : U y = 0 := by
    simp [U,hy.le.trans hc.le,hw_neg y hy]
  have hU0 : 0 ≤ U 0 := by simpa [U,hc.le] using hw0
  have hezero (y : ℝ) (hy : y < 0) : e y = 0 := by
    simp [e,hzero y hy,l,max_eq_left hy.le]
  have he0 : 0 ≤ e 0 := by simpa [e,l] using hU0
  have hesec (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : e u ≤ e v := by
    have h := hsec u v hu huv
    dsimp [e,l]
    rw [max_eq_right hu,max_eq_right (hu.trans huv)]
    linarith
  have hem : Monotone e := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · exact hesec u v hu huv
    · rw [hezero u (lt_of_not_ge hu)]
      by_cases hv : 0 ≤ v
      · exact he0.trans (hesec 0 v le_rfl hv)
      · rw [hezero v (lt_of_not_ge hv)]
  have hen (y : ℝ) : 0 ≤ e y := by
    by_cases h : 0 ≤ y
    · exact he0.trans (hem h)
    · rw [hezero y (lt_of_not_ge h)]
  have hUlocal (y : ℝ) (hy : y < c) : U =ᶠ[𝓝 y] w := by
    filter_upwards [Iio_mem_nhds hy] with t ht
    exact if_pos ht.le
  have hllocal (y : ℝ) (hy : 0 < y) : l =ᶠ[𝓝 y] id := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact max_eq_right ht.le
  have helocal (y : ℝ) (hy : y ∈ Ioo (0:ℝ) c) :
      e =ᶠ[𝓝 y] fun t => w t-t := by
    filter_upwards [hUlocal y hy.2,hllocal y hy.1] with t h1 h2
    change U t-l t = w t-t
    rw [h1,h2]; rfl
  have hes : ContDiffOn ℝ 2 e (Ioo 0 c) := by
    intro y hy
    exact (((hw_smooth.contDiffAt (Ioo_mem_nhds hy.1 hy.2)).sub
      contDiffAt_id).congr_of_eventuallyEq (helocal y hy)).contDiffWithinAt
  have hflat (y : ℝ) (hy : c ≤ y) : e y = e c := by
    have hy0 := hc.le.trans hy
    rcases hy.eq_or_lt with rfl|h
    · rfl
    · simp [e,U,l,max_eq_right hy0,max_eq_right hc.le,not_le_of_gt h]
      ring
  have hcont : ContinuousAt e c := by
    have hmin : ContinuousAt (fun t : ℝ => min t c) c := continuous_id.min continuous_const |>.continuousAt
    have hwc : ContinuousAt w c := (hw_cont c hc.le).continuousAt (Ici_mem_nhds hc)
    have hcw : ContinuousAt (fun t : ℝ => w t-t) (min c c) := by
      rw [min_self]
      exact hwc.sub continuousAt_id
    have hcomp : ContinuousAt (fun t => w (min t c)-min t c) c :=
      ContinuousAt.comp (f := fun t : ℝ => min t c) hcw hmin
    have hEq : e =ᶠ[𝓝 c] fun t => w (min t c)-min t c := by
      filter_upwards [Ioi_mem_nhds hc] with t ht
      have ht0 : 0 < t := ht
      rcases le_total t c with h|h
      · simp [e,U,l,h,max_eq_right ht0.le,min_eq_left h]
      · rw [hflat t h,min_eq_right h]
        simp [e,U,l,max_eq_right hc.le]
    exact hcomp.congr hEq.symm
  let b' := (b+c)/2
  have hb' : 0 < b' := by dsimp [b']; linarith
  have hbb' : b < b' := by dsimp [b']; linarith
  have hb'c : b' < c := by dsimp [b']; linarith
  obtain ⟨φ,hφ,hφ0,hder,h2,htan,hcomp,hid,hbounds,⟨d,B,hdb,hdc,hB⟩⟩ :=
    avram_locmoll_clip_monotone_excess e b' c hb' hb'c hem hen hes hcont hflat
  let V : ℝ → ℝ := fun y => l y+φ (e y)
  have hφm : Monotone φ := monotone_of_deriv_nonneg (hφ.differentiable (by norm_num)) (fun t => (hder t).1)
  have hvm : Monotone V := fun u v huv =>
    add_le_add (max_le_max le_rfl huv) (hφm (hem huv))
  have hvn (y : ℝ) : 0 ≤ V y := add_nonneg (le_max_left _ _) (hbounds y).1
  have hvz (y : ℝ) (hy : y < 0) : V y = 0 := by
    simp [V,l,max_eq_left hy.le,hezero y hy,hφ0]
  have hvs : ContDiffOn ℝ 2 V (Ioi 0) := by
    intro y hy
    have hly : ContDiffAt ℝ 2 l y :=
      contDiffAt_id.congr_of_eventuallyEq (hllocal y hy)
    exact hly.contDiffWithinAt.add (hcomp y hy)
  have hVsec (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : v-u ≤ V v-V u := by
    have h := hφm (hem huv)
    dsimp [V,l]
    rw [max_eq_right hu,max_eq_right (hu.trans huv)]
    linarith
  have hVeq (y : ℝ) (hy : y ≤ b') : V y = U y := by
    dsimp [V,e]
    rw [show φ (U y-l y)=U y-l y from hid y hy]
    ring
  have hVleft (y : ℝ) (hy : y ≤ c) : V y ≤ w y ∧ w y-V y ≤ w c-c-(w b-b) := by
    have h := hbounds y
    have hec : e c = w c-c := by simp [e,U,l,max_eq_right hc.le]
    have heb : e b = w b-b := by simp [e,U,l,hbc.le,max_eq_right (by linarith : 0 ≤ b)]
    have hey : e y = w y-l y := by simp [e,U,hy]
    have hbb := hem hbb'.le
    rw [hec] at h
    rw [heb] at hbb
    dsimp [V]
    rw [hey]
    rw [hey] at h
    constructor <;> linarith [h.2.1,h.2.2]
  have hSecond (f : ℝ → ℝ) (y : ℝ) : iteratedDeriv 2 f y = deriv (deriv f) y := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  refine ⟨V,hvs,hvm,hvn,hvz,hVsec,hVleft,?_⟩
  intro y hy
  have hVI := avram_locmoll_monotone_positive_C2_generator_integrable X V hvm hvn hvs y hy
  refine ⟨hVI,?_⟩
  by_cases hby : y ≤ b
  · have hyb' := hby.trans_lt hbb'
    have hyc := hyb'.trans hb'c
    have hlocal : V =ᶠ[𝓝 y] w := by
      filter_upwards [Iio_mem_nhds hyb'] with t ht
      rw [hVeq t ht.le]
      exact if_pos (ht.le.trans hb'c.le)
    have hleft : ∀ z ≤ y, V z = w z := by
      intro z hz
      rw [hVeq z (hz.trans hyb'.le)]
      exact if_pos (hz.trans hyc.le)
    have hd := hlocal.deriv_eq
    have hdd : iteratedDeriv 2 V y = iteratedDeriv 2 w y := by
      rw [hSecond,hSecond,hlocal.deriv.deriv_eq]
    have hw := hw_gen y ⟨hy,hyc⟩
    have h := generator_boundary_left_order_of_matching_jets X V w y
      (fun z hz => (hleft z hz).le) (hleft y le_rfl) hd hdd hVI hw.1
    rw [if_pos hby,hleft y le_rfl]
    linarith [hw.2]
  · have hby' : b < y := lt_of_not_ge hby
    have hly := hl y (hb.trans hby'.le)
    rw [if_neg hby]
    by_cases hyc : y < c
    · have hU := (hw_smooth.contDiffAt (Ioo_mem_nhds hy hyc)).congr_of_eventuallyEq (hUlocal y hyc)
      have hld : ContDiffAt ℝ 2 l y := contDiffAt_id.congr_of_eventuallyEq (hllocal y hy)
      have hUgen : X.generator U y = X.generator w y :=
        avram_wave4_04_cap_linear_extension_source_generator_eq_interior X w c y hyc
      have hUi : X.GeneratorIntegrable U y :=
        (avram_wave4_04_cap_linear_extension_source_generatorIntegrable_iff X w c y hyc).mpr (hw_gen y ⟨hy,hyc⟩).1
      have h := avram_locmoll_concave_transform_generator_upper X q hq U l φ y
        hU hld hφ (by rw [hφ0]) htan h2 hUi hly.1 hVI
      have hUw : U y = w y := if_pos hyc.le
      change X.generator V y-q*V y ≤ deriv φ (e y)*(X.generator U y-q*U y) +
        (1-deriv φ (e y))*(X.generator l y-q*l y) at h
      have hres : X.generator U y-q*U y = X.generator w y-q*w y := by rw [hUgen,hUw]
      rw [hres] at h
      have ha := hder (e y)
      have hW := mul_nonpos_of_nonneg_of_nonpos ha.1 (hw_gen y ⟨hy,hyc⟩).2
      have hL := mul_le_mul_of_nonneg_left hly.2 (sub_nonneg.mpr ha.2)
      have hK' := mul_le_mul_of_nonneg_right (by linarith [ha.1] : 1-deriv φ (e y) ≤ 1) hK
      change X.generator V y-q*V y ≤ deriv φ (e y)*(X.generator w y-q*w y) +
        (1-deriv φ (e y))*(X.generator l y-q*l y) at h
      change (1-deriv φ (e y))*(X.generator l y-q*l y) ≤ _ at hL
      exact h.trans (by linarith only [hW,hL,hK'])
    · have hdy : d < y := hdc.trans_le (le_of_not_gt hyc)
      have hB0 : 0 ≤ B := by rw [← hB y hdy.le]; exact (hbounds y).1
      let L : ℝ → ℝ := fun z => l z+B
      have hlocal : V =ᶠ[𝓝 y] L := by
        filter_upwards [Ioi_mem_nhds hdy] with t ht
        simp [V,L,hB t ht.le]
      have hleft (z : ℝ) (hz : z ≤ y) : V z ≤ L z := by
        have h := hφm (hem hz)
        rw [hB y hdy.le] at h
        exact add_le_add_right h _
      have h1 : deriv L y = deriv l y := by
        exact deriv_add_const B
      have h2' : iteratedDeriv 2 L y = iteratedDeriv 2 l y := by
        rw [hSecond,hSecond]
        have hh : deriv L = deriv l := by
          funext t
          exact deriv_add_const B
        rw [hh]
      have hJ : SpectrallyNegativeLevy.generatorIntegrand L y =
          SpectrallyNegativeLevy.generatorIntegrand l y := by
        funext z
        unfold SpectrallyNegativeLevy.generatorIntegrand
        rw [h1]
        dsimp [L]
        ring
      have hLi : X.GeneratorIntegrable L y := by
        unfold SpectrallyNegativeLevy.GeneratorIntegrable
        rw [hJ]
        exact hly.1
      have hG : X.generator L y = X.generator l y := by
        unfold SpectrallyNegativeLevy.generator
        rw [hJ,h1,h2']
      have hv2 : iteratedDeriv 2 V y = iteratedDeriv 2 L y := by
        rw [hSecond,hSecond,hlocal.deriv.deriv_eq]
      have h := generator_boundary_left_order_of_matching_jets X V L y
        hleft hlocal.eq_of_nhds hlocal.deriv_eq hv2 hVI hLi
      rw [hG] at h
      rw [hlocal.eq_of_nhds]
      dsimp [L,l]
      linarith [hly.2,mul_nonneg hq hB0]
