-- Prove2me | solution 1 for Loeffen2009.lemma5
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:27:30.622587+00:00
-- url     : https://prove2.me/submissions/edd85b20-87ae-4652-826e-f331d49e61b8

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
import Theorems.hex_43.hex_49.Thm_AvramDividend_Classical_unbounded_tilted_positive_monotone
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_89.hex_d0.Thm_Loeffen2008_Bridges_bvOriginFromSlopeNoStanding
import Theorems.hex_83.hex_04.Thm_Renaud2019_Parisian_Bridges_bvWeightedGap
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

private theorem analyticValue_intervention
    (W : ℝ → ℝ) (β : ℝ) (hβ : 0 < β) (a b : ℝ)
    (hW : MonotoneOn W (Ici 0))
    (hp : (a, b) ∈ Loeffen2009.minimisers W β)
    (hgap : W a < W b) :
    ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      x - y - β ≤ Loeffen2009.analyticValue W β a b x -
        Loeffen2009.analyticValue W β a b y := by
  obtain ⟨⟨ha, hab⟩, hmin⟩ := hp
  change 0 ≤ a at ha
  change a + β < b at hab
  let r := Loeffen2009.ratio W β (a, b)
  have hlength : 0 < b - a - β := by linarith
  have hr : 0 < r := div_pos (sub_pos.mpr hgap) hlength
  have hjoin : W b / r = b - a - β + W a / r := by
    have hmul : r * (b - a - β) = W b - W a :=
      (div_mul_cancel₀ _ hlength.ne')
    have hscaled : (W b - W a) / r = b - a - β :=
      (div_eq_iff hr.ne').mpr (by linarith only [hmul, mul_comm (b - a - β) r])
    rw [sub_div] at hscaled
    linarith
  have hscaled : ∀ u v : ℝ, 0 ≤ v → v ≤ u →
      u - v - β ≤ W u / r - W v / r := by
    intro u v hv hvu
    rw [← sub_div]
    by_cases hcost : 0 < u - v - β
    · have hdom : (v, u) ∈ Loeffen2009.domain β := ⟨hv, by change v + β < u; linarith⟩
      have hratio : r ≤ (W u - W v) / (u - v - β) := hmin (v, u) hdom
      have hmul := (le_div_iff₀ hcost).mp hratio
      exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hmul)
    · have hnum : 0 ≤ W u - W v := sub_nonneg.mpr (hW hv (hv.trans hvu) hvu)
      exact (le_of_not_gt hcost).trans (div_nonneg hnum hr.le)
  have hlower : ∀ z : ℝ, 0 ≤ z → z ≤ b →
      Loeffen2009.analyticValue W β a b z = W z / r := by
    intro z hz hzb
    simp [Loeffen2009.analyticValue, not_lt.mpr hz, hzb, r]
  have hupper : ∀ z : ℝ, 0 ≤ z → b < z →
      Loeffen2009.analyticValue W β a b z = z - b + W b / r := by
    intro z hz hbz
    simp only [Loeffen2009.analyticValue, if_neg (not_lt.mpr hz), if_neg (not_le.mpr hbz)]
    change z - a - β + W a / r = z - b + W b / r
    rw [hjoin]
    ring
  intro x y hy hyx
  have hx := hy.trans hyx
  by_cases hxb : x ≤ b
  · rw [hlower x hx hxb, hlower y hy (hyx.trans hxb)]
    exact hscaled x y hy hyx
  · rw [hupper x hx (lt_of_not_ge hxb)]
    by_cases hyb : y ≤ b
    · rw [hlower y hy hyb]
      linarith [hscaled b y hy hyb]
    · rw [hupper y hy (lt_of_not_ge hyb)]
      linarith

/-- Positive discount makes the scale function strictly increasing in the BV case.
The renewal equation follows from the weighted jump-gap identity and Laplace uniqueness. -/
private theorem strictMono_scale_of_bv
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hBV : X.BoundedVariation) : StrictMonoOn W (Ioi 0) := by
  have hd : 0 < X.drift := lt_of_not_ge fun h => hX ⟨hBV, Or.inl h⟩
  have hW0 : 0 < W 0 := by
    have h := Loeffen2008.Bridges.bvOriginFromSlopeNoStanding X hX hBV q W hW
    exact pos_of_mul_pos_right (show 0 < X.drift * W 0 by rw [h]; exact zero_lt_one) hd.le
  obtain ⟨t₀, _, hlarge⟩ := p2m81_bv_driftpos_eventual_psi_above_no_standing_public X q hq hd hBV
  let b := max 1 t₀
  let J (x : ℝ) := ∫ y in Iio (0 : ℝ), W x - W (x + y) ∂X.ν
  let F (x : ℝ) := q * W x + J x
  let G (x : ℝ) := 1 + ∫ z in (0 : ℝ)..x, F z
  have hLap (t : ℝ) (ht : b ≤ t) :
      IntegrableOn (fun x => Real.exp (-(t * x)) * F x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-(t * x)) * F x) =
        (q + (X.drift * t - X.ψ t)) * (X.ψ t - q)⁻¹ := by
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have hqt := hlarge t ((le_max_right _ _).trans ht)
    obtain ⟨hWI, hWT⟩ := hW.2.2.2.2 t ht0 hqt
    obtain ⟨hJI, hJT⟩ := Renaud2019.Parisian.Bridges.bvWeightedGap X q W hW hBV t ht1 hqt
    have hsplit : (fun x => Real.exp (-(t * x)) * F x) =
        (fun x => q * (Real.exp (-(t * x)) * W x) + Real.exp (-(t * x)) * J x) := by
      funext x
      dsimp [F]
      ring
    rw [hsplit]
    refine ⟨(hWI.const_mul q).add hJI, ?_⟩
    rw [integral_add (hWI.const_mul q) hJI, integral_const_mul, hWT, hJT]
    ring
  have hFI (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable F volume 0 x := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2
    have hi := (hLap b le_rfl).1.mono_set (show Ioc (0 : ℝ) x ⊆ Ioi 0 from Ioc_subset_Ioi_self)
    have he : ContinuousOn (fun y : ℝ => Real.exp (b * y)) (Icc (0 : ℝ) x) :=
      Continuous.continuousOn (by fun_prop)
    have hu := IntegrableOn.continuousOn_mul_of_subset he hi isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self
    have heq : (fun y => Real.exp (b * y) * (Real.exp (-(b * y)) * F y)) = F := by
      funext y
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [heq] at hu
  have hGc : ContinuousOn G (Ioi 0) := by
    apply ContinuousOn.const_add
    intro x hx
    have hx' : 0 < x := hx
    have hright : x < x + 1 := lt_add_of_pos_right x zero_lt_one
    have htop : 0 ≤ x + 1 := hx'.le.trans hright.le
    have hc := intervalIntegral.continuousOn_primitive_interval' (hFI (x + 1) htop)
      (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 (x + 1))
    rw [uIcc_of_le htop] at hc
    exact ((hc x ⟨hx'.le, hright.le⟩).continuousAt (Icc_mem_nhds hx' hright)).continuousWithinAt
  have hrenew : ∀ x : ℝ, 0 < x → X.drift * W x = G x := by
    apply continuousOn_Ioi_eq_of_laplace_eq_signed (fun x => X.drift * W x) G b
      (continuousOn_const.mul (hW.2.2.1.mono Ioi_subset_Ici_self)) hGc
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht.le)
    have hqt := hlarge t ((le_max_right _ _).trans ht.le)
    obtain ⟨hWI, hWT⟩ := hW.2.2.2.2 t ht0.le hqt
    obtain ⟨hFI', hFT⟩ := hLap t ht.le
    obtain ⟨hPI, hPT⟩ := positive_laplace_interval_primitive_real F t ht0 hFI'
    have hCI : IntegrableOn (fun x => Real.exp (-(t * x))) (Ioi (0 : ℝ)) := by
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos ht0) 0
    have hCT : (∫ x in Ioi (0 : ℝ), Real.exp (-(t * x))) = 1 / t := by
      rw [show (fun x => Real.exp (-(t * x))) = (fun x => Real.exp (-t * x)) from
        funext fun x => by rw [neg_mul], integral_exp_mul_Ioi (neg_neg_of_pos ht0)]
      simp
    have hleft (x : ℝ) : Real.exp (-t * x) * (X.drift * W x) =
        X.drift * (Real.exp (-(t * x)) * W x) := by rw [neg_mul]; ring
    have hright (x : ℝ) : Real.exp (-t * x) * G x =
        Real.exp (-(t * x)) + Real.exp (-(t * x)) * (∫ z in (0 : ℝ)..x, F z) := by
      rw [neg_mul]
      simp [G, mul_add]
    simp only [hleft, hright]
    refine ⟨hWI.const_mul _, hCI.add hPI, ?_⟩
    rw [integral_const_mul, integral_add hCI hPI, hPT, hCT, hWT, hFT]
    field_simp [ht0.ne', (sub_pos.mpr hqt).ne']
    ring
  have hmono : Monotone W := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · exact hW.2.2.2.1 hx (hx.trans hxy) hxy
    · rw [hW.1 x (lt_of_not_ge hx)]
      by_cases hy : 0 ≤ y
      · exact hW.2.1 y hy
      · rw [hW.1 y (lt_of_not_ge hy)]
  have hF (x : ℝ) (hx : 0 ≤ x) : q * W 0 ≤ F x := by
    have hJ : 0 ≤ J x := setIntegral_nonneg measurableSet_Iio fun y hy =>
      sub_nonneg.mpr (hmono (add_le_of_nonpos_right hy.le))
    exact (mul_le_mul_of_nonneg_left (hmono hx) hq.le).trans (le_add_of_nonneg_right hJ)
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hI := (hFI x hx'.le).symm.trans (hFI y hy'.le)
  have hstep : 0 < ∫ z in x..y, F z := by
    have hbound := intervalIntegral.integral_mono_on hxy.le
      (intervalIntegrable_const (c := q * W 0) (μ := volume) (a := x) (b := y)) hI
      (fun z hz => hF z (hx'.le.trans hz.1))
    rw [intervalIntegral.integral_const] at hbound
    exact (mul_pos (sub_pos.mpr hxy) (mul_pos hq hW0)).trans_le hbound
  have hdiff := intervalIntegral.integral_add_adjacent_intervals (hFI x hx'.le) hI
  have hmul : X.drift * W x < X.drift * W y := by
    have hxEq := hrenew x hx'
    have hyEq := hrenew y hy'
    dsimp [G] at hxEq hyEq
    linarith
  exact lt_of_mul_lt_mul_left hmul hd.le

private theorem strictMono_scale_positive
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    StrictMonoOn W (Ioi 0) := by
  by_cases hBV : X.BoundedVariation
  · exact strictMono_scale_of_bv X hX q hq W hW hBV
  · obtain ⟨hpos, φ, hφ, hmono⟩ := unbounded_tilted_positive_monotone X q hq W hW hBV
    intro x hx y hy hxy
    have hE : Real.exp (-φ * y) < Real.exp (-φ * x) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hφ))
    have hcmp := (mul_lt_mul_of_pos_right hE (hpos x hx)).trans_le (hmono hx hy hxy.le)
    exact lt_of_mul_lt_mul_left hcmp (Real.exp_nonneg _)

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (_hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (p : ℝ × ℝ) (hp : p ∈ Loeffen2009.minimisers W β) :
    ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      x-y-β ≤ Loeffen2009.analyticValue W β p.1 p.2 x -
        Loeffen2009.analyticValue W β p.1 p.2 y := by
  have ⟨ha, hab⟩ : 0 ≤ p.1 ∧ p.1 + β < p.2 := hp.1
  let m := (p.1 + p.2) / 2
  have ham : p.1 ≤ m := by dsimp [m]; linarith
  have hm : 0 < m := by dsimp [m]; linarith
  have hmb : m < p.2 := by dsimp [m]; linarith
  have hWmono := hW.2.2.2.1
  have hgap := (hWmono ha hm.le ham).trans_lt
    (strictMono_scale_positive X hX q hq W hW hm (hm.trans hmb) hmb)
  exact analyticValue_intervention W β hβ p.1 p.2 hWmono hp hgap
