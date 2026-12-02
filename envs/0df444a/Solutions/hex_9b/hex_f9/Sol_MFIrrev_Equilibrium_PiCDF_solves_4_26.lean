-- Prove2me | solution 1 for MFIrrev.Equilibrium.PiCDF_solves_4_26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:37:08.098456+00:00
-- url     : https://prove2.me/submissions/ac1876ea-a2e6-402f-9bb8-260ae4c3b65a

import Mathlib
import Definitions.hex_93.hex_c4.Def_MFIrrev_Equilibrium_Analytic

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevPiODE
open MFIrrev.Equilibrium

/-- two-exponential sum `c₁e^{k₁(z-s)} + c₂e^{k₂(z-s)} + d` -/
noncomputable def es (c1 k1 c2 k2 d s z : ℝ) : ℝ :=
  c1 * Real.exp (k1 * (z - s)) + c2 * Real.exp (k2 * (z - s)) + d

lemma es_hasDerivAt (c1 k1 c2 k2 d s z : ℝ) :
    HasDerivAt (es c1 k1 c2 k2 d s) (es (c1 * k1) k1 (c2 * k2) k2 0 s z) z := by
  have h1 : HasDerivAt (fun z => k1 * (z - s)) k1 z := by
    have := ((hasDerivAt_id' z).sub_const s).const_mul k1
    rwa [mul_one] at this
  have h2 : HasDerivAt (fun z => k2 * (z - s)) k2 z := by
    have := ((hasDerivAt_id' z).sub_const s).const_mul k2
    rwa [mul_one] at this
  have := (((h1.exp).const_mul c1).add ((h2.exp).const_mul c2)).add_const d
  exact this.congr_deriv (by simp only [es]; ring)

lemma es_deriv (c1 k1 c2 k2 d s : ℝ) :
    deriv (es c1 k1 c2 k2 d s) = es (c1 * k1) k1 (c2 * k2) k2 0 s :=
  funext fun z => (es_hasDerivAt c1 k1 c2 k2 d s z).deriv

lemma es_contDiff (c1 k1 c2 k2 d s : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (es c1 k1 c2 k2 d s) := by
  unfold es; fun_prop

lemma es_tendsto (c1 k1 c2 k2 d s : ℝ) (h1 : k1 < 0) (h2 : k2 < 0) :
    Tendsto (es c1 k1 c2 k2 d s) atTop (𝓝 d) := by
  have hz : Tendsto (fun z : ℝ => z - s) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-s) tendsto_id
  have e1 := Real.tendsto_exp_atBot.comp (hz.const_mul_atTop_of_neg h1)
  have e2 := Real.tendsto_exp_atBot.comp (hz.const_mul_atTop_of_neg h2)
  have := ((e1.const_mul c1).add (e2.const_mul c2)).add_const d
  unfold es
  simpa using this

/-- gluing two `C¹` functions with matching value and slope at `x` -/
lemma glue_C1 (g1 g2 : ℝ → ℝ) (x : ℝ) (h1 : ContDiff ℝ 1 g1) (h2 : ContDiff ℝ 1 g2)
    (hv : g1 x = g2 x) (hd : deriv g1 x = deriv g2 x) :
    ContDiff ℝ 1 (fun z => if z ≤ x then g1 z else g2 z) := by
  have hD : ∀ z, HasDerivAt (fun z => if z ≤ x then g1 z else g2 z)
      (if z ≤ x then deriv g1 z else deriv g2 z) z := by
    intro z
    rcases lt_trichotomy z x with hz | hz | hz
    · rw [if_pos hz.le]
      refine ((h1.differentiable one_ne_zero) z).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hz] with y hy
      rw [if_pos (le_of_lt hy)]
    · rw [hz, if_pos le_rfl]
      have hl : HasDerivWithinAt (fun y => if y ≤ x then g1 y else g2 y) (deriv g1 x) (Iic x) x := by
        refine ((h1.differentiable one_ne_zero) x).hasDerivAt.hasDerivWithinAt.congr (fun y hy => ?_) ?_
        · rw [if_pos (mem_Iic.mp hy)]
        · rw [if_pos le_rfl]
      have hr : HasDerivWithinAt (fun y => if y ≤ x then g1 y else g2 y) (deriv g1 x) (Ici x) x := by
        rw [hd]
        refine ((h2.differentiable one_ne_zero) x).hasDerivAt.hasDerivWithinAt.congr (fun y hy => ?_) ?_
        · by_cases h : y ≤ x
          · rw [if_pos h, le_antisymm h (mem_Ici.mp hy), hv]
          · rw [if_neg h]
        · rw [if_pos le_rfl, hv]
      have := hl.union hr
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · rw [if_neg (not_le.mpr hz)]
      refine ((h2.differentiable one_ne_zero) z).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hz] with y hy
      rw [if_neg (not_le.mpr hy)]
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z => (hD z).differentiableAt, ?_⟩
  have : deriv (fun z => if z ≤ x then g1 z else g2 z) =
      fun z => if z ≤ x then deriv g1 z else deriv g2 z := funext fun z => (hD z).deriv
  rw [this]
  exact Continuous.if_le (h1.continuous_deriv le_rfl) (h2.continuous_deriv le_rfl)
    continuous_id continuous_const (fun z hz => by rw [hz, hd])


lemma quad_root (s B R p x : ℝ) (hs : s ≠ 0) (hR2 : R^2 = B^2 + 2*s*p)
    (hx : x * s = -B + R ∨ x * s = -B - R) : s/2*x^2 + B*x - p = 0 := by
  apply mul_left_cancel₀ hs
  rcases hx with hx | hx
  · linear_combination ((x*s + (-B + R))/2 + B) * hx + (1/2 : ℝ) * hR2
  · linear_combination ((x*s + (-B - R))/2 + B) * hx + (1/2 : ℝ) * hR2

/-- Roots of `ϕ₁`: `α₁^±` are roots, `α₁⁺ > 0 > α₁⁻`. -/
lemma alpha_facts (m : Params) (hδ : 0 < m.δ) (hσ0 : 0 < m.σ 0) (hp0 : 0 < m.p 0) :
    phiPoly m 0 (alphaPlus m) = 0 ∧ phiPoly m 0 (alphaMinus m) = 0 ∧
      0 < alphaPlus m ∧ alphaMinus m < 0 := by
  have hs : 0 < m.σ 0 ^ 2 := pow_pos hσ0 2
  have hB0 : 0 < m.δ + m.σ 0 ^ 2 / 2 := by positivity
  have hR2 : Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2
      = (m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0 := Real.sq_sqrt (by positivity)
  have hR0 := Real.sqrt_nonneg ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0)
  have hRB : m.δ + m.σ 0 ^ 2 / 2 < Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) := by
    have : (m.δ + m.σ 0 ^ 2 / 2) ^ 2
        < Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2 := by
      rw [hR2]; have := mul_pos (mul_pos two_pos hs) hp0; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hR0 this
  have hne : m.σ 0 ^ 2 ≠ 0 := hs.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold phiPoly alphaPlus
    exact quad_root _ _ _ _ _ hne hR2 (Or.inl (div_mul_cancel₀ _ hne))
  · unfold phiPoly alphaMinus
    exact quad_root _ _ _ _ _ hne hR2 (Or.inr (div_mul_cancel₀ _ hne))
  · unfold alphaPlus; exact div_pos (by linarith) hs
  · unfold alphaMinus; exact div_neg_of_neg_of_pos (by linarith) hs

theorem main (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 A1 A2 B1 B2 : ℝ) (hb : b1 < b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (hsys : Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2) :
    (∀ z, z < b1 → PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0 = 0) ∧
    (∀ z, z < b2 → PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1 = 0) ∧
    (∀ j, Continuous fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) ∧
    ContDiffOn ℝ 1 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) {b1}ᶜ ∧
    ContDiffOn ℝ 2 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) {b1, b2}ᶜ ∧
    ContDiffOn ℝ 2 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1) {b2}ᶜ ∧
    (∀ j, ∀ z, ![b1, b2] j < z → z ≠ b2 →
      m.σ j ^ 2 / 2 * deriv (deriv fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + (m.δ + m.σ j ^ 2 / 2) * deriv (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + ∑ k, genMat m k j * PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z k = 0) ∧
    (∀ j, Tendsto (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) atTop (𝓝 (piStat m j))) := by
  obtain ⟨r1, r2, r3, r4⟩ := hsys
  have hp0 := (hp 0).1
  have hp1 := (hp 1).1
  have hθ1 : θ1 < 0 := hθ12.trans hθ2
  set ap := alphaPlus m with hap_def
  set am := alphaMinus m with ham_def
  set π0 := piStat m 0 with hπ0
  set π1 := piStat m 1 with hπ1
  set φ1 := phi1i m θ1 with hφ1
  set φ2 := phi1i m θ2 with hφ2
  -- the three smooth pieces
  set e1 := es A1 ap A2 am 0 b1 with he1
  set e2 := es B1 θ1 B2 θ2 π0 b2 with he2
  set e3 := es (-B1 * φ1) θ1 (-B2 * φ2) θ2 π1 b2 with he3
  have hP0 : ∀ z, PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0 =
      if z ≤ b1 then 0 else if z < b2 then e1 z else e2 z := by
    intro z; simp only [PiCDF, he1, he2, es, Matrix.cons_val_zero]; split_ifs <;> ring
  have hP1 : ∀ z, PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1 = if z ≤ b2 then 0 else e3 z := by
    intro z; simp only [PiCDF, he3, es, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs <;> ring
  -- matching conditions
  have hv : e1 b2 = e2 b2 := by
    simp only [he1, he2, es, sub_self, mul_zero, Real.exp_zero]; linarith
  have hd : deriv e1 b2 = deriv e2 b2 := by
    rw [he1, he2, es_deriv, es_deriv]
    simp only [es, sub_self, mul_zero, Real.exp_zero]; linarith
  have hv1 : e1 b1 = 0 := by simp only [he1, es, sub_self, mul_zero, Real.exp_zero]; linarith
  have hv3 : e3 b2 = 0 := by simp only [he3, es, sub_self, mul_zero, Real.exp_zero]; linarith
  set G := fun z => if z ≤ b2 then e1 z else e2 z with hG_def
  have hG : ContDiff ℝ 1 G := glue_C1 e1 e2 b2 (es_contDiff _ _ _ _ _ _) (es_contDiff _ _ _ _ _ _) hv hd
  -- local descriptions
  have L0a : ∀ z, z < b1 → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 0) =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    filter_upwards [Iio_mem_nhds hz] with y hy
    rw [hP0, if_pos (le_of_lt hy)]
  have L0b : ∀ z, b1 < z → z < b2 → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 0) =ᶠ[𝓝 z] e1 := by
    intro z hz1 hz2
    filter_upwards [Ioo_mem_nhds hz1 hz2] with y hy
    rw [hP0, if_neg (not_le.mpr hy.1), if_pos hy.2]
  have L0c : ∀ z, b2 < z → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 0) =ᶠ[𝓝 z] e2 := by
    intro z hz
    filter_upwards [Ioi_mem_nhds hz] with y hy
    rw [hP0, if_neg (not_le.mpr (hb.trans hy)), if_neg (not_lt.mpr (le_of_lt hy))]
  have L0G : ∀ z, b1 < z → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 0) =ᶠ[𝓝 z] G := by
    intro z hz
    filter_upwards [Ioi_mem_nhds hz] with y hy
    rw [hP0, if_neg (not_le.mpr hy), hG_def]
    simp only
    rcases lt_trichotomy y b2 with h | h | h
    · rw [if_pos h, if_pos h.le]
    · rw [if_neg (lt_irrefl _ ∘ (h ▸ ·)), if_pos h.le, h, hv]
    · rw [if_neg (not_lt.mpr h.le), if_neg (not_le.mpr h)]
  have L1a : ∀ z, z < b2 → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 1) =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    filter_upwards [Iio_mem_nhds hz] with y hy
    rw [hP1, if_pos (le_of_lt hy)]
  have L1c : ∀ z, b2 < z → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 1) =ᶠ[𝓝 z] e3 := by
    intro z hz
    filter_upwards [Ioi_mem_nhds hz] with y hy
    rw [hP1, if_neg (not_le.mpr hy)]
  -- algebraic facts
  obtain ⟨hapr, hamr, -, -⟩ := alpha_facts m hδ (hσ 0) hp0
  unfold phiPoly at hapr hamr
  have hp1ne : m.p 1 ≠ 0 := hp1.ne'
  have f1 : m.p 1 * φ1 = phiPoly m 0 θ1 := by rw [hφ1, phi1i]; field_simp
  have f2 : m.p 1 * φ2 = phiPoly m 0 θ2 := by rw [hφ2, phi1i]; field_simp
  have g1 : φ1 * phiPoly m 1 θ1 = m.p 0 := by
    have := hroot1; unfold phiBar at this
    rw [hφ1, phi1i, div_mul_eq_mul_div, div_eq_iff hp1ne]; linarith
  have g2 : φ2 * phiPoly m 1 θ2 = m.p 0 := by
    have := hroot2; unfold phiBar at this
    rw [hφ2, phi1i, div_mul_eq_mul_div, div_eq_iff hp1ne]; linarith
  unfold phiPoly at f1 f2 g1 g2
  have hπ : m.p 0 * π0 = m.p 1 * π1 := by
    rw [hπ0, hπ1]; simp only [piStat, twoStatePi, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    try ring
  have dd : ∀ (c1 k1 c2 k2 d s : ℝ), deriv (deriv (es c1 k1 c2 k2 d s)) =
      es (c1 * k1 * k1) k1 (c2 * k2 * k2) k2 0 s := by
    intro c1 k1 c2 k2 d s; rw [es_deriv, es_deriv]
  refine ⟨fun z hz => by rw [hP0, if_pos hz.le], fun z hz => by rw [hP1, if_pos hz.le],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · have : (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) = fun z => if z ≤ b1 then 0 else G z := by
        funext z
        by_cases h : z ≤ b1
        · rw [hP0]; simp [h]
        · exact (L0G z (not_le.mp h)).eq_of_nhds.trans (by rw [if_neg h])
      try simp only [Fin.zero_eta]
      rw [this]
      exact Continuous.if_le continuous_const hG.continuous continuous_id continuous_const
        (fun z hz => by (try simp only at hz); rw [hz, hG_def]; simp only [if_pos hb.le, hv1])
    · have : (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1) = fun z => if z ≤ b2 then 0 else e3 z :=
        funext hP1
      try simp only [Fin.mk_one]
      rw [this]
      exact Continuous.if_le continuous_const (es_contDiff _ _ _ _ _ _ (n := 0)).continuous
        continuous_id continuous_const (fun z hz => by (try simp only at hz); rw [hz, hv3])
  · intro z hz
    rcases lt_or_gt_of_ne (show z ≠ b1 from hz) with h | h
    · exact (contDiffAt_const.congr_of_eventuallyEq (L0a z h)).contDiffWithinAt
    · exact (hG.contDiffAt.congr_of_eventuallyEq (L0G z h)).contDiffWithinAt
  · intro z hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    rcases lt_or_gt_of_ne hz.1 with h | h
    · exact (contDiffAt_const.congr_of_eventuallyEq (L0a z h)).contDiffWithinAt
    rcases lt_or_gt_of_ne hz.2 with h' | h'
    · exact ((es_contDiff _ _ _ _ _ _).contDiffAt.congr_of_eventuallyEq (L0b z h h')).contDiffWithinAt
    · exact ((es_contDiff _ _ _ _ _ _).contDiffAt.congr_of_eventuallyEq (L0c z h')).contDiffWithinAt
  · intro z hz
    rcases lt_or_gt_of_ne (show z ≠ b2 from hz) with h | h
    · exact (contDiffAt_const.congr_of_eventuallyEq (L1a z h)).contDiffWithinAt
    · exact ((es_contDiff _ _ _ _ _ _).contDiffAt.congr_of_eventuallyEq (L1c z h)).contDiffWithinAt
  · intro j z hz hz2
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hz ⊢
      rw [Fin.sum_univ_two]
      simp only [genMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases lt_or_gt_of_ne hz2 with h | h
      · have E := L0b z hz h
        rw [E.deriv.deriv_eq, E.deriv_eq, E.eq_of_nhds, (L1a z h).eq_of_nhds, dd, he1, es_deriv]
        simp only [es]
        linear_combination (A1 * Real.exp (ap * (z - b1))) * hapr
          + (A2 * Real.exp (am * (z - b1))) * hamr
      · have E := L0c z h
        rw [E.deriv.deriv_eq, E.deriv_eq, E.eq_of_nhds, (L1c z h).eq_of_nhds, dd, he2, he3, es_deriv]
        simp only [es]
        linear_combination (-B1 * Real.exp (θ1 * (z - b2))) * f1
          + (-B2 * Real.exp (θ2 * (z - b2))) * f2 - hπ
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz ⊢
      rw [Fin.sum_univ_two]
      simp only [genMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have E := L1c z hz
      rw [E.deriv.deriv_eq, E.deriv_eq, E.eq_of_nhds, (L0c z hz).eq_of_nhds, dd, he2, he3, es_deriv]
      simp only [es]
      linear_combination (-B1 * Real.exp (θ1 * (z - b2))) * g1
        + (-B2 * Real.exp (θ2 * (z - b2))) * g2 + hπ
  · intro j
    fin_cases j
    · refine (es_tendsto B1 θ1 B2 θ2 π0 b2 hθ1 hθ2).congr' ?_
      filter_upwards [eventually_gt_atTop b2] with z hz
      exact ((L0c z hz).eq_of_nhds).symm
    · refine (es_tendsto (-B1 * φ1) θ1 (-B2 * φ2) θ2 π1 b2 hθ1 hθ2).congr' ?_
      filter_upwards [eventually_gt_atTop b2] with z hz
      exact ((L1c z hz).eq_of_nhds).symm

end MFIrrevPiODE

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 A1 A2 B1 B2 : ℝ) (hb : b1 < b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (hsys : Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2) :
    (∀ z, z < b1 → PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0 = 0) ∧
    (∀ z, z < b2 → PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1 = 0) ∧
    (∀ j, Continuous fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) ∧
    ContDiffOn ℝ 1 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) {b1}ᶜ ∧
    ContDiffOn ℝ 2 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) {b1, b2}ᶜ ∧
    ContDiffOn ℝ 2 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1) {b2}ᶜ ∧
    (∀ j, ∀ z, ![b1, b2] j < z → z ≠ b2 →
      m.σ j ^ 2 / 2 * deriv (deriv fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + (m.δ + m.σ j ^ 2 / 2) * deriv (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + ∑ k, genMat m k j * PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z k = 0) ∧
    (∀ j, Tendsto (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) atTop (𝓝 (piStat m j))) :=
  MFIrrevPiODE.main m hδ hσ hp b1 b2 θ1 θ2 A1 A2 B1 B2 hb hθ12 hθ2 hroot1 hroot2 hsys
