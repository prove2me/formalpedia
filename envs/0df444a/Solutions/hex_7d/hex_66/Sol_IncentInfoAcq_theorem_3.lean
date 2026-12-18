-- Prove2me | solution 1 for IncentInfoAcq.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:58:19.016937+00:00
-- url     : https://prove2.me/submissions/36f2401f-6846-4967-bc7d-013861f0b3c6

import Mathlib
import Definitions.hex_97.hex_66.Def_IncentInfoAcq_Implementation
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
import Theorems.hex_07.hex_49.Thm_IncentInfoAcq_lemma_5
import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful
import Theorems.hex_d7.hex_8b.Thm_IncentInfoAcq_etaInv_finite
import Theorems.hex_27.hex_00.Thm_IncentInfoAcq_theorem_4


open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace T3N

/-- Indicator of the annulus `a₁ ≤ |x| ≤ a₂`. -/
noncomputable def ann (a1 a2 : ℝ) (x : ℝ) : ℝ := if a1 ≤ |x| ∧ |x| ≤ a2 then 1 else 0

/-! ### Helpers (T3N_1) -/

lemma T3N_1_cdf_hasDerivAt {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm

lemma T3N_1_cdf_sub {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (a b : ℝ) :
    cdf ϕ b - cdf ϕ a = ∫ y in a..b, ϕ y :=
  intervalIntegral.integral_Iic_sub_Iic hϕ.2.2.1.integrableOn hϕ.2.2.1.integrableOn

lemma T3N_1_int_g {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ : ℝ} (hμ : 0 < μ) {l u : ℝ}
    (hlu : l ≤ u) :
    ∫ x in Ioc l u, μ * ϕ (μ * x) = cdf ϕ (μ * u) - cdf ϕ (μ * l) := by
  rw [← intervalIntegral.integral_of_le hlu, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left, T3N_1_cdf_sub hϕ]

lemma T3N_1_deriv_nonpos {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {y : ℝ} (hy : 0 < y) :
    deriv ϕ y ≤ 0 := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
  exact hϕ.2.2.2.2.2.derivWithin_nonpos

lemma T3N_1_etaReal_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {y : ℝ} (hy : 0 ≤ y)
    (hp : 0 < ϕ y) : 0 ≤ etaReal ϕ y := by
  unfold etaReal
  rcases hy.eq_or_lt with h | h
  · subst h; simp
  · apply div_nonneg _ hp.le
    have := T3N_1_deriv_nonpos hϕ h
    nlinarith

lemma T3N_1_etaReal_continuousAt {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {z : ℝ} (hz : ϕ z ≠ 0) :
    ContinuousAt (etaReal ϕ) z :=
  (continuousAt_id.neg.mul (hϕ.1.continuous_deriv le_rfl).continuousAt).div
    hϕ.1.continuous.continuousAt hz

lemma T3N_1_k_eq {ϕ : ℝ → ℝ} {z : ℝ} (hz : ϕ z ≠ 0) :
    ϕ z + z * deriv ϕ z = ϕ z * (1 - etaReal ϕ z) := by
  unfold etaReal; field_simp; ring

lemma T3N_1_hasDerivAt_h {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (z : ℝ) :
    HasDerivAt (fun z => z * ϕ z) (ϕ z + z * deriv ϕ z) z := by
  have h : HasDerivAt (fun z => z * ϕ z) (1 * ϕ z + z * deriv ϕ z) z :=
    (hasDerivAt_id' z).mul ((hϕ.1.differentiable one_ne_zero z).hasDerivAt)
  simpa only [one_mul] using h

lemma T3N_1_k_continuous {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) :
    Continuous (fun z => ϕ z + z * deriv ϕ z) :=
  hϕ.1.continuous.add (continuous_id.mul (hϕ.1.continuous_deriv le_rfl))

lemma T3N_1_int_k {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (a b : ℝ) :
    ∫ z in a..b, (ϕ z + z * deriv ϕ z) = b * ϕ b - a * ϕ a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => T3N_1_hasDerivAt_h hϕ x)
    ((T3N_1_k_continuous hϕ).intervalIntegrable _ _)

/-! ### Owned lemmas -/

/-- Step 1 (p. 62). -/
lemma choose_r {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (hnot : ¬ IncreasingElasticityBelow ϕ) :
    ∃ r y v : ℝ, 0 < r ∧ r < y ∧ 0 < v ∧ v < 1 ∧ 0 < ϕ y ∧ etaReal ϕ y < v ∧ 0 < ϕ r ∧
      etaReal ϕ r = v ∧ (∀ z, 0 < z → z < r → 0 < ϕ z ∧ etaReal ϕ z < v) := by
  have hn := hϕ.2.1
  have hm := hϕ.2.2.2.2.2
  unfold IncreasingElasticityBelow MonotoneOn at hnot
  push Not at hnot
  obtain ⟨x1, hx1, y, hy, hxy, hlt⟩ := hnot
  have hx1' : (0 : ℝ) < x1 := hx1
  have hy' : (0 : ℝ) < y := hy
  have hηy1 : eta ϕ y < 1 := by
    have h2 : min (eta ϕ y) 1 < 1 := lt_of_lt_of_le hlt (min_le_right _ _)
    rcases min_lt_iff.mp h2 with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have hϕy0 : ϕ y ≠ 0 := by
    intro h0
    rw [eta, if_pos h0] at hηy1
    exact absurd hηy1 (not_lt.mpr le_top)
  have hϕy : 0 < ϕ y := lt_of_le_of_ne (hn y) (Ne.symm hϕy0)
  have hϕx1 : 0 < ϕ x1 := lt_of_lt_of_le hϕy (hm (le_of_lt hx1') (le_of_lt hy') hxy)
  have hey : eta ϕ y = ((etaReal ϕ y : ℝ) : EReal) := by rw [eta, if_neg hϕy0]
  have hex : eta ϕ x1 = ((etaReal ϕ x1 : ℝ) : EReal) := by rw [eta, if_neg hϕx1.ne']
  rw [hey] at hηy1 hlt
  rw [hex] at hlt
  rw [min_eq_left hηy1.le] at hlt
  have hlt2 := lt_min_iff.mp hlt
  have h_ey_ex : etaReal ϕ y < etaReal ϕ x1 := EReal.coe_lt_coe_iff.mp hlt2.1
  have h_ey_1 : etaReal ϕ y < 1 := by exact_mod_cast hlt2.2
  have hx1y : x1 < y := by
    rcases hxy.lt_or_eq with h | h
    · exact h
    · subst h; exact absurd h_ey_ex (lt_irrefl _)
  have hey0 : 0 ≤ etaReal ϕ y := T3N_1_etaReal_nonneg hϕ hy'.le hϕy
  set v := (etaReal ϕ y + min (etaReal ϕ x1) 1) / 2 with hv
  have hmin : etaReal ϕ y < min (etaReal ϕ x1) 1 := lt_min h_ey_ex h_ey_1
  have hv_lt_min : v < min (etaReal ϕ x1) 1 := by rw [hv]; linarith
  have hey_v : etaReal ϕ y < v := by rw [hv]; linarith
  have hv1 : v < 1 := lt_of_lt_of_le hv_lt_min (min_le_right _ _)
  have hvx1 : v < etaReal ϕ x1 := lt_of_lt_of_le hv_lt_min (min_le_left _ _)
  have hv0 : 0 < v := lt_of_le_of_lt hey0 hey_v
  have hpos : ∀ z, 0 ≤ z → z ≤ x1 → 0 < ϕ z := fun z h0 hz =>
    lt_of_lt_of_le hϕx1 (hm h0 (le_of_lt hx1') hz)
  -- small z
  have hϕ0 : 0 < ϕ 0 := hpos 0 le_rfl hx1'.le
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℝ), etaReal ϕ z < v :=
    (T3N_1_etaReal_continuousAt hϕ hϕ0.ne').eventually (gt_mem_nhds (by simp [etaReal]; linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  set δ' := min (δ / 2) x1 with hδ'
  have hδ'0 : 0 < δ' := lt_min (by linarith) hx1'
  have hδ'x1 : δ' ≤ x1 := min_le_right _ _
  have hδ'δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set S := Icc δ' x1 ∩ etaReal ϕ ⁻¹' Ici v with hS
  have hcontOn : ContinuousOn (etaReal ϕ) (Icc δ' x1) := fun z hz =>
    (T3N_1_etaReal_continuousAt hϕ (hpos z (hδ'0.le.trans hz.1) hz.2).ne').continuousWithinAt
  have hSc : IsClosed S := hcontOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hx1S : x1 ∈ S := ⟨⟨hδ'x1, le_rfl⟩, hvx1.le⟩
  have hSbdd : BddBelow S := ⟨δ', fun z hz => hz.1.1⟩
  set r := sInf S with hr
  have hrS : r ∈ S := hSc.csInf_mem ⟨x1, hx1S⟩ hSbdd
  have hr0 : 0 < r := lt_of_lt_of_le hδ'0 hrS.1.1
  have hrx1 : r ≤ x1 := hrS.1.2
  have hbelow : ∀ z, 0 < z → z < r → 0 < ϕ z ∧ etaReal ϕ z < v := by
    intro z hz hzr
    refine ⟨hpos z hz.le (hzr.le.trans hrx1), ?_⟩
    by_contra hcon
    push Not at hcon
    by_cases hzδ : z < δ'
    · have := hball (y := z) (by rw [Real.dist_eq, sub_zero, abs_of_pos hz]; linarith)
      linarith
    · push Not at hzδ
      have hzS : z ∈ S := ⟨⟨hzδ, hzr.le.trans hrx1⟩, hcon⟩
      have := csInf_le hSbdd hzS
      linarith
  have hϕr : 0 < ϕ r := hpos r hr0.le hrx1
  have hηr : etaReal ϕ r = v := by
    apply le_antisymm _ hrS.2
    have ht : Tendsto (etaReal ϕ) (𝓝[<] r) (𝓝 (etaReal ϕ r)) :=
      (T3N_1_etaReal_continuousAt hϕ hϕr.ne').tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT hr0] with z hz
    exact (hbelow z hz.1 hz.2).2.le
  exact ⟨r, y, v, hr0, lt_of_le_of_lt hrx1 hx1y, hv0, hv1, hϕy, hey_v, hϕr, hηr, hbelow⟩

/-- The payoff of an annulus indicator under report displacement `b`. -/
lemma ann_payoff {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ : ℝ} (hμ : 0 < μ) {a1 a2 : ℝ}
    (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) (b : ℝ) :
    reportPayoff ϕ μ (ann a1 a2) b =
      cdf ϕ (μ * (b + a2)) - cdf ϕ (μ * (b + a1)) + cdf ϕ (μ * (b - a1)) - cdf ϕ (μ * (b - a2)) := by
  have hi := hϕ.2.2.1
  set g : ℝ → ℝ := fun x => μ * ϕ (μ * x) with hgdef
  have hg : Integrable g := (hi.comp_mul_left' hμ.ne').const_mul μ
  have hpt : (fun x => ann a1 a2 (x - b) * sigDens ϕ x 0 μ) =
      fun x => (Icc (b - a2) (b + a2)).indicator g x - (Ioo (b - a1) (b + a1)).indicator g x := by
    funext x
    have h1 : (|x - b| ≤ a2) ↔ x ∈ Icc (b - a2) (b + a2) := by
      rw [abs_le, mem_Icc]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    have h2 : (|x - b| < a1) ↔ x ∈ Ioo (b - a1) (b + a1) := by
      rw [abs_lt, mem_Ioo]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    simp only [ann, sigDens, sub_zero, indicator, hgdef]
    by_cases hA : |x - b| ≤ a2 <;> by_cases hB : |x - b| < a1
    · have hB' := h2.mp hB; have hA' := h1.mp hA
      rw [if_neg (by intro h; linarith [h.1]), if_pos hA', if_pos hB']; ring
    · have hB' : x ∉ Ioo (b - a1) (b + a1) := fun h => hB (h2.mpr h)
      rw [if_pos ⟨not_lt.mp hB, hA⟩, if_pos (h1.mp hA), if_neg hB']; ring
    · exact absurd (hB.le.trans h12) hA
    · have hA' : x ∉ Icc (b - a2) (b + a2) := fun h => hA (h1.mpr h)
      have hB' : x ∉ Ioo (b - a1) (b + a1) := fun h => hB (h2.mpr h)
      rw [if_neg (fun h => hA h.2), if_neg hA', if_neg hB']; ring
  unfold reportPayoff
  rw [hpt, integral_sub (hg.indicator measurableSet_Icc) (hg.indicator measurableSet_Ioo),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioo,
    integral_Icc_eq_integral_Ioc, ← integral_Ioc_eq_integral_Ioo,
    T3N_1_int_g hϕ hμ (by linarith), T3N_1_int_g hϕ hμ (by linarith)]
  ring

/-- Step 3 (p. 63). -/
lemma perturbation_sets {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {r y v : ℝ} (hr : 0 < r)
    (hry : r < y) (hv0 : 0 < v) (hv1 : v < 1) (hϕy : 0 < ϕ y) (hηy : etaReal ϕ y < v)
    (hϕr : 0 < ϕ r) (hηr : etaReal ϕ r = v)
    (hbelow : ∀ z, 0 < z → z < r → 0 < ϕ z ∧ etaReal ϕ z < v) :
    ∃ δA δB : ℝ, 0 < δA ∧ δA < r ∧ 0 < δB ∧ r < y - δB ∧
      0 < cdf ϕ r - cdf ϕ (r - δA) ∧ 0 < r * ϕ r - (r - δA) * ϕ (r - δA) ∧
      0 < cdf ϕ (y + δB) - cdf ϕ (y - δB) ∧
      0 < (y + δB) * ϕ (y + δB) - (y - δB) * ϕ (y - δB) ∧
      (r * ϕ r - (r - δA) * ϕ (r - δA)) * (cdf ϕ (y + δB) - cdf ϕ (y - δB)) <
        ((y + δB) * ϕ (y + δB) - (y - δB) * ϕ (y - δB)) * (cdf ϕ r - cdf ϕ (r - δA)) := by
  have hc := hϕ.1.continuous
  have hm := hϕ.2.2.2.2.2
  have hkc := T3N_1_k_continuous hϕ
  set γ := (v - etaReal ϕ y) / 3 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  -- near r
  have hnr : ∀ᶠ z in 𝓝 r, v - γ < etaReal ϕ z :=
    (T3N_1_etaReal_continuousAt hϕ hϕr.ne').eventually (lt_mem_nhds (by rw [hηr]; linarith))
  obtain ⟨ε1, hε1, hb1⟩ := Metric.eventually_nhds_iff.mp hnr
  have hny : ∀ᶠ z in 𝓝 y, 0 < ϕ z ∧ etaReal ϕ z < etaReal ϕ y + γ :=
    (hc.continuousAt.eventually (lt_mem_nhds hϕy)).and
      ((T3N_1_etaReal_continuousAt hϕ hϕy.ne').eventually (gt_mem_nhds (by linarith)))
  obtain ⟨ε2, hε2, hb2⟩ := Metric.eventually_nhds_iff.mp hny
  set δA := min (ε1 / 2) (r / 2) with hδA
  set δB := min (ε2 / 2) ((y - r) / 2) with hδB
  have hδA0 : 0 < δA := lt_min (by linarith) (by linarith)
  have hδAr : δA ≤ r / 2 := min_le_right _ _
  have hδAε : δA < ε1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδB0 : 0 < δB := lt_min (by linarith) (by linarith)
  have hδBy : δB ≤ (y - r) / 2 := min_le_right _ _
  have hδBε : δB < ε2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- A interval facts
  have hAfacts : ∀ z ∈ Icc (r - δA) r,
      (1 - v) * ϕ z ≤ ϕ z + z * deriv ϕ z ∧ ϕ z + z * deriv ϕ z ≤ (1 - v + γ) * ϕ z ∧
        ϕ r ≤ ϕ z := by
    intro z hz
    have hz0 : 0 < z := by linarith [hz.1]
    have hϕz : ϕ r ≤ ϕ z := hm hz0.le hr.le hz.2
    have hpz : 0 < ϕ z := lt_of_lt_of_le hϕr hϕz
    have hle : etaReal ϕ z ≤ v := by
      rcases hz.2.lt_or_eq with h | h
      · exact (hbelow z hz0 h).2.le
      · rw [h, hηr]
    have hge : v - γ < etaReal ϕ z := hb1 (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hz.2])]; linarith [hz.1])
    rw [T3N_1_k_eq hpz.ne']
    refine ⟨?_, ?_, hϕz⟩ <;> nlinarith
  have hBfacts : ∀ z ∈ Icc (y - δB) (y + δB),
      (1 - etaReal ϕ y - γ) * ϕ z ≤ ϕ z + z * deriv ϕ z ∧ ϕ (y + δB) ≤ ϕ z := by
    intro z hz
    have hz0 : 0 < z := by linarith [hz.1]
    have hd : dist z y < ε2 := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
    obtain ⟨hpz, hez⟩ := hb2 hd
    refine ⟨?_, hm hz0.le (mem_Ici.mpr (by linarith)) hz.2⟩
    rw [T3N_1_k_eq hpz.ne']
    nlinarith
  have hϕyB : 0 < ϕ (y + δB) :=
    (hb2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).1
  have hiϕ : ∀ a b, IntervalIntegrable ϕ volume a b := fun a b => hc.intervalIntegrable a b
  have hik : ∀ a b, IntervalIntegrable (fun z => ϕ z + z * deriv ϕ z) volume a b :=
    fun a b => hkc.intervalIntegrable a b
  have habA : r - δA ≤ r := by linarith
  have habB : y - δB ≤ y + δB := by linarith
  have hpA_eq : cdf ϕ r - cdf ϕ (r - δA) = ∫ z in (r - δA)..r, ϕ z := T3N_1_cdf_sub hϕ _ _
  have hmA_eq : r * ϕ r - (r - δA) * ϕ (r - δA) = ∫ z in (r - δA)..r, (ϕ z + z * deriv ϕ z) :=
    (T3N_1_int_k hϕ _ _).symm
  have hpB_eq : cdf ϕ (y + δB) - cdf ϕ (y - δB) = ∫ z in (y - δB)..(y + δB), ϕ z :=
    T3N_1_cdf_sub hϕ _ _
  have hmB_eq : (y + δB) * ϕ (y + δB) - (y - δB) * ϕ (y - δB) =
      ∫ z in (y - δB)..(y + δB), (ϕ z + z * deriv ϕ z) := (T3N_1_int_k hϕ _ _).symm
  have hmA_le : r * ϕ r - (r - δA) * ϕ (r - δA) ≤ (1 - v + γ) * (cdf ϕ r - cdf ϕ (r - δA)) := by
    rw [hmA_eq, hpA_eq, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on habA (hik _ _) ((hiϕ _ _).const_mul _)
      fun z hz => (hAfacts z hz).2.1
  have hmA_ge : (1 - v) * (cdf ϕ r - cdf ϕ (r - δA)) ≤ r * ϕ r - (r - δA) * ϕ (r - δA) := by
    rw [hmA_eq, hpA_eq, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on habA ((hiϕ _ _).const_mul _) (hik _ _)
      fun z hz => (hAfacts z hz).1
  have hpA_ge : δA * ϕ r ≤ cdf ϕ r - cdf ϕ (r - δA) := by
    rw [hpA_eq]
    have := intervalIntegral.integral_mono_on habA intervalIntegrable_const (hiϕ _ _)
      fun z hz => (hAfacts z hz).2.2
    simpa using this
  have hmB_ge : (1 - etaReal ϕ y - γ) * (cdf ϕ (y + δB) - cdf ϕ (y - δB)) ≤
      (y + δB) * ϕ (y + δB) - (y - δB) * ϕ (y - δB) := by
    rw [hmB_eq, hpB_eq, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on habB ((hiϕ _ _).const_mul _) (hik _ _)
      fun z hz => (hBfacts z hz).1
  have hpB_ge : (2 * δB) * ϕ (y + δB) ≤ cdf ϕ (y + δB) - cdf ϕ (y - δB) := by
    rw [hpB_eq]
    have := intervalIntegral.integral_mono_on habB intervalIntegrable_const (hiϕ _ _)
      fun z hz => (hBfacts z hz).2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hpA : 0 < cdf ϕ r - cdf ϕ (r - δA) := lt_of_lt_of_le (mul_pos hδA0 hϕr) hpA_ge
  have hpB : 0 < cdf ϕ (y + δB) - cdf ϕ (y - δB) :=
    lt_of_lt_of_le (mul_pos (by linarith) hϕyB) hpB_ge
  have hmA : 0 < r * ϕ r - (r - δA) * ϕ (r - δA) :=
    lt_of_lt_of_le (mul_pos (by linarith) hpA) hmA_ge
  have hcoef : 0 < 1 - etaReal ϕ y - γ := by rw [hγ]; linarith
  have hmB : 0 < (y + δB) * ϕ (y + δB) - (y - δB) * ϕ (y - δB) :=
    lt_of_lt_of_le (mul_pos hcoef hpB) hmB_ge
  refine ⟨δA, δB, hδA0, by linarith, hδB0, by linarith, hpA, hmA, hpB, hmB, ?_⟩
  have hgap : 1 - v + γ < 1 - etaReal ϕ y - γ := by rw [hγ]; linarith
  calc (r * ϕ r - (r - δA) * ϕ (r - δA)) * (cdf ϕ (y + δB) - cdf ϕ (y - δB))
      ≤ (1 - v + γ) * (cdf ϕ r - cdf ϕ (r - δA)) * (cdf ϕ (y + δB) - cdf ϕ (y - δB)) :=
        mul_le_mul_of_nonneg_right hmA_le hpB.le
    _ < (1 - etaReal ϕ y - γ) * (cdf ϕ (y + δB) - cdf ϕ (y - δB)) * (cdf ϕ r - cdf ϕ (r - δA)) := by
        have := mul_pos hpA hpB
        nlinarith
    _ ≤ ((y + δB) * ϕ (y + δB) - (y - δB) * ϕ (y - δB)) * (cdf ϕ r - cdf ϕ (r - δA)) :=
        mul_le_mul_of_nonneg_right hmB_ge hpA.le

/-- `H` is strictly increasing on `[0, r]` when `η < 1` on `(0, r)`. -/
lemma Hfun_strictMonoOn_of_eta {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {r v : ℝ} (hr : 0 < r)
    (hv1 : v < 1) (hbelow : ∀ z, 0 < z → z < r → 0 < ϕ z ∧ etaReal ϕ z < v) :
    StrictMonoOn (Hfun ϕ) (Icc 0 r) := by
  have hd : ∀ z, HasDerivAt (Hfun ϕ) (2 * (ϕ z + z * deriv ϕ z)) z := by
    intro z
    have h : HasDerivAt (fun z => 2 * z * ϕ z) (2 * 1 * ϕ z + 2 * z * deriv ϕ z) z :=
      ((hasDerivAt_id' z).const_mul 2).mul ((hϕ.1.differentiable one_ne_zero z).hasDerivAt)
    unfold Hfun
    exact h.congr_deriv (by ring)
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 r)
  · exact (fun z _ => (hd z).continuousAt.continuousWithinAt)
  · intro z hz
    rw [interior_Icc] at hz
    obtain ⟨hp, he⟩ := hbelow z hz.1 hz.2
    rw [(hd z).deriv, T3N_1_k_eq hp.ne']
    have : 0 < 1 - etaReal ϕ z := by linarith
    positivity

/-- Step 6 (p. 65). -/
lemma feasible_cutoff_H {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {k d : ℝ} (hd : 0 ≤ d)
    (hf : FeasibleFor5 ϕ (fun μ => k * μ) 1 (cutoff d)) : Hfun ϕ d = k := by
  obtain ⟨_, ⟨_, hbest⟩, _⟩ := hf
  have hE : ∀ μ, 0 ≤ μ → E ϕ μ (cutoff d) = 2 * cdf ϕ (μ * d) - 1 := fun μ hμ =>
    (cutoff_truthful ϕ hϕ d μ hd hμ).2
  set f : ℝ → ℝ := fun μ => 2 * cdf ϕ (μ * d) - 1 - k * μ with hfdef
  have hmax : IsLocalMax f 1 := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with μ hμ
    have h := hbest μ (le_of_lt hμ)
    simp only at h
    rw [hE μ (le_of_lt hμ), hE 1 zero_le_one] at h
    simp only [hfdef]
    linarith
  have hder : HasDerivAt f (2 * (ϕ (1 * d) * d) - k * 1) 1 := by
    have h2 : HasDerivAt (fun μ : ℝ => μ * d) d 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).mul_const d
    have h1 : HasDerivAt (fun μ => cdf ϕ (μ * d)) (ϕ (1 * d) * d) 1 :=
      HasDerivAt.comp (h₂ := cdf ϕ) (h := fun μ : ℝ => μ * d) (1 : ℝ)
        (T3N_1_cdf_hasDerivAt hϕ (1 * d)) h2
    exact ((h1.const_mul 2).sub_const 1).sub ((hasDerivAt_id' (1 : ℝ)).const_mul k)
  have h0 := hmax.hasDerivAt_eq_zero hder
  simp only [one_mul, mul_one] at h0
  unfold Hfun
  linarith

end T3N
end IncentInfoAcq


open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace T3N

/-- The perturbed transfer `t_ε = 1_{|x| ≤ r} - ε 1_{a₁ ≤ |x| ≤ r} + ε κ 1_{b₁ ≤ |x| ≤ b₂}`
(paper, eq. (23), p. 63). -/
noncomputable def tpert (r a1 b1 b2 ε κ : ℝ) (x : ℝ) : ℝ :=
  cutoff r x - ε * ann a1 r x + ε * κ * ann b1 b2 x

/-! ### Stubs (owned by fork N1) -/

/-! ### Basic helpers -/

lemma T3N_2_cdf_deriv {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm

lemma T3N_2_cdf_neg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (z : ℝ) :
    cdf ϕ (-z) = 1 - cdf ϕ z := by
  obtain ⟨_, _, hi, hmass, he, _⟩ := hϕ
  have hr := integral_comp_neg_Ioi z ϕ
  simp only [he] at hr
  unfold cdf
  rw [← hr]
  have := intervalIntegral.integral_Iic_add_Ioi (b := z) hi.integrableOn hi.integrableOn
  linarith

lemma T3N_2_cdf_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : cdf ϕ 0 = 1 / 2 := by
  have := T3N_2_cdf_neg hϕ 0
  simp only [neg_zero] at this
  linarith

lemma T3N_2_cdf_mono {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) : Monotone (cdf ϕ) :=
  monotone_of_deriv_nonneg (fun x => (T3N_2_cdf_deriv hϕ x).differentiableAt)
    (fun x => by rw [(T3N_2_cdf_deriv hϕ x).deriv]; exact hϕ.2.1 x)

lemma T3N_2_cdf_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (z : ℝ) : 0 ≤ cdf ϕ z :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => hϕ.2.1 x)

lemma T3N_2_cdf_le_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (z : ℝ) : cdf ϕ z ≤ 1 := by
  have h1 := T3N_2_cdf_neg hϕ z
  have h2 := T3N_2_cdf_nonneg hϕ (-z)
  linarith

lemma T3N_2_phi_le_of_abs_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {x y : ℝ} (h : |x| ≤ |y|) :
    ϕ y ≤ ϕ x := by
  have ha (z : ℝ) : ϕ |z| = ϕ z := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, hϕ.2.2.2.2.1]
  rw [← ha x, ← ha y]
  exact hϕ.2.2.2.2.2 (abs_nonneg x) (abs_nonneg y) h

/-- Lipschitz bound for `ϕ` on `[-R, R]`. -/
lemma T3N_2_lip {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (R : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ u ∈ Icc (-R) R, ∀ w ∈ Icc (-R) R, |ϕ u - ϕ w| ≤ L * |u - w| := by
  have hcd : Continuous (deriv ϕ) := hϕ.1.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hcd.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u hu w hw => ?_⟩
  have hdiff : ∀ x, DifferentiableAt ℝ ϕ x := fun x => (hϕ.1.differentiable one_ne_zero) x
  have := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le (f := ϕ) (C := max C 0)
    (fun x _ => hdiff x) (fun x hx => (hC x hx).trans (le_max_left _ _)) hw hu
  simpa [Real.norm_eq_abs] using this

/-- Monotonicity from a nonnegative derivative on an interval. -/
lemma T3N_2_le_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Icc a b, 0 ≤ f' x) : f a ≤ f b := by
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
      exact hn x (Ioo_subset_Icc_self hx)
  exact hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

/-- Strict slope of `ϕ` near a point where `ϕ' < 0`. -/
lemma T3N_2_slope {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {r : ℝ} (hd : deriv ϕ r < 0) :
    ∃ ρ c0, 0 < ρ ∧ 0 < c0 ∧ ∀ z1 z2, r - ρ ≤ z1 → z1 ≤ z2 → z2 ≤ r + ρ →
      ϕ z2 ≤ ϕ z1 - c0 * (z2 - z1) := by
  have hcd : Continuous (deriv ϕ) := hϕ.1.continuous_deriv le_rfl
  set c0 := -deriv ϕ r / 2 with hc0
  have hc0pos : 0 < c0 := by rw [hc0]; linarith
  have hev : ∀ᶠ z in 𝓝 r, deriv ϕ z < -c0 := by
    apply hcd.continuousAt.eventually_lt continuousAt_const
    rw [hc0]; linarith
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ / 2, c0, by positivity, hc0pos, fun z1 z2 h1 h12 h2 => ?_⟩
  have hdiff : ∀ x, HasDerivAt ϕ (deriv ϕ x) x := fun x =>
    ((hϕ.1.differentiable one_ne_zero) x).hasDerivAt
  have := T3N_2_le_of_deriv (f := fun z => - ϕ z - c0 * z) (f' := fun z => -deriv ϕ z - c0)
    h12 (fun x _ => ((hdiff x).neg).sub ((hasDerivAt_id x).const_mul c0) |>.congr_deriv
      (by simp)) (fun x hx => by
        have : dist x r < ρ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
        have := hball this
        linarith)
  linarith

/-! ### Explicit payoffs -/

/-- Payoff of the annulus `a₁ ≤ |x| ≤ a₂` under precision `μ` and report displacement `b`. -/
noncomputable def T3N_2_Q (ϕ : ℝ → ℝ) (μ b a1 a2 : ℝ) : ℝ :=
  cdf ϕ (μ * (b + a2)) - cdf ϕ (μ * (b + a1)) + cdf ϕ (μ * (b - a1)) - cdf ϕ (μ * (b - a2))

lemma T3N_2_Q_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ b a1 a2 : ℝ} (hμ : 0 ≤ μ)
    (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) : 0 ≤ T3N_2_Q ϕ μ b a1 a2 := by
  unfold T3N_2_Q
  have m := T3N_2_cdf_mono hϕ
  have h1 := m (mul_le_mul_of_nonneg_left (show b + a1 ≤ b + a2 by linarith) hμ)
  have h2 := m (mul_le_mul_of_nonneg_left (show b - a2 ≤ b - a1 by linarith) hμ)
  linarith

lemma T3N_2_Q_le_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ b a1 a2 : ℝ} (hμ : 0 ≤ μ)
    (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) : T3N_2_Q ϕ μ b a1 a2 ≤ 1 := by
  unfold T3N_2_Q
  have m := T3N_2_cdf_mono hϕ
  have h1 := m (mul_le_mul_of_nonneg_left (show b - a1 ≤ b + a1 by linarith) hμ)
  have h3 := T3N_2_cdf_le_one hϕ (μ * (b + a2))
  have h4 := T3N_2_cdf_nonneg hϕ (μ * (b - a2))
  linarith

lemma T3N_2_Q_neg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (μ b a1 a2 : ℝ) :
    T3N_2_Q ϕ μ (-b) a1 a2 = T3N_2_Q ϕ μ b a1 a2 := by
  unfold T3N_2_Q
  have e1 : μ * (-b + a2) = -(μ * (b - a2)) := by ring
  have e2 : μ * (-b + a1) = -(μ * (b - a1)) := by ring
  have e3 : μ * (-b - a1) = -(μ * (b + a1)) := by ring
  have e4 : μ * (-b - a2) = -(μ * (b + a2)) := by ring
  rw [e1, e2, e3, e4, T3N_2_cdf_neg hϕ, T3N_2_cdf_neg hϕ, T3N_2_cdf_neg hϕ, T3N_2_cdf_neg hϕ]
  ring

lemma T3N_2_Q_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (μ a1 a2 : ℝ) :
    T3N_2_Q ϕ μ 0 a1 a2 = 2 * (cdf ϕ (μ * a2) - cdf ϕ (μ * a1)) := by
  unfold T3N_2_Q
  have e1 : μ * (0 - a1) = -(μ * a1) := by ring
  have e2 : μ * (0 - a2) = -(μ * a2) := by ring
  rw [e1, e2, T3N_2_cdf_neg hϕ, T3N_2_cdf_neg hϕ]
  simp only [zero_add]
  ring

lemma T3N_2_Q_deriv_b {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (μ b a1 a2 : ℝ) :
    HasDerivAt (fun b => T3N_2_Q ϕ μ b a1 a2)
      (μ * (ϕ (μ * (b + a2)) - ϕ (μ * (b + a1)) + ϕ (μ * (b - a1)) - ϕ (μ * (b - a2)))) b := by
  unfold T3N_2_Q
  have d (a : ℝ) (s : ℝ) : HasDerivAt (fun b => cdf ϕ (μ * (b + s * a))) (ϕ (μ * (b + s * a)) * μ) b := by
    have := (T3N_2_cdf_deriv hϕ (μ * (b + s * a))).comp b
      (((hasDerivAt_id b).add_const (s * a)).const_mul μ)
    exact this.congr_deriv (by simp)
  have h1 := d a2 1
  have h2 := d a1 1
  have h3 := d a1 (-1)
  have h4 := d a2 (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2 h3 h4
  exact (((h1.sub h2).add h3).sub h4).congr_deriv (by ring)

lemma T3N_2_Q_deriv_mu {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (μ a1 a2 : ℝ) :
    HasDerivAt (fun μ => 2 * (cdf ϕ (μ * a2) - cdf ϕ (μ * a1)))
      (2 * (a2 * ϕ (μ * a2) - a1 * ϕ (μ * a1))) μ := by
  have d (a : ℝ) : HasDerivAt (fun μ => cdf ϕ (μ * a)) (ϕ (μ * a) * a) μ := by
    have := (T3N_2_cdf_deriv hϕ (μ * a)).comp μ ((hasDerivAt_id μ).mul_const a)
    exact this.congr_deriv (by simp)
  exact (((d a2).sub (d a1)).const_mul 2).congr_deriv (by ring)

lemma T3N_2_sig_int {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun x => sigDens ϕ x 0 μ) := by
  have := (hϕ.2.2.1.comp_mul_left' hμ.ne').const_mul μ
  simpa [sigDens] using this

lemma T3N_2_ann_meas (a1 a2 : ℝ) : Measurable (ann a1 a2) := by
  unfold ann
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

lemma T3N_2_int_shift {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (b : ℝ) :
    Integrable (fun x => g (x - b) * sigDens ϕ x 0 μ) :=
  (T3N_2_sig_int hϕ hμ).bdd_mul (c := 1) ((hg.comp (measurable_id.sub_const b)).aestronglyMeasurable)
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb (x - b))

lemma T3N_2_ann_abs (a1 a2 x : ℝ) : |ann a1 a2 x| ≤ 1 := by
  unfold ann; split_ifs <;> simp

lemma T3N_2_cutoff_eq_ann (r : ℝ) : cutoff r = ann 0 r := by
  funext x; simp [cutoff, ann, abs_nonneg]

/-- The payoff of the perturbed transfer, explicitly. -/
lemma T3N_2_payoff {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ : ℝ} (hμ : 0 < μ) {r a1 b1 b2 : ℝ}
    (hr : 0 ≤ r) (ha1 : 0 ≤ a1) (ha1r : a1 ≤ r) (hb1 : 0 ≤ b1) (hb12 : b1 ≤ b2) (ε κ b : ℝ) :
    reportPayoff ϕ μ (tpert r a1 b1 b2 ε κ) b =
      T3N_2_Q ϕ μ b 0 r - ε * T3N_2_Q ϕ μ b a1 r + ε * κ * T3N_2_Q ϕ μ b b1 b2 := by
  have i0 := T3N_2_int_shift hϕ hμ (T3N_2_ann_meas 0 r) (T3N_2_ann_abs 0 r) b
  have i1 := T3N_2_int_shift hϕ hμ (T3N_2_ann_meas a1 r) (T3N_2_ann_abs a1 r) b
  have i2 := T3N_2_int_shift hϕ hμ (T3N_2_ann_meas b1 b2) (T3N_2_ann_abs b1 b2) b
  have e0 := ann_payoff hϕ hμ le_rfl hr b
  have e1 := ann_payoff hϕ hμ ha1 ha1r b
  have e2 := ann_payoff hϕ hμ hb1 hb12 b
  unfold reportPayoff at e0 e1 e2 ⊢
  unfold T3N_2_Q
  rw [← e0, ← e1, ← e2]
  have : (fun x => tpert r a1 b1 b2 ε κ (x - b) * sigDens ϕ x 0 μ) =
      fun x => (ann 0 r (x - b) * sigDens ϕ x 0 μ - ε * (ann a1 r (x - b) * sigDens ϕ x 0 μ))
        + ε * κ * (ann b1 b2 (x - b) * sigDens ϕ x 0 μ) := by
    funext x; simp only [tpert, T3N_2_cutoff_eq_ann]; ring
  rw [this, integral_add (f := fun x => ann 0 r (x - b) * sigDens ϕ x 0 μ -
      ε * (ann a1 r (x - b) * sigDens ϕ x 0 μ)) (i0.sub (i1.const_mul ε)) (i2.const_mul (ε * κ)),
    integral_sub (f := fun x => ann 0 r (x - b) * sigDens ϕ x 0 μ) i0 (i1.const_mul ε),
    integral_const_mul, integral_const_mul]

/-- Antitonicity from a nonpositive derivative on an interval. -/
lemma T3N_2_ge_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Icc a b, f' x ≤ 0) : f b ≤ f a := by
  have := T3N_2_le_of_deriv (f := fun x => -f x) (f' := fun x => -f' x) hab
    (fun x hx => (hd x hx).neg) (fun x hx => by linarith [hn x hx])
  linarith

lemma T3N_2_phi_even_mul {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (μ a b : ℝ) :
    ϕ (μ * (b - a)) = ϕ (μ * (a - b)) := by
  rw [show μ * (b - a) = -(μ * (a - b)) by ring, hϕ.2.2.2.2.1]

/-- The cutoff part of the payoff is maximized by truthful reporting, at every precision. -/
lemma T3N_2_C_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r)
    {b1 b2 : ℝ} (h0 : 0 ≤ b1) (h12 : b1 ≤ b2) :
    T3N_2_Q ϕ μ b2 0 r ≤ T3N_2_Q ϕ μ b1 0 r := by
  apply T3N_2_ge_of_deriv h12 (fun x _ => T3N_2_Q_deriv_b hϕ μ x 0 r)
  intro x hx
  have hx0 : 0 ≤ x := h0.trans hx.1
  have : ϕ (μ * (x + r)) ≤ ϕ (μ * (x - r)) := by
    apply T3N_2_phi_le_of_abs_le hϕ
    rw [abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg μ)
    rw [abs_le]; constructor <;> [skip; skip] <;>
      cases abs_cases (x + r) <;> cases abs_cases (x - r) <;> linarith
  simp only [add_zero, sub_zero]
  nlinarith

lemma T3N_2_C_le_zero {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r)
    (b : ℝ) : T3N_2_Q ϕ μ b 0 r ≤ T3N_2_Q ϕ μ 0 0 r := by
  rcases le_total 0 b with hb | hb
  · exact T3N_2_C_le hϕ hμ hr le_rfl hb
  · rw [← T3N_2_Q_neg hϕ μ b]
    exact T3N_2_C_le hϕ hμ hr le_rfl (by linarith)

/-- Payoff in `b` of the perturbed transfer. -/
noncomputable def T3N_2_P (ϕ : ℝ → ℝ) (r a1 b1 b2 ε κ μ b : ℝ) : ℝ :=
  T3N_2_Q ϕ μ b 0 r - ε * T3N_2_Q ϕ μ b a1 r + ε * κ * T3N_2_Q ϕ μ b b1 b2

/-- Truthful reporting near the target precision (Step 4 of the paper, in the report direction). -/
lemma T3N_2_truthful_window {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ)
    {r a1 b1 b2 ε κ μ ρ c0 L R β : ℝ} (hr : 0 < r) (ha1 : 0 ≤ a1) (ha1r : a1 ≤ r)
    (hb1 : 0 ≤ b1) (hb12 : b1 ≤ b2) (hrb2 : r ≤ b2) (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hκ : 0 ≤ κ)
    (hμ : 0 < μ) (hc0 : 0 < c0)
    (hslope : ∀ z1 z2, r - ρ ≤ z1 → z1 ≤ z2 → z2 ≤ r + ρ → ϕ z2 ≤ ϕ z1 - c0 * (z2 - z1))
    (hL : ∀ u ∈ Icc (-R) R, ∀ w ∈ Icc (-R) R, |ϕ u - ϕ w| ≤ L * |u - w|) (hβ : 0 < β)
    (hwin : ∀ b ∈ Icc 0 β, r - ρ ≤ μ * (r - b) ∧ μ * (r + b) ≤ r + ρ)
    (hRw : ∀ b ∈ Icc 0 β, ∀ a, 0 ≤ a → a ≤ b2 →
      μ * (a + b) ∈ Icc (-R) R ∧ μ * (a - b) ∈ Icc (-R) R)
    (hεb : ε * (L * (1 + 2 * κ)) ≤ c0 / 2) (hεg : ε * (1 + κ) ≤ c0 * μ ^ 2 * β ^ 2) (b : ℝ) :
    T3N_2_P ϕ r a1 b1 b2 ε κ μ b ≤ T3N_2_P ϕ r a1 b1 b2 ε κ μ 0 := by
  -- symmetry
  have hsym : ∀ b, T3N_2_P ϕ r a1 b1 b2 ε κ μ (-b) = T3N_2_P ϕ r a1 b1 b2 ε κ μ b := by
    intro b; unfold T3N_2_P; rw [T3N_2_Q_neg hϕ, T3N_2_Q_neg hϕ, T3N_2_Q_neg hϕ]
  -- bounds on the differences `D a = ϕ(μ(b+a)) - ϕ(μ(b-a))`
  have hD : ∀ b ∈ Icc 0 β, ∀ a, 0 ≤ a → a ≤ b2 →
      |ϕ (μ * (b + a)) - ϕ (μ * (b - a))| ≤ L * (2 * (μ * b)) := by
    intro b hb a ha0 hab
    rw [T3N_2_phi_even_mul hϕ, add_comm b a]
    obtain ⟨h1, h2⟩ := hRw b hb a ha0 hab
    have := hL _ h1 _ h2
    rwa [show μ * (a + b) - μ * (a - b) = 2 * (μ * b) by ring,
      abs_of_nonneg (a := 2 * (μ * b)) (mul_nonneg zero_le_two (mul_nonneg hμ.le hb.1))] at this
  have hDr : ∀ b ∈ Icc 0 β, ϕ (μ * (b + r)) - ϕ (μ * (b - r)) ≤ -(c0 * (2 * (μ * b))) := by
    intro b hb
    rw [T3N_2_phi_even_mul hϕ, add_comm b r]
    obtain ⟨h1, h2⟩ := hwin b hb
    have := hslope (μ * (r - b)) (μ * (r + b)) h1
      (mul_le_mul_of_nonneg_left (by linarith [hb.1]) hμ.le) h2
    have e : μ * (r + b) - μ * (r - b) = 2 * (μ * b) := by ring
    rw [e] at this; linarith
  have hderiv : ∀ x, HasDerivAt (fun b => T3N_2_P ϕ r a1 b1 b2 ε κ μ b)
      (μ * (ϕ (μ * (x + r)) - ϕ (μ * (x + 0)) + ϕ (μ * (x - 0)) - ϕ (μ * (x - r))) -
        ε * (μ * (ϕ (μ * (x + r)) - ϕ (μ * (x + a1)) + ϕ (μ * (x - a1)) - ϕ (μ * (x - r)))) +
        ε * κ * (μ * (ϕ (μ * (x + b2)) - ϕ (μ * (x + b1)) + ϕ (μ * (x - b1)) -
          ϕ (μ * (x - b2))))) x := by
    intro x
    unfold T3N_2_P
    exact (((T3N_2_Q_deriv_b hϕ μ x 0 r).sub ((T3N_2_Q_deriv_b hϕ μ x a1 r).const_mul ε)).add
      ((T3N_2_Q_deriv_b hϕ μ x b1 b2).const_mul (ε * κ)))
  -- the derivative of the cutoff part
  have hCd : ∀ x, HasDerivAt (fun b => T3N_2_Q ϕ μ b 0 r)
      (μ * (ϕ (μ * (x + r)) - ϕ (μ * (x - r)))) x := by
    intro x
    exact (T3N_2_Q_deriv_b hϕ μ x 0 r).congr_deriv (by simp only [add_zero, sub_zero]; ring)
  have hkey : -(1 - ε) * c0 + ε * (L * (1 + 2 * κ)) ≤ 0 := by
    have : ε * c0 ≤ 1 / 2 * c0 := mul_le_mul_of_nonneg_right hε2 hc0.le
    nlinarith
  -- small displacements
  have hsmall : ∀ b ∈ Icc 0 β, T3N_2_P ϕ r a1 b1 b2 ε κ μ b ≤ T3N_2_P ϕ r a1 b1 b2 ε κ μ 0 := by
    intro b hb
    apply T3N_2_ge_of_deriv hb.1 (fun x _ => hderiv x)
    intro x hx
    have hxb : x ∈ Icc 0 β := ⟨hx.1, hx.2.trans hb.2⟩
    have dr := hDr x hxb
    have d1 := hD x hxb a1 ha1 (ha1r.trans hrb2)
    have d2 := hD x hxb b1 hb1 hb12
    have d3 := hD x hxb b2 (hb1.trans hb12) le_rfl
    have hmx : 0 ≤ μ * x := mul_nonneg hμ.le hxb.1
    have i1 : (1 - ε) * (ϕ (μ * (x + r)) - ϕ (μ * (x - r))) ≤ (1 - ε) * (-(c0 * (2 * (μ * x)))) :=
      mul_le_mul_of_nonneg_left dr (by linarith)
    have i2 : ε * (ϕ (μ * (x + a1)) - ϕ (μ * (x - a1))) ≤ ε * (L * (2 * (μ * x))) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans d1) hε
    have i3 : ε * κ * (ϕ (μ * (x + b2)) - ϕ (μ * (x - b2))) ≤ ε * κ * (L * (2 * (μ * x))) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans d3) (mul_nonneg hε hκ)
    have i4 : ε * κ * (-(ϕ (μ * (x + b1)) - ϕ (μ * (x - b1)))) ≤ ε * κ * (L * (2 * (μ * x))) :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans d2) (mul_nonneg hε hκ)
    have e : (1 - ε) * (-(c0 * (2 * (μ * x)))) + ε * (L * (2 * (μ * x))) +
        2 * (ε * κ * (L * (2 * (μ * x)))) =
        2 * (μ * x) * (-(1 - ε) * c0 + ε * (L * (1 + 2 * κ))) := by ring
    have hneg := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2 * (μ * x)) hkey
    have hin : (1 - ε) * (ϕ (μ * (x + r)) - ϕ (μ * (x - r))) +
        ε * (ϕ (μ * (x + a1)) - ϕ (μ * (x - a1))) +
        ε * κ * (ϕ (μ * (x + b2)) - ϕ (μ * (x - b2))) +
        ε * κ * (-(ϕ (μ * (x + b1)) - ϕ (μ * (x - b1)))) ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos hμ.le hin
    simp only [add_zero, sub_zero]
    linarith
  -- large displacements
  have hlarge : ∀ b, β ≤ b → T3N_2_P ϕ r a1 b1 b2 ε κ μ b ≤ T3N_2_P ϕ r a1 b1 b2 ε κ μ 0 := by
    intro b hb
    have qa := T3N_2_Q_nonneg hϕ (b := b) hμ.le ha1 ha1r
    have qb := T3N_2_Q_le_one hϕ (b := b) hμ.le hb1 hb12
    have qa0 := T3N_2_Q_le_one hϕ (b := 0) hμ.le ha1 ha1r
    have qb0 := T3N_2_Q_nonneg hϕ (b := 0) hμ.le hb1 hb12
    have c1 := T3N_2_C_le hϕ hμ hr.le hβ.le hb
    have c2 : T3N_2_Q ϕ μ β 0 r + c0 * μ ^ 2 * β ^ 2 ≤ T3N_2_Q ϕ μ 0 0 r + c0 * μ ^ 2 * 0 ^ 2 := by
      apply T3N_2_ge_of_deriv (f := fun b => T3N_2_Q ϕ μ b 0 r + c0 * μ ^ 2 * b ^ 2) hβ.le
        (fun x _ => (hCd x).add (((hasDerivAt_pow 2 x).const_mul (c0 * μ ^ 2))))
      intro x hx
      have dr := hDr x hx
      have : μ * (ϕ (μ * (x + r)) - ϕ (μ * (x - r))) ≤ μ * (-(c0 * (2 * (μ * x)))) :=
        mul_le_mul_of_nonneg_left dr hμ.le
      norm_num
      nlinarith [this]
    have m1 : ε * T3N_2_Q ϕ μ b a1 r ≥ 0 := mul_nonneg hε qa
    have m2 : ε * κ * T3N_2_Q ϕ μ b b1 b2 ≤ ε * κ := by
      have := mul_le_mul_of_nonneg_left qb (mul_nonneg hε hκ); linarith
    have m3 : ε * T3N_2_Q ϕ μ 0 a1 r ≤ ε := by
      have := mul_le_mul_of_nonneg_left qa0 hε; linarith
    have m4 : ε * κ * T3N_2_Q ϕ μ 0 b1 b2 ≥ 0 := mul_nonneg (mul_nonneg hε hκ) qb0
    unfold T3N_2_P
    nlinarith
  rcases le_total 0 b with hb0 | hb0
  · rcases le_total b β with hbβ | hbβ
    · exact hsmall b ⟨hb0, hbβ⟩
    · exact hlarge b hbβ
  · rw [← hsym b]
    rcases le_total (-b) β with hbβ | hbβ
    · exact hsmall (-b) ⟨by linarith, hbβ⟩
    · exact hlarge (-b) hbβ

/-- Lipschitz bound `|a (ϕ(x a) - ϕ a)| ≤ L a² |x - 1|`. -/
lemma T3N_2_lipa {ϕ : ℝ → ℝ} {L R a x : ℝ}
    (hL : ∀ u ∈ Icc (-R) R, ∀ w ∈ Icc (-R) R, |ϕ u - ϕ w| ≤ L * |u - w|) (ha : 0 ≤ a)
    (h1 : x * a ∈ Icc (-R) R) (h2 : a ∈ Icc (-R) R) :
    |a * (ϕ (x * a) - ϕ a)| ≤ L * a ^ 2 * |x - 1| := by
  rw [abs_mul, abs_of_nonneg ha]
  have := hL _ h1 _ h2
  rw [show x * a - a = a * (x - 1) by ring, abs_mul, abs_of_nonneg ha] at this
  calc a * |ϕ (x * a) - ϕ a| ≤ a * (L * (a * |x - 1|)) := mul_le_mul_of_nonneg_left this ha
    _ = L * a ^ 2 * |x - 1| := by ring

/-- The objective `μ ↦ P(μ, 0) - k μ` is maximized at `μ = 1` on a window around `1`. -/
lemma T3N_2_mu_window {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ)
    {r a1 b1 b2 ε κ k ρ c0 L R δ μ : ℝ} (hr : 0 < r) (ha1 : 0 ≤ a1)
    (hb1 : 0 ≤ b1) (hb12 : b1 ≤ b2) (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hκ : 0 ≤ κ)
    (hk : k = 2 * r * ϕ r) (hbal : κ * (b2 * ϕ b2 - b1 * ϕ b1) = r * ϕ r - a1 * ϕ a1)
    (hc0 : 0 < c0)
    (hslope : ∀ z1 z2, r - ρ ≤ z1 → z1 ≤ z2 → z2 ≤ r + ρ → ϕ z2 ≤ ϕ z1 - c0 * (z2 - z1))
    (hL : ∀ u ∈ Icc (-R) R, ∀ w ∈ Icc (-R) R, |ϕ u - ϕ w| ≤ L * |u - w|)
    (hδ : 0 ≤ δ) (hδr : r * δ ≤ ρ)
    (hRm : ∀ x ∈ Icc (1 - δ) (1 + δ), ∀ a ∈ ({a1, b1, b2} : Set ℝ),
      x * a ∈ Icc (-R) R ∧ a ∈ Icc (-R) R)
    (hε5 : ε * (L * (a1 ^ 2 + κ * (b1 ^ 2 + b2 ^ 2))) ≤ c0 * r ^ 2 / 2)
    (hμ : μ ∈ Icc (1 - δ) (1 + δ)) :
    T3N_2_P ϕ r a1 b1 b2 ε κ μ 0 - k * μ ≤ T3N_2_P ϕ r a1 b1 b2 ε κ 1 0 - k * 1 := by
  have hρ : 0 ≤ ρ := le_trans (mul_nonneg hr.le hδ) hδr
  have hF : (fun μ => T3N_2_P ϕ r a1 b1 b2 ε κ μ 0 - k * μ) = fun μ =>
      2 * (cdf ϕ (μ * r) - cdf ϕ (μ * 0)) - ε * (2 * (cdf ϕ (μ * r) - cdf ϕ (μ * a1))) +
        ε * κ * (2 * (cdf ϕ (μ * b2) - cdf ϕ (μ * b1))) - k * μ := by
    funext μ; simp only [T3N_2_P, T3N_2_Q_zero hϕ]
  have hd : ∀ x, HasDerivAt (fun μ => T3N_2_P ϕ r a1 b1 b2 ε κ μ 0 - k * μ)
      (2 * (r * ϕ (x * r) - 0 * ϕ (x * 0)) - ε * (2 * (r * ϕ (x * r) - a1 * ϕ (x * a1))) +
        ε * κ * (2 * (b2 * ϕ (x * b2) - b1 * ϕ (x * b1))) - k * 1) x := by
    intro x
    rw [hF]
    exact ((((T3N_2_Q_deriv_mu hϕ x 0 r).sub ((T3N_2_Q_deriv_mu hϕ x a1 r).const_mul ε)).add
      ((T3N_2_Q_deriv_mu hϕ x b1 b2).const_mul (ε * κ))).sub ((hasDerivAt_id' x).const_mul k))
  -- rewrite the derivative
  have hid : ∀ x, 2 * (r * ϕ (x * r) - 0 * ϕ (x * 0)) - ε * (2 * (r * ϕ (x * r) - a1 * ϕ (x * a1))) +
        ε * κ * (2 * (b2 * ϕ (x * b2) - b1 * ϕ (x * b1))) - k * 1 =
      2 * (1 - ε) * r * (ϕ (x * r) - ϕ r) + 2 * ε * (a1 * (ϕ (x * a1) - ϕ a1)) +
        2 * ε * κ * (b2 * (ϕ (x * b2) - ϕ b2)) - 2 * ε * κ * (b1 * (ϕ (x * b1) - ϕ b1)) := by
    intro x
    linear_combination (-1 : ℝ) * hk + (2 * ε) * hbal
  have hK : 0 ≤ (1 - ε) * c0 * r ^ 2 - ε * (L * (a1 ^ 2 + κ * (b1 ^ 2 + b2 ^ 2))) := by
    have : ε * (c0 * r ^ 2) ≤ 1 / 2 * (c0 * r ^ 2) :=
      mul_le_mul_of_nonneg_right hε2 (by positivity)
    nlinarith
  have hεκ : 0 ≤ ε * κ := mul_nonneg hε hκ
  have hb2 : 0 ≤ b2 := hb1.trans hb12
  have lip : ∀ x ∈ Icc (1 - δ) (1 + δ),
      |a1 * (ϕ (x * a1) - ϕ a1)| ≤ L * a1 ^ 2 * |x - 1| ∧
      |b1 * (ϕ (x * b1) - ϕ b1)| ≤ L * b1 ^ 2 * |x - 1| ∧
      |b2 * (ϕ (x * b2) - ϕ b2)| ≤ L * b2 ^ 2 * |x - 1| := by
    intro x hxw
    exact ⟨T3N_2_lipa hL ha1 (hRm x hxw a1 (by simp)).1 (hRm x hxw a1 (by simp)).2,
      T3N_2_lipa hL hb1 (hRm x hxw b1 (by simp)).1 (hRm x hxw b1 (by simp)).2,
      T3N_2_lipa hL hb2 (hRm x hxw b2 (by simp)).1 (hRm x hxw b2 (by simp)).2⟩
  have h1ε : 0 ≤ 2 * (1 - ε) * r := mul_nonneg (mul_nonneg zero_le_two (by linarith)) hr.le
  rcases le_total μ 1 with hμ1 | hμ1
  · apply T3N_2_le_of_deriv hμ1 (fun x _ => hd x)
    intro x hx
    rw [hid x]
    have hxw : x ∈ Icc (1 - δ) (1 + δ) := ⟨hμ.1.trans hx.1, by linarith [hx.2]⟩
    obtain ⟨l1, l2, l3⟩ := lip x hxw
    rw [abs_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0)] at l1 l2 l3
    have s1 : r - ρ ≤ x * r := by
      have := mul_nonneg hr.le (sub_nonneg.2 hxw.1); nlinarith
    have s2 : x * r ≤ r := mul_le_of_le_one_left hr.le hx.2
    have hs := hslope (x * r) r s1 s2 (by linarith)
    have i1 : 2 * (1 - ε) * r * (c0 * (r - x * r)) ≤ 2 * (1 - ε) * r * (ϕ (x * r) - ϕ r) :=
      mul_le_mul_of_nonneg_left (by linarith) h1ε
    have i2 : 2 * ε * (-(L * a1 ^ 2 * -(x - 1))) ≤ 2 * ε * (a1 * (ϕ (x * a1) - ϕ a1)) :=
      mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (a1 * (ϕ (x * a1) - ϕ a1))])
        (by positivity)
    have i3 : 2 * ε * κ * (-(L * b2 ^ 2 * -(x - 1))) ≤ 2 * ε * κ * (b2 * (ϕ (x * b2) - ϕ b2)) :=
      mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (b2 * (ϕ (x * b2) - ϕ b2))])
        (by positivity)
    have i4 : 2 * ε * κ * (b1 * (ϕ (x * b1) - ϕ b1)) ≤ 2 * ε * κ * (L * b1 ^ 2 * -(x - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (b1 * (ϕ (x * b1) - ϕ b1))])
        (by positivity)
    have hp := mul_nonneg (by linarith [hx.2] : (0:ℝ) ≤ 1 - x) hK
    linarith
  · apply T3N_2_ge_of_deriv hμ1 (fun x _ => hd x)
    intro x hx
    rw [hid x]
    have hxw : x ∈ Icc (1 - δ) (1 + δ) := ⟨by linarith [hx.1], hx.2.trans hμ.2⟩
    obtain ⟨l1, l2, l3⟩ := lip x hxw
    rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - 1)] at l1 l2 l3
    have s1 : x * r ≤ r + ρ := by
      have := mul_nonneg hr.le (sub_nonneg.2 hxw.2); nlinarith
    have s2 : r ≤ x * r := le_mul_of_one_le_left hr.le hx.1
    have hs := hslope r (x * r) (by linarith) s2 s1
    have i1 : 2 * (1 - ε) * r * (ϕ (x * r) - ϕ r) ≤ 2 * (1 - ε) * r * (-(c0 * (x * r - r))) :=
      mul_le_mul_of_nonneg_left (by linarith) h1ε
    have i2 : 2 * ε * (a1 * (ϕ (x * a1) - ϕ a1)) ≤ 2 * ε * (L * a1 ^ 2 * (x - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (a1 * (ϕ (x * a1) - ϕ a1))])
        (by positivity)
    have i3 : 2 * ε * κ * (b2 * (ϕ (x * b2) - ϕ b2)) ≤ 2 * ε * κ * (L * b2 ^ 2 * (x - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (b2 * (ϕ (x * b2) - ϕ b2))])
        (by positivity)
    have i4 : 2 * ε * κ * (-(L * b1 ^ 2 * (x - 1))) ≤ 2 * ε * κ * (b1 * (ϕ (x * b1) - ϕ b1)) :=
      mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (b1 * (ϕ (x * b1) - ϕ b1))])
        (by positivity)
    have hp := mul_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x - 1) hK
    linarith

/-- Gap of the cutoff objective `g₀(μ) = 2(Φ(μ r) - Φ(0)) - k μ` away from `μ = 1`. -/
lemma T3N_2_g0_gap {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {r k ρ c0 δ μ : ℝ} (hr : 0 < r)
    (hk : k = 2 * r * ϕ r)
    (hslope : ∀ z1 z2, r - ρ ≤ z1 → z1 ≤ z2 → z2 ≤ r + ρ → ϕ z2 ≤ ϕ z1 - c0 * (z2 - z1))
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδr : r * δ ≤ ρ) (hμ : 0 ≤ μ) (hout : μ ≤ 1 - δ ∨ 1 + δ ≤ μ) :
    T3N_2_Q ϕ μ 0 0 r - k * μ + c0 * r ^ 2 * δ ^ 2 ≤ T3N_2_Q ϕ 1 0 0 r - k * 1 := by
  have hg : ∀ x, HasDerivAt (fun μ => T3N_2_Q ϕ μ 0 0 r - k * μ)
      (2 * (r * ϕ (x * r) - 0 * ϕ (x * 0)) - k * 1) x := by
    intro x
    have hF : (fun μ => T3N_2_Q ϕ μ 0 0 r - k * μ) =
        fun μ => 2 * (cdf ϕ (μ * r) - cdf ϕ (μ * 0)) - k * μ := by
      funext μ; simp only [T3N_2_Q_zero hϕ]
    rw [hF]
    exact (T3N_2_Q_deriv_mu hϕ x 0 r).sub ((hasDerivAt_id' x).const_mul k)
  have hh : ∀ x, HasDerivAt
      (fun μ => T3N_2_Q ϕ μ 0 0 r - k * μ + c0 * r ^ 2 * ((μ - 1) * (μ - 1)))
      (2 * (r * ϕ (x * r) - 0 * ϕ (x * 0)) - k * 1 + c0 * r ^ 2 * (1 * (x - 1) + (x - 1) * 1)) x :=
    fun x => (hg x).add ((((hasDerivAt_id' x).sub_const 1).mul
      ((hasDerivAt_id' x).sub_const 1)).const_mul (c0 * r ^ 2))
  have hρ : 0 ≤ ρ := le_trans (mul_nonneg hr.le hδ) hδr
  have gl : T3N_2_Q ϕ (1 - δ) 0 0 r - k * (1 - δ) + c0 * r ^ 2 * δ ^ 2 ≤
      T3N_2_Q ϕ 1 0 0 r - k * 1 := by
    have := T3N_2_le_of_deriv (by linarith : 1 - δ ≤ 1) (fun x _ => hh x) (by
      intro x hx
      have s1 : r - ρ ≤ x * r := by
        have := mul_nonneg hr.le (sub_nonneg.2 hx.1); nlinarith
      have s2 : x * r ≤ r := mul_le_of_le_one_left hr.le hx.2
      have hs := hslope (x * r) r s1 s2 (by linarith)
      have := mul_le_mul_of_nonneg_left (show c0 * (r - x * r) ≤ ϕ (x * r) - ϕ r by linarith)
        (by positivity : (0:ℝ) ≤ 2 * r)
      rw [hk]; linarith)
    beta_reduce at this
    linarith
  have gr : T3N_2_Q ϕ (1 + δ) 0 0 r - k * (1 + δ) + c0 * r ^ 2 * δ ^ 2 ≤
      T3N_2_Q ϕ 1 0 0 r - k * 1 := by
    have := T3N_2_ge_of_deriv (by linarith : 1 ≤ 1 + δ) (fun x _ => hh x) (by
      intro x hx
      have s1 : x * r ≤ r + ρ := by
        have := mul_nonneg hr.le (sub_nonneg.2 hx.2); nlinarith
      have s2 : r ≤ x * r := le_mul_of_one_le_left hr.le hx.1
      have hs := hslope r (x * r) (by linarith) s2 s1
      have := mul_le_mul_of_nonneg_left (show ϕ (x * r) - ϕ r ≤ -(c0 * (x * r - r)) by linarith)
        (by positivity : (0:ℝ) ≤ 2 * r)
      rw [hk]; linarith)
    beta_reduce at this
    linarith
  rcases hout with h | h
  · have := T3N_2_le_of_deriv h (fun x _ => hg x) (by
      intro x hx
      have hx0 : 0 ≤ x := hμ.trans hx.1
      have : ϕ r ≤ ϕ (x * r) := T3N_2_phi_le_of_abs_le hϕ (by
        rw [abs_of_nonneg (mul_nonneg hx0 hr.le), abs_of_pos hr]
        exact mul_le_of_le_one_left hr.le (by linarith [hx.2]))
      rw [hk]; nlinarith)
    beta_reduce at this
    linarith
  · have := T3N_2_ge_of_deriv h (fun x _ => hg x) (by
      intro x hx
      have : ϕ (x * r) ≤ ϕ r := T3N_2_phi_le_of_abs_le hϕ (by
        rw [abs_of_pos hr, abs_of_nonneg (mul_nonneg (by linarith [hx.1]) hr.le)]
        exact le_mul_of_one_le_left hr.le (by linarith [hx.1]))
      rw [hk]; nlinarith)
    beta_reduce at this
    linarith

lemma T3N_2_admissible {r a1 b1 b2 ε κ : ℝ} (hr : 0 ≤ r) (hrb1 : r < b1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hεκ : 0 ≤ ε * κ) (hεκ1 : ε * κ ≤ 1) :
    IsAdmissible (tpert r a1 b1 b2 ε κ) := by
  have annb : ∀ a b x, 0 ≤ ann a b x ∧ ann a b x ≤ 1 := by
    intro a b x; unfold ann; split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · show Measurable (fun x => cutoff r x - ε * ann a1 r x + ε * κ * ann b1 b2 x)
    rw [T3N_2_cutoff_eq_ann]
    exact ((T3N_2_ann_meas 0 r).sub ((T3N_2_ann_meas a1 r).const_mul ε)).add
      ((T3N_2_ann_meas b1 b2).const_mul (ε * κ))
  · intro x
    by_cases h : |x| ≤ r
    · have h3 : ann b1 b2 x = 0 := by
        unfold ann; rw [if_neg]; intro h'; linarith [h'.1]
      obtain ⟨p0, p1⟩ := annb a1 r x
      have := mul_le_mul_of_nonneg_left p1 hε
      have := mul_nonneg hε p0
      simp only [tpert, cutoff, if_pos h, h3]
      constructor <;> nlinarith
    · have h1 : ann a1 r x = 0 := by
        unfold ann; rw [if_neg]; intro h'; exact h h'.2
      obtain ⟨p0, p1⟩ := annb b1 b2 x
      have := mul_le_mul_of_nonneg_left p1 hεκ
      have := mul_nonneg hεκ p0
      simp only [tpert, cutoff, if_neg h, h1]
      constructor <;> nlinarith
  · apply HasCompactSupport.is_zero_at_infty
    apply HasCompactSupport.intro (isCompact_Icc (a := -max r b2) (b := max r b2))
    intro x hx
    have hx' : max r b2 < |x| := by
      by_contra hc; push Not at hc
      exact hx (abs_le.1 hc)
    have h1 : ¬ |x| ≤ r := by intro h; linarith [le_max_left r b2]
    simp only [tpert, cutoff, ann, if_neg h1]
    rw [if_neg (fun h => h1 h.2), if_neg (fun h => by linarith [h.2, le_max_right r b2])]
    ring

lemma T3N_2_E_window {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ r a1 b1 b2 ε κ : ℝ} (hμ : 0 < μ)
    (hr : 0 ≤ r) (ha1 : 0 ≤ a1) (ha1r : a1 ≤ r) (hb1 : 0 ≤ b1) (hb12 : b1 ≤ b2)
    (htr : ∀ b, T3N_2_P ϕ r a1 b1 b2 ε κ μ b ≤ T3N_2_P ϕ r a1 b1 b2 ε κ μ 0) :
    E ϕ μ (tpert r a1 b1 b2 ε κ) = T3N_2_P ϕ r a1 b1 b2 ε κ μ 0 := by
  rw [E, if_pos hμ]
  apply IsGreatest.csSup_eq
  refine ⟨⟨0, T3N_2_payoff hϕ hμ hr ha1 ha1r hb1 hb12 ε κ 0⟩, ?_⟩
  rintro _ ⟨b, rfl⟩
  beta_reduce
  rw [T3N_2_payoff hϕ hμ hr ha1 ha1r hb1 hb12 ε κ b]
  exact htr b

lemma T3N_2_E_upper {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {μ r a1 b1 b2 ε κ : ℝ} (hμ : 0 ≤ μ)
    (hr : 0 ≤ r) (ha1 : 0 ≤ a1) (ha1r : a1 ≤ r) (hb1 : 0 ≤ b1) (hb12 : b1 ≤ b2)
    (hε : 0 ≤ ε) (hεκ : 0 ≤ ε * κ) :
    E ϕ μ (tpert r a1 b1 b2 ε κ) ≤ T3N_2_Q ϕ μ 0 0 r + ε * κ := by
  rcases hμ.lt_or_eq with hμ | hμ
  · rw [E, if_pos hμ]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨b, rfl⟩
    beta_reduce
    rw [T3N_2_payoff hϕ hμ hr ha1 ha1r hb1 hb12 ε κ b]
    have q1 := T3N_2_Q_nonneg hϕ (b := b) hμ.le ha1 ha1r
    have q2 := T3N_2_Q_le_one hϕ (b := b) hμ.le hb1 hb12
    have c := T3N_2_C_le_zero hϕ hμ hr b
    have := mul_nonneg hε q1
    have := mul_le_mul_of_nonneg_left q2 hεκ
    linarith
  · subst hμ
    rw [E, if_neg (lt_irrefl 0), T3N_2_Q_zero hϕ]
    simp only [zero_mul, sub_self, mul_zero, zero_add]
    exact hεκ

lemma T3N_2_ev (C D : ℝ) (hD : 0 < D) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε * C ≤ D := by
  have : Tendsto (fun ε : ℝ => ε * C) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε * C) (𝓝 0) (𝓝 (0 * C)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact (this.eventually (Iic_mem_nhds hD)).mono fun _ h => h

/-- Step 4 (pp. 62–65): a feasible transfer for precision `1` under cost `H(r) μ` that is
strictly cheaper than the cutoff `r`. -/
lemma exists_cheap_transfer {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {r y v : ℝ} (hr : 0 < r)
    (hry : r < y) (hv0 : 0 < v) (hv1 : v < 1) (hϕy : 0 < ϕ y) (hηy : etaReal ϕ y < v)
    (hϕr : 0 < ϕ r) (hηr : etaReal ϕ r = v)
    (hbelow : ∀ z, 0 < z → z < r → 0 < ϕ z ∧ etaReal ϕ z < v) :
    ∃ t, FeasibleFor5 ϕ (fun μ => Hfun ϕ r * μ) 1 t ∧ E ϕ 1 t < Gfun ϕ r := by
  obtain ⟨δA, δB, hδA, hδAr, hδB, hyb, hpA, hmA, hpB, hmB, hineq⟩ :=
    perturbation_sets hϕ hr hry hv0 hv1 hϕy hηy hϕr hηr hbelow
  set a1 := r - δA with ha1def
  set b1 := y - δB with hb1def
  set b2 := y + δB with hb2def
  set pA := cdf ϕ r - cdf ϕ a1 with hpAdef
  set mA := r * ϕ r - a1 * ϕ a1 with hmAdef
  set pB := cdf ϕ b2 - cdf ϕ b1 with hpBdef
  set mB := b2 * ϕ b2 - b1 * ϕ b1 with hmBdef
  have ha1 : 0 ≤ a1 := by linarith
  have ha1r : a1 ≤ r := by linarith
  have hrb1 : r < b1 := hyb
  have hb1 : 0 ≤ b1 := by linarith
  have hb12 : b1 ≤ b2 := by linarith
  have hrb2 : r ≤ b2 := by linarith
  have hb2 : 0 ≤ b2 := by linarith
  set κ := mA / mB with hκdef
  have hκ : 0 < κ := div_pos hmA hmB
  have hbal : κ * mB = mA := div_mul_cancel₀ mA hmB.ne'
  have hκp : κ * pB < pA := by
    rw [hκdef, div_mul_eq_mul_div, div_lt_iff₀ hmB]; linarith [hineq]
  set k := Hfun ϕ r with hkdef
  have hk : k = 2 * r * ϕ r := rfl
  have hder : deriv ϕ r < 0 := by
    have h := hηr
    unfold etaReal at h
    rw [div_eq_iff hϕr.ne'] at h
    by_contra hc; push Not at hc
    have := mul_nonneg hr.le hc
    have := mul_pos hv0 hϕr
    linarith
  obtain ⟨ρ, c0, hρ, hc0, hslope⟩ := T3N_2_slope hϕ hder
  obtain ⟨L, hL0, hL⟩ := T3N_2_lip hϕ (2 * (b2 + 1))
  set R := 2 * (b2 + 1) with hRdef
  set δ := min (1 / 2) (ρ / (2 * r)) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδr2 : r * δ ≤ ρ / 2 := by
    have h1 : r * δ ≤ r * (ρ / (2 * r)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le
    have h2 : r * (ρ / (2 * r)) = ρ / 2 := by field_simp
    linarith
  have hδr : r * δ ≤ ρ := by linarith
  set β := min (min 1 (ρ / 4)) (r / 2) with hβdef
  have hβ0 : 0 < β := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hβ1 : β ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hβρ : β ≤ ρ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hβr : β ≤ r / 2 := min_le_right _ _
  have hwin : ∀ μ ∈ Icc (1 - δ) (1 + δ), ∀ b ∈ Icc 0 β,
      r - ρ ≤ μ * (r - b) ∧ μ * (r + b) ≤ r + ρ := by
    intro μ hμ b hb
    constructor
    · have h1 : (1 - δ) * (r - b) ≤ μ * (r - b) :=
        mul_le_mul_of_nonneg_right hμ.1 (by linarith [hb.2])
      have h2 : 0 ≤ δ * b := mul_nonneg hδ0.le hb.1
      linarith [hb.2]
    · have h1 : μ * (r + b) ≤ (1 + δ) * (r + b) :=
        mul_le_mul_of_nonneg_right hμ.2 (by linarith [hb.1])
      have h2 : δ * b ≤ (1 / 2) * (ρ / 4) := mul_le_mul hδ1 (hb.2.trans hβρ) hb.1 (by norm_num)
      linarith [hb.2]
  have hRw : ∀ μ ∈ Icc (1 - δ) (1 + δ), ∀ b ∈ Icc 0 β, ∀ a, 0 ≤ a → a ≤ b2 →
      μ * (a + b) ∈ Icc (-R) R ∧ μ * (a - b) ∈ Icc (-R) R := by
    intro μ hμ b hb a ha hab
    have hμ0 : 0 ≤ μ := by linarith [hμ.1]
    have hμ2 : μ ≤ 3 / 2 := by linarith [hμ.2]
    have hb1' : b ≤ 1 := hb.2.trans hβ1
    have m1 := mul_le_mul hμ2 (show a + b ≤ b2 + 1 by linarith) (by linarith [hb.1])
      (by norm_num : (0:ℝ) ≤ 3 / 2)
    have m2 := mul_nonneg hμ0 (show 0 ≤ a + b by linarith [hb.1])
    have m3 := mul_le_mul hμ2 hab ha (by norm_num : (0:ℝ) ≤ 3 / 2)
    have m4 := mul_nonneg hμ0 ha
    have m5 := mul_le_mul hμ2 hb1' hb.1 (by norm_num : (0:ℝ) ≤ 3 / 2)
    have m6 := mul_nonneg hμ0 hb.1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hRdef]
  have hRm : ∀ x ∈ Icc (1 - δ) (1 + δ), ∀ a ∈ ({a1, b1, b2} : Set ℝ),
      x * a ∈ Icc (-R) R ∧ a ∈ Icc (-R) R := by
    intro x hx a ha
    have hab : 0 ≤ a ∧ a ≤ b2 := by
      rcases ha with rfl | rfl | rfl
      · exact ⟨ha1, by linarith⟩
      · exact ⟨hb1, hb12⟩
      · exact ⟨hb2, le_rfl⟩
    have := hRw x hx 0 ⟨le_rfl, hβ0.le⟩ a hab.1 hab.2
    simp only [add_zero] at this
    exact ⟨this.1, ⟨by linarith, by linarith⟩⟩
  obtain ⟨ε, ⟨⟨⟨⟨⟨⟨E1, E2⟩, E3⟩, E4⟩, E5⟩, E6⟩, hεpos⟩⟩ :=
    ((((((T3N_2_ev 1 (1 / 2) (by norm_num)).and (T3N_2_ev κ 1 one_pos)).and
      (T3N_2_ev (L * (1 + 2 * κ)) (c0 / 2) (by positivity))).and
      (T3N_2_ev (1 + κ) (c0 * (1 / 4) * β ^ 2) (by positivity))).and
      (T3N_2_ev (L * (a1 ^ 2 + κ * (b1 ^ 2 + b2 ^ 2))) (c0 * r ^ 2 / 2) (by positivity))).and
      (T3N_2_ev (κ + 2 * pA) (c0 * r ^ 2 * δ ^ 2) (by positivity))).and
      eventually_mem_nhdsWithin |>.exists
  have hεp : 0 < ε := hεpos
  have hε : 0 ≤ ε := hεp.le
  have hε2 : ε ≤ 1 / 2 := by linarith only [E1]
  have hεκ : 0 ≤ ε * κ := by positivity
  set t := tpert r a1 b1 b2 ε κ with htdef
  have hεg : ∀ μ ∈ Icc (1 - δ) (1 + δ), ε * (1 + κ) ≤ c0 * μ ^ 2 * β ^ 2 := by
    intro μ hμ
    have h12 : 1 / 2 ≤ μ := by linarith only [hμ.1, hδ1]
    have : 1 / 4 ≤ μ ^ 2 := by
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ μ ^ 2 := by gcongr
    calc ε * (1 + κ) ≤ c0 * (1 / 4) * β ^ 2 := E4
      _ ≤ c0 * μ ^ 2 * β ^ 2 := by gcongr
  have htr : ∀ μ ∈ Icc (1 - δ) (1 + δ), ∀ b,
      T3N_2_P ϕ r a1 b1 b2 ε κ μ b ≤ T3N_2_P ϕ r a1 b1 b2 ε κ μ 0 := fun μ hμ b =>
    T3N_2_truthful_window hϕ hr ha1 ha1r hb1 hb12 hrb2 hε hε2 hκ.le
      (by linarith [hμ.1]) hc0 hslope hL hβ0 (hwin μ hμ) (hRw μ hμ) E3 (hεg μ hμ) b
  have h1w : (1:ℝ) ∈ Icc (1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
  have hE1 : E ϕ 1 t = T3N_2_P ϕ r a1 b1 b2 ε κ 1 0 :=
    T3N_2_E_window hϕ one_pos hr.le ha1 ha1r hb1 hb12 (htr 1 h1w)
  have hQa : T3N_2_Q ϕ 1 0 a1 r = 2 * pA := by rw [T3N_2_Q_zero hϕ, one_mul, one_mul]
  have hQb : T3N_2_Q ϕ 1 0 b1 b2 = 2 * pB := by rw [T3N_2_Q_zero hϕ, one_mul, one_mul]
  have hP1 : T3N_2_P ϕ r a1 b1 b2 ε κ 1 0 =
      T3N_2_Q ϕ 1 0 0 r - ε * (2 * pA) + ε * κ * (2 * pB) := by
    unfold T3N_2_P; rw [hQa, hQb]
  have hQ0 : T3N_2_Q ϕ 1 0 0 r = Gfun ϕ r := by
    rw [T3N_2_Q_zero hϕ, one_mul, mul_zero, T3N_2_cdf_zero hϕ, Gfun]; ring
  have hIC : ∀ μ, 0 ≤ μ → E ϕ μ t - k * μ ≤ E ϕ 1 t - k * 1 := by
    intro μ hμ
    by_cases hw : μ ∈ Icc (1 - δ) (1 + δ)
    · have hμpos : 0 < μ := by linarith [hw.1]
      rw [T3N_2_E_window hϕ hμpos hr.le ha1 ha1r hb1 hb12 (htr μ hw), hE1]
      exact T3N_2_mu_window hϕ hr ha1 hb1 hb12 hε hε2 hκ.le hk hbal hc0 hslope hL hδ0.le hδr
        hRm E5 hw
    · have hout : μ ≤ 1 - δ ∨ 1 + δ ≤ μ := by
        by_contra hc; push Not at hc; exact hw ⟨hc.1.le, hc.2.le⟩
      have g := T3N_2_g0_gap hϕ hr hk hslope hδ0.le (by linarith) hδr hμ hout
      have u := T3N_2_E_upper hϕ hμ hr.le ha1 ha1r hb1 hb12 hε hεκ
      rw [hE1, hP1]
      have hpB0 : 0 ≤ ε * κ * (2 * pB) := by positivity
      linarith
  have hE0 : E ϕ 0 t = 0 := by rw [E, if_neg (lt_irrefl 0)]
  refine ⟨t, ⟨T3N_2_admissible hr.le hrb1 hε (by linarith) hεκ (by linarith), ⟨zero_le_one, hIC⟩,
    ?_⟩, ?_⟩
  · have := hIC 0 le_rfl
    rw [hE0] at this
    show 0 ≤ E ϕ 1 t - k * 1
    linarith
  · rw [hE1, hP1, hQ0]
    have := mul_lt_mul_of_pos_left hκp hεp
    linarith

/-- Theorem 3, (2) ⇒ (3) (pp. 61–65). -/
theorem necessity {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ)
    (H2 : ∀ k : ℝ, 0 < k → ∀ lbar : ℝ, Implementable ϕ (fun μ => k * μ) lbar →
          ∃ d, 0 ≤ d ∧ IsOptimalForTarget ϕ (fun μ => k * μ) lbar (cutoff d)) :
    IncreasingElasticityBelow ϕ := by
  by_contra hnot
  obtain ⟨r, y, v, hr, hry, hv0, hv1, hϕy, hηy, hϕr, hηr, hbelow⟩ := choose_r hϕ hnot
  obtain ⟨t, ht, hlt⟩ := exists_cheap_transfer hϕ hr hry hv0 hv1 hϕy hηy hϕr hηr hbelow
  have hk : 0 < Hfun ϕ r := by unfold Hfun; positivity
  obtain ⟨d, hd, hopt⟩ := H2 _ hk 1 ⟨t, ht⟩
  have hH := feasible_cutoff_H hϕ hd hopt.1
  have hdr : r ≤ d := by
    by_contra h; push Not at h
    have := Hfun_strictMonoOn_of_eta hϕ hr hv1 hbelow ⟨hd, h.le⟩ ⟨hr.le, le_rfl⟩ h
    linarith
  have hE := (cutoff_truthful ϕ hϕ d 1 hd zero_le_one).2
  have h1 := hopt.2.1 t ht
  rw [hE, one_mul] at h1
  have := T3N_2_cdf_mono hϕ hdr
  unfold Gfun at hlt
  linarith

end T3N
end IncentInfoAcq


open MeasureTheory Set Filter Topology

namespace IncentInfoAcq
namespace T3N

end T3N
end IncentInfoAcq

open IncentInfoAcq

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    List.TFAE
      [∀ c : ℝ → ℝ, CostClassC c → ∀ lbar : ℝ, Implementable ϕ c lbar →
          ∃ d, 0 ≤ d ∧ IsOptimalForTarget ϕ c lbar (cutoff d),
        ∀ k : ℝ, 0 < k → ∀ lbar : ℝ, Implementable ϕ (fun μ => k * μ) lbar →
          ∃ d, 0 ≤ d ∧ IsOptimalForTarget ϕ (fun μ => k * μ) lbar (cutoff d),
        IncreasingElasticityBelow ϕ] := by
  tfae_have 1 → 2 := by
    intro h1 k hk lbar himp
    refine h1 (fun μ => k * μ) ?_ lbar himp
    refine ⟨?_, by simp, ?_, ?_⟩
    · exact (contDiff_const.mul contDiff_id).contDiffOn
    · intro x _ y _ hxy
      exact mul_le_mul_of_nonneg_left hxy hk.le
    · exact (LinearMap.mul ℝ ℝ k).convexOn (convex_Ici 0) |>.congr (fun x _ => by simp)
  tfae_have 2 → 3 := fun h2 => T3N.necessity hϕ h2
  tfae_have 3 → 1 := by
    intro h3 c hc lbar himp
    have hl : 0 ≤ lbar := himp.choose_spec.2.1.1
    obtain ⟨zm, -, -, -, hopt⟩ := theorem_4 ϕ hϕ h3 c hc lbar hl
    obtain ⟨z, hz, hopt', -⟩ := hopt himp
    refine ⟨z / lbar, div_nonneg hz.1.1 hl, hopt'⟩
  tfae_finish

