-- Prove2me | solution 1 for DynPrincipalAgent.HJB.unit_mean_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:55:25.59039+00:00
-- url     : https://prove2.me/submissions/1f3daa45-1918-44f5-a062-afb62bb7ba15

import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace DynPrincipalAgent.HJB
namespace UI

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

lemma le_min_add_tsub (x c : ℝ≥0∞) : x ≤ min x c + (x - c) := by
  rcases le_total x c with h | h
  · rw [min_eq_left h]; exact le_self_add
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

/-- Vitali-type passage to the limit: unit means pass to a.e. limits under a uniform
tail bound `∫ (Yₙ - c)⁺ ≤ ε`. -/
theorem unit_mean_of_tail [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hY : ∀ n, Measurable (Y n)) (h1 : ∀ n, ∫⁻ ω, Y n ω ∂μ = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ n, ∫⁻ ω, (Y n ω - c) ∂μ ≤ ε) :
    ∫⁻ ω, Z ω ∂μ = 1 := by
  apply le_antisymm
  · calc ∫⁻ ω, Z ω ∂μ = ∫⁻ ω, liminf (fun n => Y n ω) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact hω.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, Y n ω ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hY n).aemeasurable
      _ = 1 := by simp [h1]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨c, hc, hcn⟩ := htail ε (by exact_mod_cast hε)
    have hk : ∀ n, 1 ≤ ∫⁻ ω, min (Y n ω) c ∂μ + ε := by
      intro n
      calc 1 = ∫⁻ ω, Y n ω ∂μ := (h1 n).symm
        _ ≤ ∫⁻ ω, (min (Y n ω) c + (Y n ω - c)) ∂μ :=
            lintegral_mono fun ω => le_min_add_tsub _ _
        _ = ∫⁻ ω, min (Y n ω) c ∂μ + ∫⁻ ω, (Y n ω - c) ∂μ :=
            lintegral_add_left ((hY n).min measurable_const) _
        _ ≤ ∫⁻ ω, min (Y n ω) c ∂μ + ε := by gcongr; exact hcn n
    have hdct : Tendsto (fun n => ∫⁻ ω, min (Y n ω) c ∂μ) atTop (𝓝 (∫⁻ ω, min (Z ω) c ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence' (fun _ => c)
        (fun n => ((hY n).min measurable_const).aemeasurable)
        (fun n => Filter.Eventually.of_forall fun ω => min_le_right _ _)
        (by rw [lintegral_const]; exact ENNReal.mul_ne_top hc (measure_ne_top _ _)) ?_
      filter_upwards [hlim] with ω hω
      exact hω.min tendsto_const_nhds
    have hlim1 : 1 ≤ ∫⁻ ω, min (Z ω) c ∂μ + ε :=
      ge_of_tendsto (hdct.add tendsto_const_nhds) (Filter.Eventually.of_forall hk)
    calc (1 : ℝ≥0∞) ≤ ∫⁻ ω, min (Z ω) c ∂μ + ε := hlim1
      _ ≤ ∫⁻ ω, Z ω ∂μ + ε := by gcongr; exact min_le_left _ _

/-- `x - c ≤ x · 1_{c < x}`. -/
lemma tsub_le_indicator (x c : ℝ≥0∞) : x - c ≤ {y : ℝ≥0∞ | c < y}.indicator id x := by
  by_cases h : c < x
  · rw [indicator_of_mem (show x ∈ {y : ℝ≥0∞ | c < y} from h)]; exact tsub_le_self
  · rw [indicator_of_notMem (show x ∉ {y : ℝ≥0∞ | c < y} from h), tsub_eq_zero_of_le (not_lt.1 h)]

/-- `z · 1_A ≤ (z - a) + a · 1_A`. -/
lemma mul_ind_le (z a : ℝ≥0∞) (b : ℝ≥0∞) (hb : b ≤ 1) : z * b ≤ (z - a) + a * b := by
  calc z * b ≤ ((z - a) + a) * b := by gcongr; exact le_tsub_add
    _ = (z - a) * b + a * b := add_mul _ _ _
    _ ≤ (z - a) + a * b := by
        gcongr
        calc (z - a) * b ≤ (z - a) * 1 := by gcongr
          _ = z - a := mul_one _

/-- Tail bound from domination: if `Y` is dominated on its own upper level sets by `L · Z`
(`∫_{Y > c} Y ≤ L ∫_{Y > c} Z`) and `∫ Y ≤ M`, then
`∫ (Y - c)⁺ ≤ L (∫ (Z - a)⁺ + a M / c)` for all levels `a`. -/
theorem tail_of_dom {Y Z : Ω → ℝ≥0∞} (hY : Measurable Y) (hZ : Measurable Z) {L M c a : ℝ≥0∞}
    (hdom : ∫⁻ ω in {ω | c < Y ω}, Y ω ∂μ ≤ L * ∫⁻ ω in {ω | c < Y ω}, Z ω ∂μ)
    (hM : ∫⁻ ω, Y ω ∂μ ≤ M) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    ∫⁻ ω, (Y ω - c) ∂μ ≤ L * (∫⁻ ω, (Z ω - a) ∂μ + a * (M / c)) := by
  have hA : MeasurableSet {ω | c < Y ω} := measurableSet_lt measurable_const hY
  have h1 : ∫⁻ ω, (Y ω - c) ∂μ ≤ ∫⁻ ω in {ω | c < Y ω}, Y ω ∂μ := by
    rw [← lintegral_indicator hA]
    refine lintegral_mono fun ω => ?_
    have := tsub_le_indicator (Y ω) c
    by_cases h : c < Y ω
    · rw [indicator_of_mem (show ω ∈ {ω | c < Y ω} from h)]; exact tsub_le_self
    · rw [indicator_of_notMem (show ω ∉ {ω | c < Y ω} from h), tsub_eq_zero_of_le (not_lt.1 h)]
  have h2 : ∫⁻ ω in {ω | c < Y ω}, Z ω ∂μ ≤ ∫⁻ ω, (Z ω - a) ∂μ + a * μ {ω | c < Y ω} := by
    rw [← lintegral_indicator hA, ← lintegral_indicator_one hA, ← lintegral_const_mul a
      (measurable_one.indicator hA), ← lintegral_add_left (f := fun ω => Z ω - a) (hZ.sub measurable_const)]
    refine lintegral_mono fun ω => ?_
    by_cases h : ω ∈ {ω | c < Y ω}
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, mul_one]; exact le_tsub_add
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  have h3 : μ {ω | c < Y ω} ≤ M / c := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct), mul_comm]
    calc c * μ {ω | c < Y ω} ≤ c * μ {ω | c ≤ Y ω} := by
          exact mul_le_mul_right (measure_mono fun ω (h : c < Y ω) => le_of_lt h) c
      _ ≤ ∫⁻ ω, Y ω ∂μ := mul_meas_ge_le_lintegral₀ hY.aemeasurable c
      _ ≤ M := hM
  calc ∫⁻ ω, (Y ω - c) ∂μ ≤ L * ∫⁻ ω in {ω | c < Y ω}, Z ω ∂μ := h1.trans hdom
    _ ≤ L * (∫⁻ ω, (Z ω - a) ∂μ + a * (M / c)) := by
        gcongr
        exact h2.trans (by gcongr)

/-- The tails `∫ (Z - a)⁺` of an integrable `Z` vanish as `a → ∞`. -/
lemma tendsto_tail {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) (hfin : ∫⁻ ω, Z ω ∂μ ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ ω, (Z ω - n) ∂μ) atTop (𝓝 0) := by
  have h0 : (0 : ℝ≥0∞) = ∫⁻ ω, (0 : ℝ≥0∞) ∂μ := by simp
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence Z (fun n => hZ.sub measurable_const)
    (fun n => Filter.Eventually.of_forall fun ω => tsub_le_self) hfin ?_
  filter_upwards [ae_lt_top hZ hfin] with ω hω
  have hz : Z ω = (Z ω).toNNReal := (ENNReal.coe_toNNReal hω.ne).symm
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈(Z ω).toNNReal⌉₊) fun n hn => ?_
  refine tsub_eq_zero_of_le ?_
  rw [hz]
  exact_mod_cast (Nat.ceil_le.1 hn)

/-- Unit means pass to a.e. limits when each `Yₙ` is dominated on its upper level sets by a
fixed multiple of the limit. -/
theorem unit_mean_of_dom [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z) (h1 : ∀ n, ∫⁻ ω, Y n ω ∂μ = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hdom : ∀ n (c : ℝ≥0∞), ∫⁻ ω in {ω | c < Y n ω}, Y n ω ∂μ ≤
      L * ∫⁻ ω in {ω | c < Y n ω}, Z ω ∂μ) :
    ∫⁻ ω, Z ω ∂μ = 1 := by
  have hZ1 : ∫⁻ ω, Z ω ∂μ ≤ 1 := by
    calc ∫⁻ ω, Z ω ∂μ = ∫⁻ ω, liminf (fun n => Y n ω) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact hω.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, Y n ω ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hY n).aemeasurable
      _ = 1 := by simp [h1]
  refine unit_mean_of_tail hY h1 hlim fun ε hε => ?_
  -- choose `a` with `L ∫ (Z - a)⁺ ≤ ε/2`, then `c` with `L a / c ≤ ε/2`
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  have hT := tendsto_tail hZ (ne_top_of_le_ne_top ENNReal.one_ne_top hZ1)
  have hT' : Tendsto (fun n : ℕ => L * ∫⁻ ω, (Z ω - n) ∂μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hT (Or.inr hL)
  obtain ⟨a, ha⟩ := ((ENNReal.tendsto_nhds_zero.1 hT') (ε / 2) hε2).exists
  -- `L * (a * (1 / c)) → 0` as `c → ∞`
  have hc' : Tendsto (fun n : ℕ => L * ((a : ℝ≥0∞) * (1 / (n : ℝ≥0∞)))) atTop (𝓝 0) := by
    have h1' : Tendsto (fun n : ℕ => (1 : ℝ≥0∞) / (n : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa only [one_div] using ENNReal.tendsto_inv_nat_nhds_zero
    have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h1' (Or.inr (ENNReal.natCast_ne_top a))) (Or.inr hL)
    simpa using this
  obtain ⟨m, hm, hm1⟩ := (((ENNReal.tendsto_nhds_zero.1 hc') (ε / 2) hε2).and
    (eventually_ge_atTop 1)).exists
  refine ⟨(m : ℝ≥0∞), by simp, fun n => ?_⟩
  calc ∫⁻ ω, (Y n ω - (m : ℝ≥0∞)) ∂μ
      ≤ L * (∫⁻ ω, (Z ω - a) ∂μ + a * (1 / (m : ℝ≥0∞))) :=
        tail_of_dom (hY n) hZ (hdom n _) (h1 n).le (by simp; omega) (by simp)
    _ = L * ∫⁻ ω, (Z ω - a) ∂μ + L * (a * (1 / (m : ℝ≥0∞))) := mul_add _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ha hm
    _ = ε := ENNReal.add_halves ε

end UI
end DynPrincipalAgent.HJB



open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace DynPrincipalAgent.HJB
namespace UI2

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Fatou for tails: a tail bound passes to almost-everywhere limits of a subsequence. -/
lemma tail_lim {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞} (hX : ∀ k, Measurable (X k))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω))) {c B : ℝ≥0∞} (hc : c ≠ ⊤)
    (hB : ∀ k, ∫⁻ ω, (X k ω - c) ∂μ ≤ B) : ∫⁻ ω, (Y ω - c) ∂μ ≤ B := by
  calc ∫⁻ ω, (Y ω - c) ∂μ = ∫⁻ ω, liminf (fun k => X k ω - c) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        exact (ENNReal.Tendsto.sub hω tendsto_const_nhds (Or.inr hc)).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ ω, (X k ω - c) ∂μ) atTop :=
        lintegral_liminf_le' fun k => ((hX k).sub measurable_const).aemeasurable
    _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall hB)

lemma lint_le_set {X Z : Ω → ℝ≥0∞} (hX : Measurable X) {L : ℝ≥0∞}
    (hdom : ∫⁻ ω in {ω | 0 < X ω}, X ω ∂μ ≤ L * ∫⁻ ω in {ω | 0 < X ω}, Z ω ∂μ)
    (hZ1 : ∫⁻ ω, Z ω ∂μ ≤ 1) : ∫⁻ ω, X ω ∂μ ≤ L := by
  have hA : MeasurableSet {ω | 0 < X ω} := measurableSet_lt measurable_const hX
  calc ∫⁻ ω, X ω ∂μ ≤ ∫⁻ ω in {ω | 0 < X ω}, X ω ∂μ := by
        rw [← lintegral_indicator hA]
        refine lintegral_mono fun ω => ?_
        have := UI.tsub_le_indicator (X ω) 0
        rwa [tsub_zero] at this
    _ ≤ L * ∫⁻ ω in {ω | 0 < X ω}, Z ω ∂μ := hdom
    _ ≤ L * 1 := by gcongr; exact (setLIntegral_le_lintegral _ _).trans hZ1
    _ = L := mul_one L

/-- Vitali-type passage to the limit with a two-level approximation: `Yₙ → Z` a.e. with unit
means, each `Yₙ` is an a.e. limit of a subsequence of `X n N`, and every `X n N` is dominated
on its upper level sets by `L · Z`. Then `Z` has unit mean. -/
theorem unit_mean_of_approx [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ≥0∞} {X : ℕ → ℕ → Ω → ℝ≥0∞}
    {Z : Ω → ℝ≥0∞} (hY : ∀ n, Measurable (Y n)) (hX : ∀ n N, Measurable (X n N))
    (hZ : Measurable Z) (h1 : ∀ n, ∫⁻ ω, Y n ω ∂μ = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    (hlimX : ∀ n, ∃ ns : ℕ → ℕ, ∀ᵐ ω ∂μ, Tendsto (fun k => X n (ns k) ω) atTop (𝓝 (Y n ω)))
    {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hdom : ∀ n N (c : ℝ≥0∞), ∫⁻ ω in {ω | c < X n N ω}, X n N ω ∂μ ≤
      L * ∫⁻ ω in {ω | c < X n N ω}, Z ω ∂μ) :
    ∫⁻ ω, Z ω ∂μ = 1 := by
  have hZ1 : ∫⁻ ω, Z ω ∂μ ≤ 1 := by
    calc ∫⁻ ω, Z ω ∂μ = ∫⁻ ω, liminf (fun n => Y n ω) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact hω.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, Y n ω ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hY n).aemeasurable
      _ = 1 := by simp [h1]
  have hM : ∀ n N, ∫⁻ ω, X n N ω ∂μ ≤ L := fun n N => lint_le_set (hX n N) (hdom n N 0) hZ1
  refine UI.unit_mean_of_tail hY h1 hlim fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  have hT := UI.tendsto_tail hZ (ne_top_of_le_ne_top ENNReal.one_ne_top hZ1)
  have hT' : Tendsto (fun n : ℕ => L * ∫⁻ ω, (Z ω - n) ∂μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hT (Or.inr hL)
  obtain ⟨a, ha⟩ := ((ENNReal.tendsto_nhds_zero.1 hT') (ε / 2) hε2).exists
  have hc' : Tendsto (fun n : ℕ => L * ((a : ℝ≥0∞) * (L / (n : ℝ≥0∞)))) atTop (𝓝 0) := by
    have h1' : Tendsto (fun n : ℕ => L / (n : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hL)
    have := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul h1' (Or.inr (ENNReal.natCast_ne_top a))) (Or.inr hL)
    simpa using this
  obtain ⟨m, hm, hm1⟩ := (((ENNReal.tendsto_nhds_zero.1 hc') (ε / 2) hε2).and
    (eventually_ge_atTop 1)).exists
  refine ⟨(m : ℝ≥0∞), by simp, fun n => ?_⟩
  obtain ⟨ns, hns⟩ := hlimX n
  calc ∫⁻ ω, (Y n ω - (m : ℝ≥0∞)) ∂μ
      ≤ L * (∫⁻ ω, (Z ω - a) ∂μ + a * (L / (m : ℝ≥0∞))) :=
        tail_lim (fun k => hX n (ns k)) hns (by simp) fun k =>
          UI.tail_of_dom (hX n (ns k)) hZ (hdom n (ns k) _) (hM n (ns k)) (by simp; omega) (by simp)
    _ = L * ∫⁻ ω, (Z ω - a) ∂μ + L * (a * (L / (m : ℝ≥0∞))) := mul_add _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ha hm
    _ = ε := ENNReal.add_halves ε

end UI2
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ≥0∞} {X : ℕ → ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hY : ∀ n, Measurable (Y n)) (hX : ∀ n N, Measurable (X n N))
    (hZ : Measurable Z) (h1 : ∀ n, ∫⁻ ω, Y n ω ∂μ = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    (hlimX : ∀ n, ∃ ns : ℕ → ℕ, ∀ᵐ ω ∂μ, Tendsto (fun k => X n (ns k) ω) atTop (𝓝 (Y n ω)))
    {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hdom : ∀ n N (c : ℝ≥0∞), ∫⁻ ω in {ω | c < X n N ω}, X n N ω ∂μ ≤
      L * ∫⁻ ω in {ω | c < X n N ω}, Z ω ∂μ) :
    ∫⁻ ω, Z ω ∂μ = 1 :=
  DynPrincipalAgent.HJB.UI2.unit_mean_of_approx hY hX hZ h1 hlim hlimX hL hdom
