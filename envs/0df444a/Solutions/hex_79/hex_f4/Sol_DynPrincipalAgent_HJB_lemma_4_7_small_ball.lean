-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_4_7_small_ball
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:02:01.719078+00:00
-- url     : https://prove2.me/submissions/5fa6fefb-11fb-428c-be1c-d09a390b011a

import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Theorems.hex_a2.hex_11.Thm_ProbabilityTheory_IsBrownianReal_reflection

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace BM47

/-- Mass of a centred Gaussian on a symmetric interval: `N(0,v)((-b,b)) ≤ 2b/√(2πv)`. -/
theorem gaussian_Ioo_le {v : ℝ≥0} (hv : v ≠ 0) (b : ℝ) (hb : 0 ≤ b) :
    (gaussianReal 0 v).real (Ioo (-b) b) ≤ 2 * b / Real.sqrt (2 * Real.pi * v) := by
  set c : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hpdf : ∀ x, gaussianPDF 0 v x ≤ ENNReal.ofReal c := by
    intro x
    unfold gaussianPDF
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    have : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [sq_nonneg (x - 0)]
      · positivity
    calc c * Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ c * 1 := mul_le_mul_of_nonneg_left this hc0
      _ = c := mul_one c
  have hle : gaussianReal 0 v (Ioo (-b) b) ≤ ENNReal.ofReal c * ENNReal.ofReal (2 * b) := by
    rw [gaussianReal_apply 0 hv]
    calc ∫⁻ x in Ioo (-b) b, gaussianPDF 0 v x ≤ ∫⁻ _ in Ioo (-b) b, ENNReal.ofReal c :=
          lintegral_mono hpdf
      _ = ENNReal.ofReal c * ENNReal.ofReal (2 * b) := by
          rw [setLIntegral_const, Real.volume_Ioo]
          congr 2; ring
  have := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal (by linarith)] at this
  rw [measureReal_def]
  calc (gaussianReal 0 v (Ioo (-b) b)).toReal ≤ c * (2 * b) := this
    _ = 2 * b / Real.sqrt (2 * Real.pi * v) := by rw [hc]; ring

/-- For a Brownian motion `W` and `b > a ≥ 0`, the event that `W` stays below `a` on a countable
dense subset of `[0, δ]` (containing `δ`) is disjoint, on continuous paths, from the event that
the running maximum reaches `b`. -/
theorem key {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsBrownianReal X P) (t δ : ℝ≥0) (hδ : 0 < δ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b) :
    P.real {ω | ∀ s ∈ Icc t (t + δ), -a < X s ω - X t ω} ≤
      1 - 2 * P.real {ω | b ≤ -(X (t + δ) ω - X t ω)} := by
  set W : ℝ≥0 → Ω → ℝ := fun s ω => -(X (t + s) ω - X t ω) with hWdef
  have hW : IsBrownianReal W P := (hX.shift t).neg
  have hrefl := hW.reflection (t := δ) (c := b) hδ (by linarith)
  set A := {ω | (b : EReal) ≤ ⨆ s ≤ δ, (W s ω : EReal)} with hA
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set D' : Set ℝ≥0 := insert δ D ∩ Iic δ with hD'
  have hD'c : D'.Countable := (hDc.insert δ).mono inter_subset_left
  set E' := ⋂ q ∈ D', {ω | W q ω < a} with hE'
  have hE'm : NullMeasurableSet E' P := by
    refine NullMeasurableSet.biInter hD'c (fun q _ => ?_)
    exact nullMeasurableSet_lt (hW.aemeasurable q) aemeasurable_const
  set E := {ω | ∀ s ∈ Icc t (t + δ), -a < X s ω - X t ω} with hE
  have hEE' : E ⊆ E' := by
    intro ω hω
    simp only [hE', mem_iInter, mem_setOf_eq]
    intro q hq
    have hq' : q ≤ δ := hq.2
    have := hω (t + q) ⟨le_self_add, add_le_add le_rfl hq'⟩
    simp only [hWdef]; linarith
  have hAE' : A ∩ E' ⊆ {ω | ¬ Continuous (W · ω)} := by
    rintro ω ⟨hωA, hωE⟩ hcont
    simp only [hE', mem_iInter, mem_setOf_eq] at hωE
    have hlt : ((a : ℝ) : EReal) < ⨆ s ≤ δ, (W s ω : EReal) :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hab) hωA
    rw [lt_iSup_iff] at hlt
    obtain ⟨s, hs⟩ := hlt
    rw [lt_iSup_iff] at hs
    obtain ⟨hsδ, hs⟩ := hs
    have has : a < W s ω := EReal.coe_lt_coe_iff.1 hs
    rcases lt_or_eq_of_le hsδ with hlt' | heq
    · have hU : IsOpen ({u | a < W u ω} ∩ Iio δ) :=
        (isOpen_lt continuous_const hcont).inter isOpen_Iio
      obtain ⟨q, hqD, hqU⟩ := hDd.exists_mem_open hU ⟨s, has, hlt'⟩
      have := hωE q ⟨Or.inr hqD, mem_Iic.2 (le_of_lt hqU.2)⟩
      have hq1 : a < W q ω := hqU.1
      linarith
    · have := hωE δ ⟨Or.inl rfl, mem_Iic.2 le_rfl⟩
      rw [heq] at has
      linarith
  have hnull : P {ω | ¬ Continuous (W · ω)} = 0 := by
    have := hW.cont
    rw [ae_iff] at this
    exact this
  have hAE'0 : P (A ∩ E') = 0 := measure_mono_null hAE' hnull
  have h1 : P (A ∩ E') + P (A \ E') = P A := measure_inter_add_sdiff₀ A hE'm
  have h2 : P (A \ E' ∪ E') = P (A \ E') + P E' :=
    measure_union₀ hE'm (Disjoint.aedisjoint disjoint_sdiff_left)
  have h3 : P A + P E' ≤ 1 := by
    rw [← h1, hAE'0, zero_add, ← h2]
    exact prob_le_one
  have h4 : P E ≤ P E' := measure_mono hEE'
  have h5 : P A + P E ≤ 1 := le_trans (add_le_add le_rfl h4) h3
  have h6 : P.real A + P.real E ≤ 1 := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h5)
  have h7 : P.real A = 2 * P.real {ω | b ≤ W δ ω} := hrefl
  simp only [hWdef] at h7
  linarith

/-- **Small-ball estimate in the proof of Lemma 4.7.** For a Brownian motion `X`, `t ≥ 0`,
`δ > 0` and `a ≥ 0`,
`P(X_s - X_t > -a for all s ∈ [t, t+δ]) ≤ 2a/√(2πδ)`. -/
theorem small_ball {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsBrownianReal X P) (t δ : ℝ≥0) (hδ : 0 < δ) (a : ℝ)
    (ha : 0 ≤ a) :
    P.real {ω | ∀ s ∈ Icc t (t + δ), -a < X s ω - X t ω} ≤
      2 * a / Real.sqrt (2 * Real.pi * δ) := by
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hsq : 0 < Real.sqrt (2 * Real.pi * δ) := by
    apply Real.sqrt_pos.2
    have : (0 : ℝ) < δ := hδ
    positivity
  -- law of `W_δ = -(X_{t+δ} - X_t)` and of `-W_δ`
  have hL : HasLaw (fun ω => -(X (t + δ) ω - X t ω)) (gaussianReal 0 δ) P :=
    ((hX.shift t).neg).hasLaw_eval δ
  have hL' : HasLaw (fun ω => X (t + δ) ω - X t ω) (gaussianReal 0 δ) P :=
    (hX.shift t).hasLaw_eval δ
  have hbound : ∀ b : ℝ, a < b →
      P.real {ω | ∀ s ∈ Icc t (t + δ), -a < X s ω - X t ω} ≤
        2 * b / Real.sqrt (2 * Real.pi * δ) := by
    intro b hab
    have hb : 0 ≤ b := by linarith
    have hk := key P X hX t δ hδ a b ha hab
    have hup : P.real {ω | b ≤ -(X (t + δ) ω - X t ω)} =
        (gaussianReal 0 δ).real (Ici b) :=
      hL.measureReal_eq (p := fun x => b ≤ x) measurableSet_Ici
    have hlo : P.real {ω | b ≤ -(X (t + δ) ω - X t ω)} =
        (gaussianReal 0 δ).real (Iic (-b)) := by
      have := hL'.measureReal_eq (p := fun x => x ≤ -b) measurableSet_Iic
      rw [show {ω | b ≤ -(X (t + δ) ω - X t ω)} = {ω | X (t + δ) ω - X t ω ≤ -b} by
        ext ω; simp only [mem_setOf_eq]; constructor <;> intro h <;> linarith]
      exact this
    have hsplit : (gaussianReal 0 δ).real (Iic (-b)) + (gaussianReal 0 δ).real (Ioo (-b) b) +
        (gaussianReal 0 δ).real (Ici b) = 1 := by
      have hu : Iic (-b) ∪ Ioo (-b) b ∪ Ici b = univ := by
        ext x; simp only [mem_union, mem_Iic, mem_Ioo, mem_Ici, mem_univ, iff_true]
        by_cases h1 : x ≤ -b
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : b ≤ x
          · exact Or.inr h2
          · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      rw [← measureReal_union (by
          rw [Set.disjoint_left]; intro x h1 h2; simp at h1 h2; linarith [h2.1])
          measurableSet_Ioo,
        ← measureReal_union (by
          rw [Set.disjoint_left]; intro x h1 h2
          simp only [mem_union, mem_Iic, mem_Ioo, mem_Ici] at h1 h2
          rcases h1 with h1 | ⟨_, h1⟩ <;> linarith)
          measurableSet_Ici, hu]
      simp
    have hg := gaussian_Ioo_le hδ0 b hb
    linarith
  -- let `b ↓ a`
  apply le_of_forall_pos_le_add
  intro ε hε
  have := hbound (a + ε * Real.sqrt (2 * Real.pi * δ) / 2) (by
    have : 0 < ε * Real.sqrt (2 * Real.pi * δ) / 2 := by positivity
    linarith)
  calc _ ≤ 2 * (a + ε * Real.sqrt (2 * Real.pi * δ) / 2) / Real.sqrt (2 * Real.pi * δ) := this
    _ = 2 * a / Real.sqrt (2 * Real.pi * δ) + ε := by field_simp

/-- The form used in the proof of Lemma 4.7: with `a = Kδ`,
`P(inf_{t ≤ s ≤ t+δ} (X_s - X_t) > -Kδ) ≤ K√δ`. -/
theorem small_ball_sqrt {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsBrownianReal X P) (t δ : ℝ≥0) (hδ : 0 < δ) (K : ℝ)
    (hK : 0 ≤ K) :
    P.real {ω | ∀ s ∈ Icc t (t + δ), -(K * δ) < X s ω - X t ω} ≤ K * Real.sqrt δ := by
  have hd : (0 : ℝ) < δ := hδ
  have h := small_ball P X hX t δ hδ (K * δ) (by positivity)
  refine h.trans ?_
  have hsδ : 0 < Real.sqrt (δ : ℝ) := Real.sqrt_pos.2 hd
  have hpi : 2 ≤ Real.sqrt (2 * Real.pi) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
  rw [show (2 : ℝ) * Real.pi * δ = (2 * Real.pi) * δ by ring,
    Real.sqrt_mul (by positivity), div_le_iff₀ (by positivity)]
  rw [show K * Real.sqrt δ * (Real.sqrt (2 * Real.pi) * Real.sqrt δ) =
      K * Real.sqrt (2 * Real.pi) * (Real.sqrt δ * Real.sqrt δ) by ring,
    Real.mul_self_sqrt hd.le]
  have hKd : 0 ≤ K * (δ : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpi hKd]

end BM47
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsBrownianReal X P) (t δ : ℝ≥0) (hδ : 0 < δ) (a : ℝ)
    (ha : 0 ≤ a) :
    P.real {ω | ∀ s ∈ Icc t (t + δ), -a < X s ω - X t ω} ≤
      2 * a / Real.sqrt (2 * Real.pi * δ) :=
  DynPrincipalAgent.HJB.BM47.small_ball P X hX t δ hδ a ha
