-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.actualExpectedSlidingCashLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:07:57.442217+00:00
-- url     : https://prove2.me/submissions/340b55c8-3a3a-4d75-be9b-c863462457e2

import Theorems.hex_cb.hex_45.Thm_Renaud2019_Parisian_Bridges_actualSlidingCashPathLimit
import Theorems.hex_cf.hex_6c.Thm_Renaud2019_Parisian_Bridges_slidingCashPathEnvelope
import Theorems.hex_e7.hex_1a.Thm_Renaud2019_Parisian_Bridges_expectedSlidingLimitFromPathDCT
import Theorems.hex_9d.hex_9c.Thm_Renaud2019_Parisian_Bridges_nestedBandLeftMeasurable
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (hDm : Measurable (Function.uncurry D)) (x T : ℝ) (hT : 0 < T)
    (hDi : Integrable (D (T+1).toNNReal) P)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hmax : ∀ n, h n ≤ 1) (hlim : Tendsto h atTop (𝓝 0))
    (d f : ℝ → ℝ) (hd : Continuous d) (hf : ∀ z, HasDerivAt f (d z) z)
    (hfB : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hdb : ∀ y, ‖d y‖ ≤ C) (hLip : ∀ u v, |f u-f v| ≤ C*|u-v|)
    (B : ℝ → Ω → ℝ) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hBb : ∀ t ω, ‖B t ω‖ ≤ 1)
    (S : ℝ → Set Ω) (hS : Antitone S) (hmS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1}) :
    let X (s : ℝ) (ω : Ω) := L.X s.toNNReal ω
    let l (s : ℝ) (ω : Ω) := D s.toNNReal ω
    let r (s : ℝ) (ω : Ω) := rightLimit D s.toNNReal ω
    let F (n : ℕ) (s : ℝ) (ω : Ω) :=
        B s ω*(f (x+X (s+h n) ω-l s ω)-f (x+X (s+h n) ω-l (s+h n) ω))
    let J (ω : Ω) := ∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s) then
         B t ω*(∫ u in Ioo (0:ℝ) 1, d (x+X t ω-((1-u)*l t ω+u*r t ω))) else 0)
          ∂(dividendMeasure D ω).restrict (Icc 0 (T+1))
    Integrable J P ∧ Tendsto (fun n => (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,F n s ω ∂P)/(h n))
      atTop (𝓝 (∫ ω,J ω ∂P)) := by
  classical
  dsimp only
  letI : IsProbabilityMeasure P := L.isProbability
  let X (s : ℝ) (ω : Ω) := L.X s.toNNReal ω
  let l (s : ℝ) (ω : Ω) := D s.toNNReal ω
  let r (s : ℝ) (ω : Ω) := rightLimit D s.toNNReal ω
  let F (n : ℕ) (s : ℝ) (ω : Ω) :=
      B s ω*(f (x+X (s+h n) ω-l s ω)-f (x+X (s+h n) ω-l (s+h n) ω))
  let J (ω : Ω) := ∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s) then
       B t ω*(∫ u in Ioo (0:ℝ) 1, d (x+X t ω-((1-u)*l t ω+u*r t ω))) else 0)
        ∂(dividendMeasure D ω).restrict (Icc 0 (T+1))
  let V := (volume : Measure ℝ).restrict (Ioo 0 T)
  letI : IsFiniteMeasure V := ⟨by
    change ((volume : Measure ℝ).restrict (Ioo 0 T)) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let A : Set (ℝ × Ω) := {z | z.2 ∈ S z.1}
  let G (n : ℕ) (z : ℝ × Ω) := (A.indicator (Function.uncurry (F n)) z)/(h n)
  have hSm (s : ℝ) : MeasurableSet (S s) := (measurable_const.prodMk measurable_id) hmS
  have hmK : Measurable (fun z : ℝ × Ω => (z.1.toNNReal,z.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hmX : Measurable (Function.uncurry X) := (chat04_levy_joint_time_state_measurable L).comp hmK
  have hml : Measurable (Function.uncurry l) := hDm.comp hmK
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hf z).continuousAt)
  have hmF (n : ℕ) : Measurable (Function.uncurry (F n)) := by
    have H : Measurable (fun z : ℝ × Ω => (z.1+h n,z.2)) :=
      (measurable_fst.add_const _).prodMk measurable_snd
    exact hBm.mul ((hfc.measurable.comp ((measurable_const.add (hmX.comp H)).sub hml)).sub
      (hfc.measurable.comp ((measurable_const.add (hmX.comp H)).sub (hml.comp H))))
  have hmG (n : ℕ) : Measurable (G n) := ((hmF n).indicator hmS).div_const _
  have hb (n : ℕ) (s : ℝ) (ω : Ω) : ‖G n (s,ω)‖ ≤ (h n)⁻¹ := by
    unfold G
    by_cases H : ω ∈ S s
    · rw [indicator_of_mem (show (s,ω) ∈ A from H),norm_div,Real.norm_eq_abs (h n),abs_of_pos (hh n)]
      apply (div_le_iff₀ (hh n)).2
      rw [inv_mul_cancel₀ (hh n).ne']
      change ‖B s ω*(f (x+X (s+h n) ω-l s ω)-f (x+X (s+h n) ω-l (s+h n) ω))‖ ≤ 1
      rw [norm_mul, Real.norm_eq_abs]
      have h₁ := hfB (x+X (s+h n) ω-l s ω)
      have h₂ := hfB (x+X (s+h n) ω-l (s+h n) ω)
      exact mul_le_one₀ (hBb s ω) (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [indicator_of_notMem (show (s,ω) ∉ A from H),zero_div,norm_zero]
      exact inv_nonneg.mpr (hh n).le
  have hiG (n : ℕ) : Integrable (G n) (V.prod P) := by
    apply (integrable_const ((h n)⁻¹)).mono (hmG n).aestronglyMeasurable
    exact Eventually.of_forall (fun z => (hb n z.1 z.2).trans (le_abs_self _))
  have hL (n : ℕ) (ω : Ω) : (∫ s, G n (s,ω) ∂V) =
      (∫ s in Ioo (0:ℝ) T, if ω ∈ S s then F n s ω else 0)/(h n) := by
    rw [← integral_div]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro s
    change (A.indicator (Function.uncurry (F n)) (s,ω))/(h n) = (if ω ∈ S s then F n s ω else 0)/(h n)
    by_cases H : ω ∈ S s
    · rw [indicator_of_mem (show (s,ω) ∈ A from H),if_pos H]; rfl
    · rw [indicator_of_notMem (show (s,ω) ∉ A from H),if_neg H]
  have hR (n : ℕ) (s : ℝ) : (∫ ω, G n (s,ω) ∂P) = (∫ ω in S s,F n s ω ∂P)/(h n) := by
    rw [← integral_div,← integral_indicator (hSm s)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    change A.indicator (Function.uncurry (F n)) (s,ω)/(h n) =
      (S s).indicator (fun a => F n s a/(h n)) ω
    by_cases H : ω ∈ S s
    · rw [indicator_of_mem H,indicator_of_mem (show (s,ω) ∈ A from H)]
      <;> rfl
    · rw [indicator_of_notMem H,indicator_of_notMem (show (s,ω) ∉ A from H),zero_div]
  have hP (ω : Ω) : Tendsto (fun n => ∫ s, G n (s,ω) ∂V) atTop (𝓝 (J ω)) := by
    simp_rw [hL]
    have hmA' : MeasurableSet {s : ℝ | ω ∈ S s} := (measurable_id.prodMk measurable_const) hmS
    have hmLeft := Renaud2019.Parisian.Bridges.nestedBandLeftMeasurable S hS hSm
    have hmLeft' : MeasurableSet {t : ℝ | ∀ s<t, ω ∈ S s} :=
      (measurable_id.prodMk measurable_const) hmLeft
    exact Renaud2019.Parisian.Bridges.actualSlidingCashPathLimit L D hD ω h hh hmax hlim d
      (fun t => B t ω) f hd (hBc ω) hf C hC hdb (fun t => hBb t ω) x T hT
      {s | ω ∈ S s} (fun _ _ hst hω => hS hst hω) hmA' hmLeft'
  have hEnv (n : ℕ) (ω : Ω) : ‖∫ s, G n (s,ω) ∂V‖ ≤ C*D (T+1).toNNReal ω := by
    rw [hL]
    have hmX' : Measurable (fun s => X s ω) := hmX.comp (measurable_id.prodMk measurable_const)
    have hml' : Monotone (fun s => l s ω) :=
      fun _ _ hst => hD.2.1 ω (Real.toNNReal_mono hst)
    have hD₀ (s : ℝ) (hs : 0 ≤ s) : 0 ≤ l s ω := by
      simpa only [l,hD.1 ω] using hD.2.1 ω (show (0:ℝ≥0) ≤ s.toNNReal from bot_le)
    exact Renaud2019.Parisian.Bridges.slidingCashPathEnvelope T (h n) hT.le (hh n) (hmax n)
      (fun s => X s ω) (fun s => l s ω) (fun s => B s ω) f hmX' (hBc ω).measurable hml' hD₀
      hfc.measurable C hC hLip (fun t => hBb t ω) {s | ω ∈ S s}
      ((measurable_id.prodMk measurable_const) hmS) x
  have HH := Renaud2019.Parisian.Bridges.expectedSlidingLimitFromPathDCT P V G hmG hiG J _
    (hDi.const_mul C) (fun n => Eventually.of_forall (hEnv n)) (Eventually.of_forall hP)
  simp_rw [hR,integral_div] at HH
  refine ⟨?_, HH⟩
  apply (hDi.const_mul C).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hiG n).swap.integral_prod_left.aestronglyMeasurable)
      (Eventually.of_forall hP))
  exact Eventually.of_forall (fun ω =>
    le_of_tendsto' ((hP ω).norm) (fun n => hEnv n ω))
