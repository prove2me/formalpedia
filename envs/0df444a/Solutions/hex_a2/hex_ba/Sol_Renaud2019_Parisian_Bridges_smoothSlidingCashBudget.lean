-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.smoothSlidingCashBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:55:28.040462+00:00
-- url     : https://prove2.me/submissions/49ee71ae-2c11-43c7-8e5d-dd69e0bd9420

import Theorems.hex_b2.hex_38.Thm_Renaud2019_Parisian_Bridges_slidingBudgetsFromAlgebra
import Theorems.hex_a6.hex_d3.Thm_Renaud2019_Parisian_Bridges_discountedBudgetFromSlidingLimits
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T Q₀ cash : ℝ) (hT : 0 ≤ T) (h ε : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (S : ℝ → Set Ω) (hS : Antitone S) (hmS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1})
    (B G Γ K : ℝ → Ω → ℝ) (F : ℕ → ℝ → Ω → ℝ)
    (hmB : Measurable (Function.uncurry B)) (hmG : Measurable (Function.uncurry G))
    (hmΓ : Measurable (Function.uncurry Γ))
    (hmF : ∀ n, Measurable (Function.uncurry (F n)))
    (hB : ∀ s ω, 0 ≤ B s ω ∧ B s ω ≤ 1) (hG : ∀ s ω, 0 ≤ G s ω ∧ G s ω ≤ 1)
    (hF : ∀ n s ω, 0 ≤ F n s ω ∧ F n s ω ≤ 1)
    (C J : ℝ)
    (hQ : Tendsto (fun s => ∫ ω in S s, B s ω*G s ω ∂P) (𝓝[>] (0:ℝ)) (𝓝 Q₀))
    (hC : Tendsto (fun n => (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,
      B s ω*(F n s ω-G (s+h n) ω) ∂P)/(h n)) atTop (𝓝 C))
    (hJ : Tendsto (fun n => (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,
      (B (s+h n) ω-B s ω)*G (s+h n) ω ∂P)/(h n)) atTop (𝓝 J))
    (hΓi : IntegrableOn (fun s => ∫ ω in S s, B s ω*Γ s ω ∂P) (Ioo (0:ℝ) T))
    (hStep : ∀ᶠ n in atTop, ∀ s ∈ Ioo (0:ℝ) T,
      (∫ ω in S s,B s ω*(F n s ω-G s ω) ∂P) ≤
        (h n)*((∫ ω in S s,B s ω*Γ s ω ∂P)+ε n))
    (hKill : (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,B s ω*Γ s ω ∂P)+J ≤ 0)
    (hCash : cash ≤ C) :
    cash ≤ Q₀ := by
  classical
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) T)
  letI : IsFiniteMeasure V := ⟨by
    change ((volume : Measure ℝ).restrict (Ioo 0 T)) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let A : Set (ℝ × Ω) := {z | z.2 ∈ S z.1}
  let Z (n : ℕ) (s : ℝ) (ω : Ω) := B s ω*(F n s ω-G s ω)
  let E (s : ℝ) := ∫ ω in S s,B s ω*Γ s ω ∂P
  obtain ⟨hQ₀,hBudget⟩ := Renaud2019.Parisian.Bridges.slidingBudgetsFromAlgebra
    P T Q₀ hT h hh hlim S hS hmS B G F hmB hmG hmF hB hG hF hQ
  have hSm (s : ℝ) : MeasurableSet (S s) := (measurable_const.prodMk measurable_id) hmS
  have hZmeas (n : ℕ) : Measurable (fun s => ∫ ω in S s, Z n s ω ∂P) := by
    have H : Measurable (Function.uncurry (Z n)) := hmB.mul ((hmF n).sub hmG)
    have H' : StronglyMeasurable (Function.uncurry
      (fun s ω => A.indicator (Function.uncurry (Z n)) (s,ω))) :=
      (H.indicator hmS).stronglyMeasurable
    have hE (s : ℝ) :
        (∫ ω in S s, Z n s ω ∂P) = ∫ ω, A.indicator (Function.uncurry (Z n)) (s,ω) ∂P := by
      rw [← integral_indicator (hSm s)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      rfl
    simp_rw [hE]
    exact H'.integral_prod_right.measurable
  have hZb (n : ℕ) (s : ℝ) (ω : Ω) : |Z n s ω| ≤ 1 := by
    unfold Z
    rw [abs_mul,abs_of_nonneg (hB s ω).1]
    exact mul_le_one₀ (hB s ω).2 (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [(hF n s ω).1,(hG s ω).2],by linarith [(hF n s ω).2,(hG s ω).1]⟩)
  have hZi (n : ℕ) : Integrable (fun s => ∫ ω in S s, Z n s ω ∂P) V := by
    apply Integrable.of_mem_Icc (-1:ℝ) 1 (hZmeas n).aemeasurable
    apply Eventually.of_forall
    intro s
    apply abs_le.mp
    have H : IntegrableOn (Z n s) (S s) P := by
      apply Integrable.of_mem_Icc (-1:ℝ) 1
        ((hmB.mul ((hmF n).sub hmG)).comp (measurable_const.prodMk measurable_id)).aemeasurable
      exact Eventually.of_forall (fun ω => abs_le.mp (hZb n s ω))
    have L := (norm_integral_le_integral_norm (μ := P.restrict (S s)) (Z n s))
    rw [Real.norm_eq_abs] at L
    refine L.trans ((integral_mono H.norm (integrable_const (1:ℝ)) (fun ω => by
      simpa only [Real.norm_eq_abs] using hZb n s ω)).trans ?_)
    have hμ : (P (S s)).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one,ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.one_ne_top]
      exact prob_le_one
    simpa [Measure.real_def] using hμ
  have hE (n : ℕ) (hn : ∀ s ∈ Ioo (0:ℝ) T,
      (∫ ω in S s,Z n s ω ∂P) ≤ (h n)*(E s+ε n)) :
      (∫ s, ∫ ω in S s,Z n s ω ∂P ∂V)/(h n) ≤ (∫ s,E s ∂V)+(V univ).toReal*ε n := by
    apply (div_le_iff₀ (hh n)).2
    have I : Integrable (fun s => E s+ε n) V := hΓi.add (integrable_const _)
    have A₁ := integral_mono_ae (hZi n) (I.const_mul (h n))
      (show ∀ᵐ s ∂V, (∫ ω in S s,Z n s ω ∂P) ≤ (h n)*(E s+ε n) by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
        exact hn s hs)
    rw [integral_const_mul,integral_add hΓi (integrable_const _),integral_const,smul_eq_mul] at A₁
    simpa only [Measure.real_def,mul_comm (h n)] using A₁
  apply Renaud2019.Parisian.Bridges.discountedBudgetFromSlidingLimits _ _ _
    (fun _ => ∫ s,E s ∂V) _ Q₀ C (∫ s,E s ∂V) J cash hQ₀ hC tendsto_const_nhds hJ
    (by simpa using hε.const_mul (V univ).toReal) hKill hCash
  filter_upwards [hStep] with n hn
  have H := hE n hn
  have B := hBudget n
  change _ ≤ (∫ s, ∫ ω in S s,Z n s ω ∂P ∂V)/(h n)+_ at B
  linarith
