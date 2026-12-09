-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingBudgetsFromAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:47:28.360571+00:00
-- url     : https://prove2.me/submissions/42873fe2-c3d6-4df5-a6e3-de45370fc44f

import Theorems.hex_96.hex_03.Thm_Renaud2019_Parisian_Bridges_lowerMaskedTerminalDifference
import Theorems.hex_64.hex_71.Thm_Renaud2019_Parisian_Bridges_slidingInitialTerminalBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T Q₀ : ℝ) (hT : 0 ≤ T) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (S : ℝ → Set Ω) (hS : Antitone S) (hmS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1})
    (B G : ℝ → Ω → ℝ) (F : ℕ → ℝ → Ω → ℝ)
    (hmB : Measurable (Function.uncurry B)) (hmG : Measurable (Function.uncurry G))
    (hmF : ∀ n, Measurable (Function.uncurry (F n)))
    (hB : ∀ s ω, 0 ≤ B s ω ∧ B s ω ≤ 1) (hG : ∀ s ω, 0 ≤ G s ω ∧ G s ω ≤ 1)
    (hF : ∀ n s ω, 0 ≤ F n s ω ∧ F n s ω ≤ 1) :
    let Q (s : ℝ) := ∫ ω in S s, B s ω*G s ω ∂P
    let C (n : ℕ) (s : ℝ) := ∫ ω in S s, B s ω*(F n s ω-G (s+h n) ω) ∂P
    let Z (n : ℕ) (s : ℝ) := ∫ ω in S s, B s ω*(F n s ω-G s ω) ∂P
    let J (n : ℕ) (s : ℝ) := ∫ ω in S s, (B (s+h n) ω-B s ω)*G (s+h n) ω ∂P
    Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 Q₀) →
    Tendsto (fun n => ∫ v in Ioo (0:ℝ) 1, Q (h n*v)) atTop (𝓝 Q₀) ∧
    ∀ n,
      (∫ s in Ioo (0:ℝ) T,C n s)/(h n) - (∫ v in Ioo (0:ℝ) 1,Q (h n*v)) ≤
        (∫ s in Ioo (0:ℝ) T,Z n s)/(h n) + (∫ s in Ioo (0:ℝ) T,J n s)/(h n) := by
  classical
  dsimp only
  intro hQlim
  let Q (s : ℝ) := ∫ ω in S s, B s ω*G s ω ∂P
  let C (n : ℕ) (s : ℝ) := ∫ ω in S s, B s ω*(F n s ω-G (s+h n) ω) ∂P
  let Z (n : ℕ) (s : ℝ) := ∫ ω in S s, B s ω*(F n s ω-G s ω) ∂P
  let J (n : ℕ) (s : ℝ) := ∫ ω in S s, (B (s+h n) ω-B s ω)*G (s+h n) ω ∂P
  let A : Set (ℝ × Ω) := {z | z.2 ∈ S z.1}
  have hSm (s : ℝ) : MeasurableSet (S s) := (measurable_const.prodMk measurable_id) hmS
  have hmInt (f : ℝ → Ω → ℝ) (hf : Measurable (Function.uncurry f)) :
      Measurable (fun s => ∫ ω in S s, f s ω ∂P) := by
    have H := (hf.indicator (show MeasurableSet A from hmS)).stronglyMeasurable
    have H' : StronglyMeasurable (Function.uncurry
      (fun s ω => A.indicator (Function.uncurry f) (s,ω))) := H
    have hE (s : ℝ) :
        (∫ ω in S s, f s ω ∂P) = ∫ ω, A.indicator (Function.uncurry f) (s,ω) ∂P := by
      rw [← integral_indicator (hSm s)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      change (S s).indicator (f s) ω = A.indicator (Function.uncurry f) (s,ω)
      by_cases hw : ω ∈ S s
      · rw [indicator_of_mem hw,indicator_of_mem (show (s,ω) ∈ A from hw)]; rfl
      · rw [indicator_of_notMem hw,indicator_of_notMem (show (s,ω) ∉ A from hw)]
    simp_rw [hE]
    exact H'.integral_prod_right.measurable
  have hmQ : Measurable Q := hmInt _ (hmB.mul hmG)
  have hQ (s : ℝ) : 0 ≤ Q s ∧ Q s ≤ 1 := by
    refine ⟨setIntegral_nonneg (hSm s) (fun ω _ => mul_nonneg (hB s ω).1 (hG s ω).1),?_⟩
    have H : ∀ ω, B s ω*G s ω ∈ Icc (0:ℝ) 1 := fun ω =>
      ⟨mul_nonneg (hB s ω).1 (hG s ω).1,mul_le_one₀ (hB s ω).2 (hG s ω).1 (hG s ω).2⟩
    have HB : IntegrableOn (fun ω => B s ω*G s ω) (S s) P :=
      Integrable.of_mem_Icc (μ := P.restrict (S s)) 0 1 ((hmB.mul hmG).comp
        (measurable_const.prodMk measurable_id)).aemeasurable (Eventually.of_forall H)
    have hμ : (P (S s)).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one,ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.one_ne_top]
      exact prob_le_one
    exact (integral_mono HB (integrable_const (1:ℝ)) (fun ω => (H ω).2)).trans (by simpa [Measure.real_def] using hμ)
  have H := Renaud2019.Parisian.Bridges.slidingInitialTerminalBound Q hmQ 1 Q₀ T hT hQ hQlim h hh hlim
  refine ⟨H.2,?_⟩
  intro n
  let d := h n
  have hPos : 0 < d := hh n
  have hmshift : Measurable (fun z : ℝ × Ω => (z.1+d,z.2)) :=
    (measurable_fst.add_const _).prodMk measurable_snd
  have hmGs := hmG.comp hmshift
  have hmBs := hmB.comp hmshift
  have hmC : Measurable (Function.uncurry (fun s ω => B s ω*(F n s ω-G (s+d) ω))) :=
    hmB.mul ((hmF n).sub hmGs)
  have hmZ : Measurable (Function.uncurry (fun s ω => B s ω*(F n s ω-G s ω))) :=
    hmB.mul ((hmF n).sub hmG)
  have hmJ : Measurable (Function.uncurry (fun s ω => (B (s+d) ω-B s ω)*G (s+d) ω)) :=
    (hmBs.sub hmB).mul hmGs
  have hsmall (a b : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : |a-b| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have hb₁ (s : ℝ) (ω : Ω) : |B s ω*(F n s ω-G (s+d) ω)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (hB s ω).1]
    exact mul_le_one₀ (hB s ω).2 (abs_nonneg _) (hsmall _ _ (hF n s ω) (hG (s+d) ω))
  have hb₂ (s : ℝ) (ω : Ω) : |B s ω*(F n s ω-G s ω)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (hB s ω).1]
    exact mul_le_one₀ (hB s ω).2 (abs_nonneg _) (hsmall _ _ (hF n s ω) (hG s ω))
  have hb₃ (s : ℝ) (ω : Ω) : |(B (s+d) ω-B s ω)*G (s+d) ω| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (hG (s+d) ω).1,mul_comm]
    exact mul_le_one₀ (hG (s+d) ω).2 (abs_nonneg _) (hsmall _ _ (hB (s+d) ω) (hB s ω))
  have hInt (f : ℝ → Ω → ℝ) (hf : Measurable (Function.uncurry f))
      (hb : ∀ s ω, |f s ω| ≤ 1) (s : ℝ) : IntegrableOn (f s) (S s) P := by
    exact Integrable.of_mem_Icc (-1:ℝ) 1
      (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun ω => abs_le.mp (hb s ω))
  have hTfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  letI := hTfin
  have hInt' (f : ℝ → Ω → ℝ) (hf : Measurable (Function.uncurry f))
      (hb : ∀ s ω, |f s ω| ≤ 1) :
      IntegrableOn (fun s => ∫ ω in S s,f s ω ∂P) (Ioo (0:ℝ) T) := by
    apply Integrable.of_mem_Icc (-1:ℝ) 1 (hmInt f hf).aemeasurable
    apply Eventually.of_forall
    intro s
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    have H := (norm_integral_le_integral_norm (μ := P.restrict (S s)) (f s))
    refine H.trans ((integral_mono (hInt f hf hb s).norm (integrable_const (1:ℝ))
      (fun ω => by simpa [Real.norm_eq_abs] using hb s ω)).trans ?_)
    have hμ : (P (S s)).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one,ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.one_ne_top]
      exact prob_le_one
    simpa [Measure.real_def] using hμ
  have hCi := hInt' _ hmC hb₁
  have hZi := hInt' _ hmZ hb₂
  have hJi := hInt' _ hmJ hb₃
  have hQm (s : ℝ) : Measurable (fun ω => B s ω*G s ω) :=
    (hmB.mul hmG).comp (measurable_const.prodMk measurable_id)
  have hQb (s : ℝ) (ω : Ω) : 0 ≤ B s ω*G s ω ∧ B s ω*G s ω ≤ 1 :=
    ⟨mul_nonneg (hB s ω).1 (hG s ω).1,mul_le_one₀ (hB s ω).2 (hG s ω).1 (hG s ω).2⟩
  have hstep (s : ℝ) : Q (s+d)-Q s ≤ Z n s+J n s-C n s := by
    have H₀ := Renaud2019.Parisian.Bridges.lowerMaskedTerminalDifference P S hS hSm
      (fun s ω => B s ω*G s ω) hQm 1 hQb zero_le_one s (s+d) (le_add_of_nonneg_right hPos.le)
    simp_rw [integral_indicator (hSm _)] at H₀
    apply H₀.trans
    have hI₀ := hInt _ hmZ hb₂ s
    have hI₁ := hInt _ hmJ hb₃ s
    have hI₂ := hInt _ hmC hb₁ s
    have H₁ : (∫ ω in S s, B (s+d) ω*G (s+d) ω-B s ω*G s ω ∂P)
        = (∫ ω in S s, ((B s ω*(F n s ω-G s ω)) +
           ((B (s+d) ω-B s ω)*G (s+d) ω)) - B s ω*(F n s ω-G (s+d) ω) ∂P) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      change B (s+d) ω*G (s+d) ω-B s ω*G s ω = _
      ring
    have Hsub := integral_sub (μ := P.restrict (S s))
      (f := fun ω => B s ω*(F n s ω-G s ω)+(B (s+d) ω-B s ω)*G (s+d) ω)
      (g := fun ω => B s ω*(F n s ω-G (s+d) ω)) (hI₀.add hI₁) hI₂
    have Hadd := integral_add (μ := P.restrict (S s))
      (f := fun ω => B s ω*(F n s ω-G s ω))
      (g := fun ω => (B (s+d) ω-B s ω)*G (s+d) ω) hI₀ hI₁
    change (∫ ω in S s, _ + _ - _ ∂P) = _ at Hsub
    change (∫ ω in S s, _ + _ ∂P) = _ at Hadd
    rw [H₁,Hsub,Hadd] <;> exact le_rfl
  have hmQ' : Measurable fun s => Q (s+d)-Q s :=
    (hmQ.comp (measurable_id.add_const _)).sub hmQ
  have hQi : IntegrableOn (fun s => Q (s+d)-Q s) (Ioo (0:ℝ) T) := by
    exact Integrable.of_mem_Icc (-1:ℝ) 1 hmQ'.aemeasurable
      (ae_of_all _ fun s => abs_le.mp (hsmall _ _ (hQ (s+d)) (hQ s)))
  have HI := integral_mono hQi ((hZi.add hJi).sub hCi) hstep
  change (∫ s in Ioo (0:ℝ) T,Q (s+d)-Q s) ≤
    ∫ s in Ioo (0:ℝ) T, Z n s+J n s-C n s at HI
  have Hsub := integral_sub (μ := (volume : Measure ℝ).restrict (Ioo 0 T))
    (f := fun s => Z n s+J n s) (g := C n) (hZi.add hJi) hCi
  have Hadd := integral_add (μ := (volume : Measure ℝ).restrict (Ioo 0 T))
    (f := Z n) (g := J n) hZi hJi
  change (∫ s in Ioo (0:ℝ) T,Z n s+J n s-C n s) = _ at Hsub
  change (∫ s in Ioo (0:ℝ) T,Z n s+J n s) = _ at Hadd
  rw [Hsub,Hadd, ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hT] at HI
  have Hq := H.1 n
  change _ ≤ (∫ s in (0:ℝ)..T,Q (s+d)-Q s)/d at Hq
  have Hq' := (le_div_iff₀ hPos).1 Hq
  have he := ((le_div_iff₀ hPos).2 (Hq'.trans HI))
  simp only [add_div,sub_div] at he
  change _ ≤ (∫ s in Ioo (0:ℝ) T,Z n s)/d + (∫ s in Ioo (0:ℝ) T,J n s)/d
  linarith
