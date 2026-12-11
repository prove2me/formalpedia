-- Prove2me | solution 1 for Mata2024.Bridges.normalizedStoppedOccupationLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:46:40.81863+00:00
-- url     : https://prove2.me/submissions/e609a7ed-884f-493c-bcbd-3ed55b796c1f

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_8f.hex_ee.Thm_Mata2024_Bridges_meanStoppedSourceLimit
import Theorems.hex_fb.hex_e8.Thm_Mata2024_Bridges_finiteStoppedOccupationProduct
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω→WithTop ℝ≥0) (hmτ : Measurable (fun ω => (τ ω : ℝ≥0∞)))
    (hTp : ∀ᵐ ω ∂P, (0:ℝ≥0∞)<(τ ω : ℝ≥0∞))
    (α C x : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Continuous f) (hB : ∀ y, ‖f y‖≤C) :
    Tendsto (fun t : ℝ => occupation P α (fun u ω => x+M.X u ω)
      (fun ω => min (τ ω) (t.toNNReal:WithTop ℝ≥0)) f/t) (𝓝[>]0) (𝓝 (f x)) := by
  classical
  obtain ⟨V,hmV,hV⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P M.X
    (fun t => (M.adapted t).mono (F.le t) le_rfl) (M.levy.cadlag_ae.mono (fun _ h t => (h t).1))
  let K (p : Ω×ℝ) := Real.exp (-α*max 0 p.2)*f (x+V p)
  have hmK : Measurable K :=
    ((Real.continuous_exp.measurable.comp ((measurable_const.max measurable_snd).const_mul (-α))).mul
      (hf.measurable.comp (measurable_const.add hmV)))
  have hb (ω : Ω) (t : ℝ) (_ : 0≤t) : ‖K (ω,t)‖≤C := by
    change ‖Real.exp (-α*max 0 t)*f (x+V (ω,t))‖≤C
    rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_nonneg (Real.exp_nonneg _)]
    have H : Real.exp (-α*max 0 t)≤1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (le_max_left _ _))
    exact (mul_le_of_le_one_left (norm_nonneg _) H).trans (hB _)
  have hc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun t => K (ω,t)) (Ici 0) 0 ∧ K (ω,0)=f x := by
    filter_upwards [hV,M.levy.cadlag_ae] with ω ho hp
    have hZ : M.X 0 ω=0 := congrFun M.levy.start_zero ω
    have hright : ContinuousWithinAt (fun t : ℝ => M.X t.toNNReal ω) (Ici 0) 0 := by
      have J : ContinuousWithinAt (fun u => M.X u ω) (Ici 0) ((0:ℝ).toNNReal) := by
        simpa only [Real.toNNReal_zero] using (hp 0).1
      have hh := J.comp (continuous_real_toNNReal.continuousWithinAt (s:=Ici (0:ℝ)) (x:=0))
        (fun z hz => show z.toNNReal∈Ici (0:ℝ≥0) from mem_Ici.mpr zero_le)
      simpa only [Function.comp_def] using hh
    refine ⟨?_,?_⟩
    · simp only [K,ho]
      exact ((Real.continuous_exp.comp ((continuous_const.max continuous_id).const_mul (-α))).continuousWithinAt).mul
        ((hf.continuousAt).comp_continuousWithinAt (continuousWithinAt_const.add hright))
    · simp only [K,ho,max_self,mul_zero,Real.exp_zero,one_mul,Real.toNNReal_zero,hZ,add_zero]
  have H := Mata2024.Bridges.meanStoppedSourceLimit P
    (fun ω => (τ ω : ℝ≥0∞)) hmτ hTp K hmK C (f x) hC hb hc
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht
  have ht : 0<t := ht
  have J := Mata2024.Bridges.finiteStoppedOccupationProduct P τ hmτ M.X V hmV hV α C x hα hC f hf.measurable hB t.toNNReal
  congr 1
  rw [J,Real.coe_toNNReal _ ht.le]
  have hI : Integrable (fun p : Ω×ℝ =>
      if (p.2.toNNReal : ℝ≥0∞)<(τ p.1 : ℝ≥0∞) then K p else 0)
      (P.prod (volume.restrict (Ioc (0:ℝ) t))) := by
    have hm : Measurable (fun p : Ω×ℝ =>
        if (p.2.toNNReal : ℝ≥0∞)<(τ p.1 : ℝ≥0∞) then K p else 0) :=
      Measurable.ite (measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
        (hmτ.comp measurable_fst)) hmK measurable_const
    let ν : Measure ℝ := volume.restrict (Ioc (0:ℝ) t)
    letI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    refine (integrable_const C).mono' hm.aestronglyMeasurable ?_
    have ha : ∀ᵐ p ∂P.prod ν, p.2∈Ioc (0:ℝ) t :=
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := ν)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ha] with p hp
    split_ifs
    · exact hb _ _ hp.1.le
    · rwa [norm_zero]
  simp only [intervalIntegral.integral_of_le ht.le]
  have hh := integral_prod _ hI
  let U (p : Ω×ℝ) := if (p.2.toNNReal:ℝ≥0∞)<(show ℝ≥0∞ from τ p.1) then K p else 0
  have HU : Integrable U (P.prod (volume.restrict (Ioc (0:ℝ) t))) := by
    refine hI.congr ?_
    apply Eventually.of_forall
    intro p
    by_cases h : (p.2.toNNReal:ℝ≥0∞)<(show ℝ≥0∞ from τ p.1)
    · simp [U,h]
    · simp [U,h]
  refine Eq.trans ?_ ((integral_prod U HU).symm.trans ?_)
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s _
    have hq : (s.toNNReal:ℝ≥0∞) < (show ℝ≥0∞ from τ ω) ↔
        (s.toNNReal:WithTop ℝ≥0)<τ ω := Iff.rfl
    by_cases h : (s.toNNReal:ℝ≥0∞) < (show ℝ≥0∞ from τ ω)
    · simp [U,h,hq.mp h]
    · simp [U,h,hq.not.mp h]
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    dsimp only [U,K]
    by_cases hp : (p.2.toNNReal:ℝ≥0∞)<(show ℝ≥0∞ from τ p.1)
    · simp only [if_pos hp]
    · simp only [if_neg hp,zero_mul]
