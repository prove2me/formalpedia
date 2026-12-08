-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_barrier_esscher_transform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:18:15.126499+00:00
-- url     : https://prove2.me/submissions/7d6529a8-dbdc-4dee-938e-809628aee119

import Theorems.hex_4a.hex_ec.Thm_Kyprianou_Ch08_StageB_source_technicalFullMomentExponentExistence_v2
import Theorems.hex_44.hex_11.Thm_Kyprianou_Ch08_StageB_part_result8_10_i_v2
import Theorems.hex_e2.hex_70.Thm_LoeffenRenaud2010_Bridges_reflected_tilt_denominator
import Theorems.hex_5d.hex_a5.Thm_LoeffenRenaud2010_Bridges_reflected_tilt_transform_algebra
import Theorems.hex_92.hex_27.Thm_LoeffenRenaud2010_Bridges_actual_avram_barrier_reflected_terminal_payoff
import Theorems.hex_a7.hex_41.Thm_LoeffenRenaud2010_Bridges_actual_avram_barrier_esscher_payoff_measurable
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_3e.hex_c7.Thm_LoeffenRenaud2010_Bridges_positive_exponent_not_antitone
import Theorems.hex_da.hex_5f.Thm_LoeffenRenaud2010_Bridges_avram_scale_as_chapter_eight
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D

open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (hconv : ConvexOn ℝ (Ici 0) X.ψ) (hψ0 : X.ψ 0 = 0)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (x b θ : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b) (hb : 0 < b) (hθ : 0 ≤ θ)
    (hDeriv : HasDerivAt W (deriv W b) b) (hNe : deriv W b ≠ 0) :
    let D := barrierStrategy X x b
    let A := fun y => Real.exp (θ*y) * Kyprianou.Ch08.Zscale (q-X.ψ θ)
        (Kyprianou.Ch08.tiltedScale θ W) y
    (∫ w, if ruinTime X x D w = ⊤ then 0 else
        Real.exp (-q*(ruinTime X x D w).toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w) ∂P) =
      A x - W x * ((q-X.ψ θ)*W b + θ*A b)/(deriv W b) := by
  classical
  obtain ⟨Z,mZ,κ,hκ,G,Y,hpath,hc,hσ,hν⟩ :=
    LoeffenRenaud2010.Bridges.canonical_real_path_law X
  letI : MeasurableSpace Z := mZ
  let Q : Measure Z := P.map κ
  letI : IsProbabilityMeasure Q := Y.isProbability
  have hψ (r : ℝ) : X.ψ r = Y.ψ r := by
    unfold SpectrallyNegativeLevy.ψ
    rw [hc,hσ,hν]
  have hNA := LoeffenRenaud2010.Bridges.positive_exponent_not_antitone Y φ hφ.le
    (by rw [← hψ,hr.1.2]; exact hq)
  have hYm (t : ℝ≥0) : Measurable (Y.X t) := (Y.adapted t).mono (G.le t) le_rfl
  have hJ : Measurable (fun z : ℝ≥0 × Z => Y.X z.1 z.2) := by
    exact AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Y.X
      hYm (fun w t => Y.rightCont w t)
  have hL := Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process Q G Y
  obtain ⟨D,hDY,hD⟩ :=
    Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram
      Q G Y hL hJ hNA X.ψ (fun r _ => hψ r)
  obtain ⟨ψF,hψF⟩ := Kyprianou.Ch08.StageB.source_technicalFullMomentExponentExistence_v2 Z Q D
  have hψeq (r : ℝ) (hr : 0 ≤ r) : ψF r = X.ψ r :=
    ((hψF.1 r 1 hr zero_lt_one).2).trans (hD r 1 hr zero_lt_one).2.symm
  obtain ⟨S,hS,_⟩ := Kyprianou.Ch08.StageB.source_result81_scale_exists_positive Z Q D ψF hψF.1
  obtain ⟨hW',_⟩ := LoeffenRenaud2010.Bridges.avram_scale_as_chapter_eight X q φ hq hφ hr hconv hψ0 W hW
  have hrootEq : Kyprianou.Ch08.RightRootSet ψF q = Kyprianou.Ch08.RightRootSet X.ψ q := by
    ext r
    change (0 ≤ r ∧ ψF r = q) ↔ (0 ≤ r ∧ X.ψ r = q)
    exact ⟨fun h => ⟨h.1,(hψeq r h.1).symm.trans h.2⟩,
      fun h => ⟨h.1,(hψeq r h.1).trans h.2⟩⟩
  have hPhiEq : Kyprianou.Ch08.Phi ψF q = Kyprianou.Ch08.Phi X.ψ q := by
    unfold Kyprianou.Ch08.Phi
    rw [hrootEq]
  have hW'' : Kyprianou.Ch08.IsQScale ψF q W := by
    obtain ⟨hPhi,hz,hn,hc,hm,hLap⟩ := hW'
    refine ⟨?_,hz,hn,hc,hm,?_⟩
    · simpa only [Kyprianou.Ch08.PhiIsLargestRoot,hPhiEq,hrootEq] using hPhi
    · intro r hr0 hrPhi
      rw [hPhiEq] at hrPhi
      simpa only [hψeq r hr0] using hLap r hr0 hrPhi
  let F (d : ℝ) := if d = q then W else S d
  have hF : Kyprianou.Ch08.StageB.HasSourceScaleFamily ψF F := by
    intro d hd
    by_cases h : d = q
    · simpa [F,h] using hW''
    · simpa [F,h] using hS d hd
  let z := b-x
  have hz : 0 ≤ z := sub_nonneg.mpr hxb
  have hzb : z ≤ b := sub_le_self b hx
  have hm := (Y.laplace 1 θ hθ).1
  have hM : Integrable (fun w => Real.exp (θ * D.X 1 w)) Q := by rwa [hDY]
  obtain ⟨_,hTrans,_⟩ :=
    Kyprianou.Ch08.StageB.part_result8_10_i_v2 Z Q D ψF F hψF hF q θ z b hq.le hb hz hzb hM
  have hfq : F q = W := by simp [F]
  simp only [hfq, hDY, hψeq θ hθ, z, show b - (b-x) = x by ring] at hTrans
  have hDen := LoeffenRenaud2010.Bridges.reflected_tilt_denominator W θ b (deriv W b) hDeriv
  have hJoint := hTrans (hDen ▸ mul_ne_zero (Real.exp_pos _).ne' hNe)
  rw [hDen] at hJoint
  have hAlg := LoeffenRenaud2010.Bridges.reflected_tilt_transform_algebra W (q-X.ψ θ) θ b x (deriv W b) hNe
  let f (w : Z) := if ruinTime Y x (barrierStrategy Y x b) w = ⊤ then 0 else
    Real.exp (-q*(ruinTime Y x (barrierStrategy Y x b) w).toReal +
      θ*LoeffenRenaud2010.terminalSurplus Y x (barrierStrategy Y x b) w)
  have hfm : Measurable f :=
    LoeffenRenaud2010.Bridges.actual_avram_barrier_esscher_payoff_measurable Y q θ b x hx hxb
  have hEq : (fun w : Ω => if ruinTime X x (barrierStrategy X x b) w = ⊤ then 0 else
    Real.exp (-q*(ruinTime X x (barrierStrategy X x b) w).toReal +
      θ*LoeffenRenaud2010.terminalSurplus X x (barrierStrategy X x b) w)) = f ∘ κ := by
    funext w
    have hh (t : ℝ≥0) : barrierStrategy Y x b t (κ w) = barrierStrategy X x b t w := by
      simp only [barrierStrategy,hpath]
    have hτ : ruinTime Y x (barrierStrategy Y x b) (κ w) =
        ruinTime X x (barrierStrategy X x b) w := by
      simp only [ruinTime,riskProcess,hpath,hh]
    have hn (t : ℝ≥0) : rightLimit (barrierStrategy Y x b) t (κ w) =
        rightLimit (barrierStrategy X x b) t w := by
      simp only [rightLimit,hh]
    simp only [f,Function.comp_apply,hτ,LoeffenRenaud2010.terminalSurplus,hpath,hn]
  change (∫ w, (fun w : Ω => if ruinTime X x (barrierStrategy X x b) w = ⊤ then 0 else
    Real.exp (-q*(ruinTime X x (barrierStrategy X x b) w).toReal +
      θ*LoeffenRenaud2010.terminalSurplus X x (barrierStrategy X x b) w)) w ∂P) = _
  rw [hEq]
  change (∫ w, f (κ w) ∂P) = _
  rw [← integral_map hκ.aemeasurable hfm.aestronglyMeasurable]
  have hP : f = fun w => Real.exp (θ*b) * Kyprianou.Ch08.StageB.reflectedSupJointPayoff Y.X q θ (b-x) b w :=
    funext (LoeffenRenaud2010.Bridges.actual_avram_barrier_reflected_terminal_payoff Y q θ b x hx hxb)
  rw [hP,integral_const_mul]
  change Real.exp (θ*b) * (∫ w, Kyprianou.Ch08.StageB.reflectedSupJointPayoff Y.X q θ (b-x) b w ∂Q) = _
  rw [hJoint]
  exact hAlg
