-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.actualTiltedScaleLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:59:40.876536+00:00
-- url     : https://prove2.me/submissions/975a525e-f82f-4b09-bf6c-f5dbfd3e5af0

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_b3.hex_07.Thm_Kyprianou_Ch08_StageB_p2m89_tilted_scale_limit
import Theorems.hex_77.hex_17.Thm_Noba2018_Periodic_Bridges_actualPhiInverseDerivative
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_3e.hex_c7.Thm_LoeffenRenaud2010_Bridges_positive_exponent_not_antitone
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    MonotoneOn (fun x => Real.exp (-phi L q*x)*W x) (Ici 0) ∧
    Tendsto (fun x => Real.exp (-phi L q*x)*W x) atTop
      (𝓝 (1/deriv L.ψ (phi L q))) := by
  classical
  have H : ∃ t : ℝ, 0 ≤ t ∧ ∀ θ : ℝ, t ≤ θ → q < L.ψ θ := by
    by_cases h : L.BoundedVariation
    · have hd : 0 < L.drift := lt_of_not_ge (fun hl => hL.1 ⟨h,Or.inl hl⟩)
      exact p2m81_bv_driftpos_eventual_psi_above_no_standing_public L q hq hd h
    · exact chat04_psi_eventually_gt_of_unbounded_variation L q hq h
  obtain ⟨t,ht,hT⟩ := H
  obtain ⟨S,mS,κ,hκ,F,Y,hpath,hc,hσ,hν⟩ := LoeffenRenaud2010.Bridges.canonical_real_path_law L
  letI : MeasurableSpace S := mS
  let Q : Measure S := P.map κ
  letI : IsProbabilityMeasure Q := Y.isProbability
  have hψ (r : ℝ) : L.ψ r = Y.ψ r := by
    unfold SpectrallyNegativeLevy.ψ
    rw [hc,hσ,hν]
  have hNA := LoeffenRenaud2010.Bridges.positive_exponent_not_antitone Y t ht
    (by rw [← hψ]; exact hq.trans (hT t le_rfl))
  have hYm (u : ℝ≥0) : Measurable (Y.X u) := (Y.adapted u).mono (F.le u) le_rfl
  have hJ : Measurable (fun z : ℝ≥0 × S => Y.X z.1 z.2) :=
    rightContinuous_measurable_sections_joint_evaluation Y.X hYm (fun w u => Y.rightCont w u)
  have hLev := Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process Q F Y
  obtain ⟨D,hDY,hD⟩ :=
    Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram
      Q F Y hLev hJ hNA L.ψ (fun r _ => hψ r)
  obtain ⟨ψ,U,hLap,hU,_,_,_,hEx⟩ := source_result8_1_v2 S Q D
  have hIdent (s : ℝ) (hs : 0 ≤ s) : L.ψ s = ψ s :=
    ((hD s 1 hs (by norm_num)).2).trans ((hLap s 1 hs (by norm_num)).2).symm
  have hUq := hU q hq.le
  let b := max t (Phi ψ q)
  have hn : ∀ s > b, 0 ≤ s := fun s hs => ht.trans ((le_max_left t _).trans hs.le)
  have hP : ∀ s > b, q < L.ψ s := fun s hs => hT s ((le_max_left t _).trans hs.le)
  have hWp : ∀ y > 0, U q y = W y := by
    apply continuousOn_Ioi_eq_of_laplace_eq (U q) W b
      (hUq.2.2.2.1.mono Ioi_subset_Ici_self) (hW.2.2.1.mono Ioi_subset_Ici_self)
      (fun y _ => hUq.2.2.1 y) (fun y hy => hW.2.1 y hy.le)
    intro s hs
    have H₁ := hUq.2.2.2.2.2 s (hn s hs) (lt_of_le_of_lt (le_max_right t _) hs)
    have H₂ := hW.2.2.2.2 s (hn s hs) (hP s hs)
    change IntegrableOn (fun y : ℝ => Real.exp (-(s*y))*W y) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), Real.exp (-(s*y))*W y) = (L.ψ s-q)⁻¹ at H₂
    have H₂' : IntegrableOn (fun y : ℝ => Real.exp (-s*y)*W y) (Ioi 0) ∧
        (∫ y in Ioi (0:ℝ), Real.exp (-s*y)*W y) = (L.ψ s-q)⁻¹ := by
      simpa only [neg_mul] using H₂
    exact ⟨H₁.1,H₂'.1,H₁.2.trans ((congrArg (fun z => (z-q)⁻¹)
      (hIdent s (hn s hs)).symm).trans H₂'.2.symm)⟩
  have hWE : U q = W := by
    funext y
    rcases lt_trichotomy y 0 with hy|rfl|hy
    · rw [hUq.2.1 y hy,hW.1 y hy]
    · have h₁ := (hUq.2.2.2.1 0 (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl 0))).mono Ioi_subset_Ici_self
      have h₂ := (hW.2.2.1 0 (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl 0))).mono Ioi_subset_Ici_self
      have hi : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), y ∈ Ioi 0 := self_mem_nhdsWithin
      have hEq : U q =ᶠ[𝓝[>] (0:ℝ)] W := hi.mono (fun y hy => hWp y hy)
      exact tendsto_nhds_unique h₁ (h₂.congr' hEq.symm)
    · exact hWp y hy
  have hΦ : Phi ψ = phi L := by
    funext p
    unfold Phi RightRootSet phi
    congr 1
    ext z
    constructor
    · rintro ⟨hz,he⟩
      exact ⟨hz,(hIdent z hz).trans he⟩
    · rintro ⟨hz,he⟩
      exact ⟨hz,(hIdent z hz).symm.trans he⟩
  have hInverse := Noba2018.Periodic.Bridges.actualPhiInverseDerivative L hL q hq
  have HL := p2m89_tilted_scale_limit D ψ U hLap hU q hq
  rw [hΦ,hWE,hInverse.2.deriv] at HL
  exact ⟨HL.1.monotoneOn (Ici 0),HL.2⟩
