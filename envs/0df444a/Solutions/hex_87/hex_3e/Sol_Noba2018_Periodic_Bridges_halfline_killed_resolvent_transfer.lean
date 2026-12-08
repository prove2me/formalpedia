-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.halfline_killed_resolvent_transfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:20:42.365646+00:00
-- url     : https://prove2.me/submissions/955e7c4a-46bf-4e23-91ee-f5a9742247d9

import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_63.hex_fe.Thm_Kyprianou_Ch08_StageB_source_result8_8_v2
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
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
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (x : ℝ) (hx : 0 ≤ x) :
    ∃ U : Measure ℝ,
      IsHalflineKilledResolvent P (shifted L.X x) q U ∧
      U = (volume.restrict (Ici 0)).withDensity
        (fun y : ℝ => ENNReal.ofReal (Real.exp (-(phi L q)*y)*W x - W (x-y))) ∧
      (∀ y ≥ 0, 0 ≤ Real.exp (-(phi L q)*y)*W x - W (x-y)) := by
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
  have hΦ : Phi ψ q = phi L q := by
    unfold Phi RightRootSet phi
    congr 1
    ext z
    constructor
    · rintro ⟨hz,he⟩
      exact ⟨hz,(hIdent z hz).trans he⟩
    · rintro ⟨hz,he⟩
      exact ⟨hz,(hIdent z hz).symm.trans he⟩
  obtain ⟨M,hM,hDen⟩ := source_result8_8_v2 S Q D ψ U hLap hU q x hq.le hx
  refine ⟨M,⟨hq.le,?_⟩,?_,?_⟩
  · intro A hA
    rw [hM.2 A hA,hDY]
    have hYm' (u : ℝ≥0) : Measurable (shifted Y.X x u) := measurable_const.add (hYm u)
    have hR (w : S) (u : ℝ≥0) : ContinuousWithinAt (fun s => shifted Y.X x s w) (Ici u) u :=
      continuousWithinAt_const.add (Y.rightCont w u)
    have hτ : Measurable (fun w => (tauMinus (shifted Y.X x) 0 w : ℝ≥0∞)) :=
      (strict_passage_extended_clocks_measurable _ 0 hYm' hR).2
    have H (w : Ω) : tauMinus (shifted Y.X x) 0 (κ w) = tauMinus (shifted L.X x) 0 w := by
      unfold tauMinus
      congr 1
      ext z
      simp only [mem_setOf_eq,shifted,hpath]
    congr 1
    funext u
    congr 1
    let B : Set S := {w | (u : WithTop ℝ≥0) < tauMinus (shifted Y.X x) 0 w ∧
      shifted Y.X x u w ∈ A}
    have hμ : Measurable (fun _ : S => (u : ℝ≥0∞)) := measurable_const
    have hT : MeasurableSet {w : S | (u : ℝ≥0∞) < (tauMinus (shifted Y.X x) 0 w : ℝ≥0∞)} :=
      measurableSet_lt hμ hτ
    have hB : MeasurableSet B := hT.inter (hYm' u hA)
    have hMap : Q B = P (κ ⁻¹' B) := Measure.map_apply hκ hB
    change Q B = _
    rw [hMap]
    congr 1
    ext w
    simp only [B,preimage,mem_setOf_eq,H,shifted,hpath]
  · simpa only [hWE,hΦ,killedHalflineDensity] using hDen
  · intro y hy
    by_cases hxy : x < y
    · rw [hW.1 (x-y) (sub_neg.mpr hxy),sub_zero]
      exact mul_nonneg (Real.exp_nonneg _) (hW.2.1 x hx)
    · have hxy' : y ≤ x := le_of_not_gt hxy
      rcases hx.eq_or_lt with h|hx'
      · have hy' : y = 0 := le_antisymm (hxy'.trans h.symm.le) hy
        simp [hy']
      · obtain ⟨hWx,hLower,_⟩ := hEx q (x-y) x hq.le hx' (by linarith)
        rw [hWE] at hWx hLower
        have hUpper := (sourceUpperPassageTransformV1 S Q D ψ hLap).2 q hq.le y hy
        rw [hDY,hΦ] at hUpper
        let u (w : S) : ℝ≥0∞ := tauPlus Y.X y w
        let v (w : S) : ℝ≥0∞ := tauMinus (shifted Y.X (x-y)) 0 w
        have hu : Measurable u :=
          (strict_passage_extended_clocks_measurable Y.X y hYm (fun w z => Y.rightCont w z)).1
        have hv : Measurable v := (strict_passage_extended_clocks_measurable _ 0
          (fun z => measurable_const.add (hYm z))
          (fun w z => continuousWithinAt_const.add (Y.rightCont w z))).2
        have ht (w : S) : tauPlus (shifted Y.X (x-y)) x w = u w := by
          unfold u tauPlus
          congr 1
          ext z
          constructor <;> rintro ⟨a,ha,hez,hz⟩ <;> exact ⟨a,ha,hez,by
            dsimp [shifted] at *
            linarith⟩
        let f (z : ℝ≥0∞) := if z = ⊤ then 0 else Real.exp (-(q*z.toReal))
        have hf (z : ℝ≥0∞) : discountedAt q z = f z := by
          cases z using ENNReal.recTopCoe with
          | top => change (0:ℝ) = f ⊤; simp [f]
          | coe z => simp [f,discountedAt, neg_mul]
        have hfm : Measurable f := Measurable.ite (measurableSet_singleton ⊤)
          measurable_const ((measurable_const.mul measurable_id.ennreal_toReal).neg.exp)
        have hfn (z : ℝ≥0∞) : 0 ≤ f z := by dsimp [f]; split <;> positivity
        have hf1 (z : ℝ≥0∞) : f z ≤ 1 := by
          dsimp [f]; split
          · norm_num
          · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le ENNReal.toReal_nonneg))
        have hbnd (w : S) : ‖f (u w)‖ ≤ (1 : ℝ) := by
          rw [Real.norm_eq_abs,abs_of_nonneg (hfn _)]
          exact hf1 _
        have hJ : Integrable (fun w => f (u w)) Q :=
          (integrable_const (1:ℝ)).mono' (hfm.comp hu).aestronglyMeasurable
            (Eventually.of_forall hbnd)
        have hm : Measurable (fun w : S => if u w < v w then f (u w) else 0) :=
          Measurable.ite (measurableSet_lt hu hv) (hfm.comp hu) measurable_const
        have hI : Integrable (fun w : S => if u w < v w then f (u w) else 0) Q := by
          refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
            (Eventually.of_forall (fun w => ?_))
          split
          · exact hbnd w
          · norm_num
        have hLe : (∫ w, if u w < v w then f (u w) else 0 ∂Q) ≤ ∫ w, f (u w) ∂Q := by
          apply integral_mono hI hJ
          intro w
          change (if u w < v w then f (u w) else 0) ≤ f (u w)
          split
          · rfl
          · exact hfn _
        rw [hDY,upBeforeDownExpectation] at hLower
        simp_rw [ht, hf] at hLower
        have hUpper' : (∫ w, f (u w) ∂Q) = Real.exp (-(phi L q)*y) := by
          calc
            _ = ∫ w, discountedAt q (tauPlus Y.X y w) ∂Q := by
              apply integral_congr_ae
              exact Eventually.of_forall (fun w => (hf (u w)).symm)
            _ = _ := hUpper
        change (∫ w, if u w < v w then f (u w) else 0 ∂Q) = _ at hLower
        rw [hLower,hUpper'] at hLe
        exact sub_nonneg.mpr ((div_le_iff₀ hWx).mp hLe)
