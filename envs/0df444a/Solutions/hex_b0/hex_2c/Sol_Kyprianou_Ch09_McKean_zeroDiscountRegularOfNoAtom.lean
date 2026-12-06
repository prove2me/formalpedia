-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.zeroDiscountRegularOfNoAtom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T23:50:40.987631+00:00
-- url     : https://prove2.me/submissions/4bf6110b-409e-44cd-97bd-d508dedc2ca2

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_fd.hex_c1.Thm_Kyprianou_Ch09_McKean_strictPassageRunningInfimumGeometry
import Theorems.hex_87.hex_85.Thm_Kyprianou_Ch09_McKean_perpetualInfimumAndRegularityObservables
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

/-- If a càdlàg source Lévy path has finite global infimum and almost
surely enters the negative half-line, then entrance is immediate.
An independent stopped-state law is not needed: comparing the original
and fresh perpetual infima forces a zero position at the first passage. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (hX : SourceModel P X F)
    (hBdd : ∀ᵐ w ∂P, BddBelow (range (fun t => X t w)))
    (hFin : ∀ᵐ w ∂P, firstStrictBelow X 0 w ≠ ⊤)
    (hStop : AdmissibleStop F (firstStrictBelow X 0)) :
    RegularBelow P X := by
  let τ := firstStrictBelow X 0
  let T := fun w => (τ w).untopD (0 : ℝ≥0)
  let Y := fun w t => X t w
  let Z := fun w t => X (T w + t) w - X (T w) w
  have hτ : IsStoppingTime F τ := hStop
  have hFinite (w : Ω) (hw : τ w ≠ ⊤) : τ w = (T w : WithTop ℝ≥0) := by
    dsimp only [T]
    lift τ w to ℝ≥0 using hw with t
    rw [WithTop.untopD_coe]
  have hY : Measurable Y := by
    refine measurable_pi_lambda _ fun t => ?_
    suffices Measurable[F t] (X t) from this.mono (F.le t) le_rfl
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    apply le_sup_of_le_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
  have hX' := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge P X hX.1
  have hLaw₀ := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F X hX' hX.2.1 τ hτ T
    (fun w hw => hFinite w (by simpa using hw)) univ (fun s => by
      change MeasurableSet[F s] (univ ∩ {w | τ w ≤ (s : WithTop ℝ≥0)})
      rw [univ_inter]
      exact hτ.measurableSet_le s)
  have hRestrict : P.restrict {w | τ w ≠ ⊤} = P := Measure.restrict_eq_self_of_ae_mem hFin
  have hPair : P.map (fun w => ((1 : ℝ),Z w)) = (P.map (fun _ => (1 : ℝ))).prod (P.map Y) := by
    have hEq := hLaw₀
    simpa only [bne_iff_ne,hRestrict,Set.indicator_univ] using hEq
  haveI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  haveI : IsProbabilityMeasure (P.map (fun _ : Ω => (1 : ℝ))) :=
    Measure.isProbabilityMeasure_map measurable_const.aemeasurable
  have hPmeas : AEMeasurable (fun w => ((1 : ℝ),Z w)) P := by
    by_contra hh
    rw [Measure.map_of_not_aemeasurable hh] at hPair
    have hm := congrArg (fun (m : Measure (ℝ × (ℝ≥0 → ℝ))) => m univ) hPair
    simpa using hm
  have hZ : AEMeasurable Z P := measurable_snd.comp_aemeasurable hPmeas
  have hLaw : P.map Z = P.map Y := by
    have hh := congrArg (Measure.map Prod.snd) hPair
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hPmeas,
      Measure.map_snd_prod,measure_univ,one_smul] at hh
    exact hh
  obtain ⟨J,S,hJM,hSM,hJ,hS⟩ := Kyprianou.Ch09.McKean.perpetualInfimumAndRegularityObservables
  have hGeo : ∀ᵐ w ∂P,
      (∀ t, ContinuousWithinAt (Y w) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (Z w) (Ici t) t) ∧
      J (Y w) = sInf (range (Y w)) ∧ J (Z w) = sInf (range (Z w)) ∧
      BddBelow (range (Y w)) ∧ BddBelow (range (Z w)) ∧ X (T w) w ≤ 0 := by
    filter_upwards [hX.1.cadlag_ae,hBdd,hFin] with w hw hb hn
    have hR (t : ℝ≥0) : ContinuousWithinAt (Y w) (Ici t) t := (hw t).1
    have hZr (t : ℝ≥0) : ContinuousWithinAt (Z w) (Ici t) t := by
      exact ((hR (T w+t)).comp (continuousWithinAt_const.add continuousWithinAt_id)
        (fun u hu => mem_Ici.mpr (add_le_add_right (mem_Ici.mp hu) _))).sub continuousWithinAt_const
    have hZb : BddBelow (range (Z w)) := by
      obtain ⟨a,ha⟩ := hb
      refine ⟨a-X (T w) w,?_⟩
      rintro _ ⟨t,rfl⟩
      exact sub_le_sub_right (ha ⟨T w+t,rfl⟩) _
    have hB1 : BddBelow (Y w '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ((1:ℝ≥0) : WithTop ℝ≥0)}) :=
      hb.mono (image_subset_range _ _)
    have h1 : (0 : WithTop ℝ≥0) < ((1:ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr zero_lt_one
    have hOver := (Kyprianou.Ch09.McKean.strictPassageRunningInfimumGeometry (Y w) 0
      ((1:ℝ≥0) : WithTop ℝ≥0) h1 hR hB1).2.2.1 (T w) (hFinite w hn)
    exact ⟨hR,hZr,hJ _ hR hb,hJ _ hZr hZb,hb,hZb,hOver⟩
  have hCompare : ∀ᵐ w ∂P, J (Y w) ≤ X (T w) w + J (Z w) := by
    filter_upwards [hGeo] with w hw
    obtain ⟨_,_,hI,hI',hB,hB',_⟩ := hw
    rw [hI,hI']
    apply sub_le_iff_le_add'.mp
    apply le_csInf (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    have hle := csInf_le hB ⟨T w+t,rfl⟩
    dsimp only [Y,Z] at hle ⊢
    linarith
  let g := fun f => Real.exp (J f)
  have hg : Measurable g := Real.measurable_exp.comp hJM
  have hLe : (fun w => g (Y w)) ≤ᵐ[P] (fun w => g (Z w)) := by
    filter_upwards [hGeo,hCompare] with w hw h
    exact Real.exp_le_exp.mpr (h.trans (add_le_of_nonpos_left hw.2.2.2.2.2.2))
  have hIntY : Integrable (fun w => g (Y w)) P := by
    apply (integrable_const (1:ℝ)).mono' (hg.comp hY).aestronglyMeasurable
    filter_upwards [hGeo] with w hw
    obtain ⟨_,_,hI,_,hB,_,_⟩ := hw
    change ‖Real.exp (J (Y w))‖ ≤ (1:ℝ)
    rw [hI,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact csInf_le hB ⟨0,congrFun hX.1.start_zero w⟩
  have hIntZ : Integrable (fun w => g (Z w)) P := by
    have hI := (integrable_map_measure hg.aestronglyMeasurable hY.aemeasurable).mpr hIntY
    rw [← hLaw] at hI
    exact (integrable_map_measure hg.aestronglyMeasurable hZ).mp hI
  have hEI : (∫ w, g (Y w) ∂P) = ∫ w, g (Z w) ∂P := by
    rw [← integral_map hY.aemeasurable hg.aestronglyMeasurable,
      ← integral_map hZ hg.aestronglyMeasurable, hLaw]
  have hEqual := (integral_eq_iff_of_ae_le hIntY hIntZ hLe).mp hEI
  have hRegFresh : ∀ᵐ w ∂P, Z w ∈ S := by
    filter_upwards [hGeo,hCompare,hEqual,hFin] with w hw hp he hn
    have hJZ : J (Y w) = J (Z w) := Real.exp_injective he
    have h0 : X (T w) w = 0 := by
      rw [hJZ] at hp
      exact le_antisymm hw.2.2.2.2.2.2 (by linarith)
    apply (hS _ hw.2.1).mpr
    intro ε hε
    have hTε : τ w < ((T w+ε : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hFinite w hn,WithTop.coe_lt_coe]
      exact lt_add_of_pos_right _ hε
    have hRaw := sInf_lt_iff.mp hTε
    obtain ⟨_,⟨t,ht,hNeg,rfl⟩,hLt⟩ := hRaw
    have htT : T w ≤ t := by
      have hle : τ w ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t,ht,hNeg,rfl⟩
      rw [hFinite w hn] at hle
      exact WithTop.coe_le_coe.mp hle
    have hLt' := WithTop.coe_lt_coe.mp hLt
    have hTt : T w < t := lt_of_le_of_ne htT (fun h => by rw [← h,h0] at hNeg; exact (lt_irrefl _ hNeg))
    refine ⟨t-T w,tsub_pos_of_lt hTt,?_,?_⟩
    · exact (tsub_lt_iff_left htT).mpr (by simpa only [add_comm] using hLt')
    · change X (T w+(t-T w)) w-X (T w) w < 0
      rwa [add_comm (T w),tsub_add_cancel_of_le htT,h0,sub_zero]
  have hRegLaw := (ae_map_iff hZ hSM).mpr hRegFresh
  rw [hLaw] at hRegLaw
  filter_upwards [ae_of_ae_map hY.aemeasurable hRegLaw,hGeo] with w hw hh
  exact (hS _ hh.1).mp hw
