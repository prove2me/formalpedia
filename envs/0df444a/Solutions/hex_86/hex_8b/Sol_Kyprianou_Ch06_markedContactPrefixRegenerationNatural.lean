-- Prove2me | solution 1 for Kyprianou.Ch06.markedContactPrefixRegenerationNatural
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:02:10.634325+00:00
-- url     : https://prove2.me/submissions/9b5431b6-9f53-447d-b008-7d46ab6effca

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_88.hex_ae.Thm_Kyprianou_Ch06_WorkerC_indexedContactHeightRawPathFunctional
import Theorems.hex_20.hex_c5.Thm_Kyprianou_Ch06_WorkerC_indexedContactRawPathFunctional
import Theorems.hex_89.hex_cb.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactIndexStop
import Theorems.hex_35.hex_76.Thm_Kyprianou_Ch06_WorkerC_markedContactCountAdapted
import Theorems.hex_03.hex_50.Thm_Kyprianou_Ch06_WorkerC_markedContactRestartEvaluation
import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Theorems.hex_d5.hex_67.Thm_Kyprianou_Ch06_WorkerC_stoppedRealEvaluationComplete
import Theorems.hex_06.hex_f5.Thm_Kyprianou_Ch06_locallyFiniteContactIndexNaturalStop
import Theorems.hex_a2.hex_25.Thm_Kyprianou_Ch06_markedCountCutVersion
import Theorems.hex_2e.hex_7f.Thm_Kyprianou_Ch06_stoppingVersionFromRationalCuts
open MeasureTheory ProbabilityTheory Filter Set Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Killed contact-prefix regeneration via the completed natural filtration. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y : Nat → Omega → NNReal × NNReal := fun n w =>
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    ∀ (n k : Nat) (D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))),
      MeasurableSet D → ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D ∧
        Y (n+k) w - Y n w ∈ B} =
      P {w | T n w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D} *
        P {w | T k w ≠ ⊤ ∧ Y k w ∈ B} := by
  classical
  dsimp only
  let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
  let T : Nat → Omega → WithTop NNReal := fun n w =>
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
  let R (n : Nat) (w : Omega) := (T n w).untopD 0
  let Y (n : Nat) (w : Omega) : NNReal × NNReal := (R n w,(X (R n w) w).toNNReal)
  obtain ⟨rate,hrate,M,hM,hTail,hPrefix,hRect,hCount⟩ := hMarked
  have hpos : ∀ᵐ w ∂P, ∀ i, 0 < M i w := by
    apply ae_all_iff.mpr
    intro i
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (hM i))).2
    simpa using hTail i 0
  have hclock : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite ∧
      L t w = ∑ i ∈ Finset.range ((C w ∩ Ioc 0 t).ncard+1), M i w := by
    filter_upwards [hCount] with w hw
    intro t
    obtain ⟨hf,he⟩ := hw t
    have hs : {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} =
        C w ∩ Ioc 0 t := by ext u; simp [C,and_assoc,and_left_comm,and_comm]
    refine ⟨hs ▸ hf,?_⟩
    rw [he,← hs,Set.ncard_eq_toFinset_card _ hf]
  have hT0 (w : Omega) : T 0 w = 0 := by
    apply le_antisymm _ bot_le
    exact sInf_le ⟨0,Nat.zero_le _,rfl⟩
  have hMono (w : Omega) : Monotone (fun n => T n w) := by
    intro a b hab
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact sInf_le ⟨t,hab.trans ht,rfl⟩
  have hcoe (n : Nat) (w : Omega) (hn : T n w ≠ ⊤) :
      T n w = (R n w : WithTop NNReal) := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hn
    change T n w = (↑((T n w).untopD 0) : WithTop NNReal)
    rw [← hu,WithTop.untopD_coe]
  have hContact : ∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ →
      X (R n w) w = runningMaximum X (R n w) w ∧ (C w ∩ Ioc 0 (R n w)).ncard = n := by
    filter_upwards [hclock] with w hw
    intro n hn
    by_cases hz : n = 0
    · subst n
      have he : R 0 w = 0 := by simp [R,hT0]
      rw [he]
      simp [runningMaximum]
    · obtain ⟨_,hmem,hcard,_⟩ := Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained
        (C w) (fun t => (hw t).1) n (Nat.pos_of_ne_zero hz) (R n w) (hcoe n w hn)
      exact ⟨hmem,hcard⟩
  let X0 : NNReal → Omega → ℝ := fun t w => if t = 0 then 0 else X t w
  have hY : IsLevyProcess X0 P := Bridges.realLevySourceToPublished P X hX
  obtain ⟨J,hJ,hJR,hJF⟩ := Bridges.completedNaturalFiltrationForNormalisation P X hX
  have hRC : IsRightContinuousFiltration (fun t => J t) := by
    intro t
    apply le_antisymm
    · exact le_iInf fun u => J.mono u.2.le
    · have h := hJR.RC t
      rw [Filtration.rightCont_eq] at h
      apply le_trans _ h
      apply le_iInf
      intro j
      apply le_iInf
      intro hj
      exact iInf_le (fun u : {u : NNReal // t < u} => J u.1) ⟨j,hj⟩
  have hComplete (t : NNReal) (A : Set Omega) (hA : P A = 0) :
      @MeasurableSet Omega (J t) A := by
    obtain ⟨N,hAN,hN,hNP⟩ := exists_measurable_superset_of_null hA
    rw [hJ t]
    apply (show MeasurableSpace.generateFrom {S : Set Omega | ∃ N : Set Omega, @MeasurableSet Omega m N ∧ P N = 0 ∧ S ⊆ N} ≤ _ from le_sup_right)
    exact MeasurableSpace.measurableSet_generateFrom ⟨N,hN,hNP,hAN⟩
  have hEq : ∀ᵐ w ∂P, ∀ t, X t w = X0 t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    by_cases ht : t = 0
    · simp [X0,ht,hw]
    · simp [X0,ht]
  have hAdapt : ∀ t, @Measurable Omega ℝ (J t) inferInstance (X t) := by
    intro t
    exact (Kyprianou.Ch03.snlCommonVersionFiltrationFieldsV1 P J X0 hY hJ X hEq hX.1).1 t
  let d0 := TopologicalSpace.denseSeq NNReal
  let d (n : Nat) : NNReal := if d0 n = 0 then 1 else d0 n
  have hd0 : Dense (range d0) := TopologicalSpace.denseRange_denseSeq NNReal
  have hp : Dense (Ioi (0 : NNReal)) := by
    intro x
    rw [closure_Ioi]
    exact mem_Ici.mpr (show (0 : NNReal) ≤ x from zero_le)
  have hd : Dense (range d) := by
    apply dense_iff_inter_open.mpr
    intro U hU hne
    obtain ⟨x,⟨n,hn⟩,hx⟩ := hd0.exists_mem_open (hU.inter isOpen_Ioi)
      (hp.inter_open_nonempty U hU hne)
    refine ⟨x,hx.1,⟨n,?_⟩⟩
    simp [d,hn,ne_of_gt (show 0 < x from hx.2)]
  have hpos' (n : Nat) : 0 < d n := by
    by_cases h : d0 n = 0
    · simp [d,h]
    · simp [d,h,pos_iff_ne_zero]
  have hFin : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite :=
    hclock.mono fun _ hw t => (hw t).1
  have hStop : ∀ n, IsStopTime (fun t => J t) (T n) :=
    locallyFiniteContactIndexNaturalStop P J X hX hJ ⟨hJF,hRC⟩ hComplete hAdapt d hd hpos' hFin
  obtain ⟨Hraw,hHraw,hHrawEq⟩ := WorkerC.indexedContactRawPathFunctional P J X hX hJ
    ⟨hJF,hRC⟩ hComplete hAdapt d hd hpos' hFin
  obtain ⟨Yraw,hYraw,hYrawEq⟩ := WorkerC.indexedContactHeightRawPathFunctional Hraw hHraw
  have hcut := markedCountCutVersion P F hL.1 C M L hL.2.2.1
    (by filter_upwards [hpos,hclock] with w hp hc; exact ⟨hp,hc⟩)
  have hStopOrig (n : ℕ) : ∃ U : Omega → WithTop NNReal, IsStopTime F U ∧ U =ᵐ[P] T n := by
    choose E hE hEqE using fun q : ℚ≥0 => hcut (q:NNReal) n
    apply stoppingVersionFromRationalCuts P F (T n) hL.1 hL.2.1 E hE
    intro q
    apply EventuallyEq.trans _ (hEqE q)
    filter_upwards [hclock,hContact] with w hw hc
    apply propext
    change T n w ≤ ((q:NNReal):WithTop NNReal) ↔ n ≤ (C w ∩ Ioc 0 (q:NNReal)).ncard
    constructor
    · intro h
      have hn : T n w ≠ ⊤ := ne_of_lt (h.trans_lt (WithTop.coe_lt_top _))
      have hu : R n w ≤ (q:NNReal) := WithTop.coe_le_coe.mp ((hcoe n w hn) ▸ h)
      rw [← (hc n hn).2]
      exact Set.ncard_le_ncard (fun x hx => ⟨hx.1,hx.2.1,hx.2.2.trans hu⟩) (hw _).1
    · intro h
      exact sInf_le ⟨(q:NNReal),h,rfl⟩
  intro n k D hD B hB
  have hY0 : ∀ᵐ w ∂P, Y 0 w = 0 := by
    filter_upwards [hX.2.1] with w hw
    simp [Y,R,hT0,hw]
  by_cases hk0 : k = 0
  · subst k
    have hmass : P {w | T 0 w ≠ ⊤ ∧ Y 0 w ∈ B} =
        if (0 : NNReal × NNReal) ∈ B then 1 else 0 := by
      rw [show P {w | T 0 w ≠ ⊤ ∧ Y 0 w ∈ B} =
          P {w : Omega | (0 : NNReal × NNReal) ∈ B} from by
            apply measure_congr
            filter_upwards [hY0] with w hw
            apply propext
            change (T 0 w ≠ ⊤ ∧ Y 0 w ∈ B) ↔ (0 : NNReal × NNReal) ∈ B
            simp [hT0,hw]]
      split_ifs with hb <;> simp [hb]
    rw [hmass]
    by_cases hb : (0 : NNReal × NNReal) ∈ B <;> simp [hb]
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  let D0 : Set Omega := {w | (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D}
  change P {w | T (n+k) w ≠ ⊤ ∧ w ∈ D0 ∧ Y (n+k) w-Y n w ∈ B} =
    P {w | T n w ≠ ⊤ ∧ w ∈ D0} * P {w | T k w ≠ ⊤ ∧ Y k w ∈ B}
  have hMeas (i : ℕ) (hi : i ≤ n) :
      @Measurable Omega (WithTop NNReal × (NNReal × NNReal))
        (InformationAtStop (fun t => J t) (T n)) inferInstance (fun w => (T i w,Y i w)) := by
    have hNest := WorkerC.stoppedInformationNestedTimes (fun t => J t) (T i) (T n)
      hJF.1 (hStop i) (hStop n) (fun w => hMono w hi)
    have hx := WorkerC.stoppedRealEvaluationComplete P (fun t => J t) hJF hComplete
      X hAdapt (by filter_upwards [hX.2.2.2.2] with w hw; exact fun t => (hw t).1)
      (T i) (hStop i)
    have hZ : @Measurable Omega (NNReal × NNReal)
        (InformationAtStop (fun t => J t) (T n)) inferInstance (Y i) :=
      ((WithTop.measurable_untopD 0).comp hNest.2).prodMk
        (measurable_real_toNNReal.comp (hx.mono hNest.1 le_rfl))
    exact hNest.2.prodMk hZ
  have hDm : @MeasurableSet Omega (InformationAtStop (fun t => J t) (T n)) D0 := by
    let _ : MeasurableSpace Omega := InformationAtStop (fun t => J t) (T n)
    exact (measurable_pi_lambda _ (fun i : Fin (n+1) => hMeas i.val (Nat.le_of_lt_succ i.isLt))) hD
  have hDcut (r : NNReal) : @MeasurableSet Omega (J r) (D0 ∩ {w | T n w ≤ (r:WithTop NNReal)}) := by
    let S : Set Omega := {w | T n w ≤ (r:WithTop NNReal)}
    have hS : @MeasurableSet Omega (J r) S := hStop n r
    let K : MeasurableSpace Omega := {
      MeasurableSet' := fun A => @MeasurableSet Omega (J r) (A ∩ S)
      measurableSet_empty := by simp
      measurableSet_compl := by
        intro A hA
        rw [show Aᶜ ∩ S = S \ (A ∩ S) by ext w; simp; tauto]
        exact hS.diff hA
      measurableSet_iUnion := by
        intro A hA
        rw [iUnion_inter]
        exact MeasurableSet.iUnion hA }
    have hh : InformationAtStop (fun t => J t) (T n) ≤ K := by
      apply MeasurableSpace.generateFrom_le
      intro A hA
      exact hA r
    exact hh _ hDm
  obtain ⟨G,hG,hEval⟩ := Kyprianou.Ch06.WorkerC.markedContactRestartEvaluation k hk
  let H (z : NNReal → Real × Real × NNReal) : NNReal × NNReal :=
    ((G z).1.untopD 0,(G z).2.toNNReal)
  have hH : Measurable H := ((WithTop.measurable_untopD 0).comp hG.fst).prodMk
    (measurable_real_toNNReal.comp hG.snd)
  let E : Set (NNReal → Real × Real × NNReal) :=
    ((fun z => (G z).1) ⁻¹' ({⊤} : Set (WithTop NNReal)))ᶜ ∩ H ⁻¹' B
  have hE : MeasurableSet E := (hG.fst (measurableSet_singleton ⊤)).compl.inter (hH hB)
  have hBad : P {w | T n w ≠ ⊤ ∧ X (R n w) w ≠ runningMaximum X (R n w) w} = 0 := by
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hContact] with w hw
    exact propext (iff_false_intro (fun h => h.2 (hw n h.1).1))
  have hOrig : {w | OriginalLocalTimeTriple X L w ∈ E} =ᵐ[P]
      {w | T k w ≠ ⊤ ∧ Y k w ∈ B} := by
    filter_upwards [hclock,hpos,hX.2.2.2.2,hX.2.1] with w hc hp hx hz
    let z := OriginalLocalTimeTriple X L w
    have he := hEval (fun t => X t w) (fun t => L t w) (C w) (fun i => M i w)
      (fun t => (hc t).1) hp (fun t => (hc t).2) (fun t => (hx t).1)
      0 0 (hT0 w) (by simp) z
      (by intro r; simp [z,OriginalLocalTimeTriple,hz])
      (by intro r; simp [z,OriginalLocalTimeTriple])
    have h1 : T k w = (G z).1 := by simpa [T] using he.1
    have h2 (hf : T k w ≠ ⊤) : H z = Y k w := by
      have he2 := he.2 (R k w) (by simpa [T] using hcoe k w hf)
      change ((G z).1.untopD 0,(G z).2.toNNReal) = _
      rw [← h1,he2,hz,sub_zero]
    apply propext
    change ((G z).1 ≠ ⊤ ∧ H z ∈ B) ↔ _
    rw [← h1]
    exact and_congr_right (fun hf => by rw [h2 hf])
  have hShift : {w | T n w ≠ ⊤ ∧ w ∈ D0 ∧ ShiftedLocalTimeTriple X L (T n) w ∈ E} =ᵐ[P]
      {w | T (n+k) w ≠ ⊤ ∧ w ∈ D0 ∧ Y (n+k) w - Y n w ∈ B} := by
    filter_upwards [hclock,hpos,hContact,hX.2.2.2.2,hX.2.1] with w hc hp hct hx hz
    apply propext
    by_cases hn : T n w = ⊤
    · have ht : T (n+k) w = ⊤ := top_unique (hn ▸ hMono w (Nat.le_add_right n k))
      change (T n w ≠ ⊤ ∧ w ∈ D0 ∧ ShiftedLocalTimeTriple X L (T n) w ∈ E) ↔
        (T (n+k) w ≠ ⊤ ∧ w ∈ D0 ∧ Y (n+k) w - Y n w ∈ B)
      simp [hn,ht]
    · let u := R n w
      let z := ShiftedLocalTimeTriple X L (T n) w
      have he := hEval (fun t => X t w) (fun t => L t w) (C w) (fun i => M i w)
        (fun t => (hc t).1) hp (fun t => (hc t).2) (fun t => (hx t).1)
        n u (hcoe n w hn) (hct n hn).2 z
        (by intro r; simp [z,ShiftedLocalTimeTriple,hn,u,R])
        (by intro r; simp [z,ShiftedLocalTimeTriple,hn,u,R])
      have h1 : T (n+k) w = (u : WithTop NNReal) + (G z).1 := he.1
      have hsurv : (G z).1 ≠ ⊤ ↔ T (n+k) w ≠ ⊤ := by
        rw [h1]
        by_cases htop : (G z).1 = ⊤
        · rw [htop,WithTop.add_top]
        · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp htop
          rw [← ha]
          exact iff_of_true WithTop.coe_ne_top (by
            rw [← WithTop.coe_add]
            exact WithTop.coe_ne_top)
      have h2 (hf : T (n+k) w ≠ ⊤) : H z = Y (n+k) w - Y n w := by
        let v := R (n+k) w
        have huv : u ≤ v := WithTop.coe_le_coe.mp (by rw [← hcoe n w hn,← hcoe (n+k) w hf]; exact hMono w (Nat.le_add_right n k))
        have hg : (G z).1 = ((v-u : NNReal) : WithTop NNReal) := by
          obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (hsurv.mpr hf)
          have h := (hcoe (n+k) w hf).symm.trans h1
          rw [← hr,← WithTop.coe_add] at h
          have heq := WithTop.coe_injective h
          change v = u+r at heq
          rw [heq,add_tsub_cancel_left]
          exact hr.symm
        have hv := he.2 v (hcoe (n+k) w hf)
        have hb (r : NNReal) : BddAbove ((fun t => X t w) '' Icc 0 r) := by
          have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
            (fun t => X t w) (fun t => (hx t).1) (fun t => by
              rcases (hx t).2 with h | h
              · subst t; exact ⟨X 0 w,by simp⟩
              · exact h) r
          obtain ⟨b,hb⟩ := h
          exact ⟨b,fun y ⟨t,ht,hy⟩ => hy ▸ hb ⟨⟨t,ht⟩,rfl⟩⟩
        have hu0 : 0 ≤ X u w := by
          rw [(hct n hn).1,← hz]
          exact le_csSup (hb u) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
        have hheight : X u w ≤ X v w := by
          rw [(hct (n+k) hf).1]
          exact le_csSup (hb v) ⟨u,⟨zero_le,huv⟩,rfl⟩
        change ((G z).1.untopD 0,(G z).2.toNNReal) =
          (v-u,(X v w).toNNReal-(X u w).toNNReal)
        rw [hg,WithTop.untopD_coe,hv]
        congr 1
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr hheight),
          NNReal.coe_sub (Real.toNNReal_mono hheight),
          Real.coe_toNNReal _ (hu0.trans hheight),Real.coe_toNNReal _ hu0]
      change (T n w ≠ ⊤ ∧ w ∈ D0 ∧ (G z).1 ≠ ⊤ ∧ H z ∈ B) ↔ _
      rw [hsurv]
      constructor
      · rintro ⟨_,hd,hf,hb⟩
        exact ⟨hf,hd,by simpa [h2 hf] using hb⟩
      · rintro ⟨hf,hd,hb⟩
        exact ⟨hn,hd,hf,by simpa [h2 hf] using hb⟩
  obtain ⟨U,hU,hUT⟩ := hStopOrig n
  have hBadU : P {w | U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠
      runningMaximum X ((U w).untopD 0) w} = 0 := by
    rw [← hBad]
    apply measure_congr
    filter_upwards [hUT] with w hw
    apply propext
    change U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠ runningMaximum X ((U w).untopD 0) w ↔
      T n w ≠ ⊤ ∧ X (R n w) w ≠ runningMaximum X (R n w) w
    rw [hw]
  let Eraw : Set (NNReal → ℝ) := {z | Hraw z k ≠ ⊤ ∧ Yraw z k ∈ B}
  have hEraw : MeasurableSet Eraw :=
    (((measurable_pi_apply k).comp hHraw) (measurableSet_singleton ⊤)).compl.inter
      (((measurable_pi_apply k).comp hYraw) hB)
  let fstPath (z : NNReal → ℝ × ℝ × NNReal) := fun r => (z r).1
  have hfst : Measurable fstPath := measurable_pi_lambda _ fun r => (measurable_pi_apply r).fst
  let Ebad := (E \ fstPath ⁻¹' Eraw) ∪ (fstPath ⁻¹' Eraw \ E)
  have hEbad : MeasurableSet Ebad := (hE.diff (hfst hEraw)).union ((hfst hEraw).diff hE)
  have hRawOrig : ∀ᵐ w ∂P, (fun t => X t w) ∈ Eraw ↔ T k w ≠ ⊤ ∧ Y k w ∈ B := by
    filter_upwards [hHrawEq,hX.2.2.2.2] with w he hx
    change Hraw (fun t => X t w) k ≠ ⊤ ∧ Yraw (fun t => X t w) k ∈ B ↔ _
    rw [hYrawEq _ (fun t => (hx t).1) k,he k]
  have hbadOrig : P {w | OriginalLocalTimeTriple X L w ∈ Ebad} = 0 := by
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hRawOrig,hOrig] with w hr ho
    apply propext
    change (OriginalLocalTimeTriple X L w ∈ E ∧ (fun t => X t w) ∉ Eraw ∨
      (fun t => X t w) ∈ Eraw ∧ OriginalLocalTimeTriple X L w ∉ E) ↔ False
    have he : OriginalLocalTimeTriple X L w ∈ E ↔ T k w ≠ ⊤ ∧ Y k w ∈ B := Iff.of_eq ho
    rw [he,hr]
    tauto
  have hUniv : @MeasurableSet Omega (InformationAtStop F U) univ := MeasurableSet.univ
  have hbadShift := hL.2.2.2.2.2.1 U hU hBadU univ hUniv Ebad hEbad
  rw [hbadOrig,mul_zero] at hbadShift
  have hAgree : ∀ᵐ w ∂P, T n w ≠ ⊤ →
      (ShiftedLocalTimeTriple X L (T n) w ∈ E ↔
        fstPath (ShiftedLocalTimeTriple X L (T n) w) ∈ Eraw) := by
    have hNull : ∀ᵐ w ∂P, ¬ (U w ≠ ⊤ ∧ w ∈ (univ : Set Omega) ∧
        ShiftedLocalTimeTriple X L U w ∈ Ebad) := ae_iff.mpr (by simpa using hbadShift)
    filter_upwards [hNull,hUT] with w hn hu
    rw [hu] at hn
    intro ht
    have hne : ShiftedLocalTimeTriple X L (T n) w ∉ Ebad := by
      intro he
      apply hn
      refine ⟨ht,mem_univ _,?_⟩
      have heq : ShiftedLocalTimeTriple X L U w = ShiftedLocalTimeTriple X L (T n) w := by
        unfold ShiftedLocalTimeTriple
        rw [hu]
      rw [heq]
      exact he
    change ¬ ((ShiftedLocalTimeTriple X L (T n) w ∈ E ∧
      fstPath (ShiftedLocalTimeTriple X L (T n) w) ∉ Eraw) ∨
      (fstPath (ShiftedLocalTimeTriple X L (T n) w) ∈ Eraw ∧
      ShiftedLocalTimeTriple X L (T n) w ∉ E)) at hne
    tauto
  let W (w : Omega) (u : NNReal) := X0 (R n w+u) w-X0 (R n w) w
  let Q (w : Omega) (u : NNReal) := X0 u w
  have hTs : IsStoppingTime J (T n) := hStop n
  obtain ⟨hW,hLaw⟩ := Kyprianou.Ch03.strongMarkovExtendedRestrictedPathV1 P J X0 hY hJ
    (Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P J X0 hY hJ)
    (T n) hTs (R n) (hcoe n)
  have hQ : Measurable Q := by
    apply measurable_pi_lambda
    intro r
    by_cases hr : r = 0
    · simp [Q,X0,hr]
    · simpa [Q,X0,hr] using hX.1 r
  let S := {w | T n w ≠ ⊤}
  have hWr : AEMeasurable W (P.restrict (D0 ∩ S)) :=
    hW.mono_measure (Measure.restrict_mono (inter_subset_right : D0 ∩ S ⊆ S) le_rfl)
  have he := congrArg (fun M : Measure (NNReal → ℝ) => M Eraw) (hLaw D0 hDcut)
  change (Measure.map W (P.restrict (D0 ∩ S))) Eraw =
    (P (D0 ∩ S) • Measure.map Q P) Eraw at he
  rw [Measure.map_apply_of_aemeasurable hWr hEraw,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply hQ hEraw,Measure.restrict_apply₀ (hWr.nullMeasurable hEraw)] at he
  have hleft : (W ⁻¹' Eraw ∩ (D0 ∩ S) : Set Omega) =ᵐ[P]
      {w | T (n+k) w ≠ ⊤ ∧ w ∈ D0 ∧ Y (n+k) w-Y n w ∈ B} := by
    filter_upwards [hAgree,hShift,hEq] with w ha hs hx
    apply propext
    change (W w ∈ Eraw ∧ (w ∈ D0 ∧ T n w ≠ ⊤)) ↔ _
    have hse : (T n w ≠ ⊤ ∧ w ∈ D0 ∧ ShiftedLocalTimeTriple X L (T n) w ∈ E) ↔
      T (n+k) w ≠ ⊤ ∧ w ∈ D0 ∧ Y (n+k) w-Y n w ∈ B := Iff.of_eq hs
    have hw (ht : T n w ≠ ⊤) : W w = fstPath (ShiftedLocalTimeTriple X L (T n) w) := by
      funext u
      change X0 (R n w+u) w-X0 (R n w) w = (ShiftedLocalTimeTriple X L (T n) w u).1
      rw [← hx,← hx]
      simp [ShiftedLocalTimeTriple,ht,R]
    constructor
    · rintro ⟨hW',hd,ht⟩
      exact hse.mp ⟨ht,hd,(ha ht).mpr (hw ht ▸ hW')⟩
    · intro hb
      obtain ⟨ht,hd,hE'⟩ := hse.mpr hb
      exact ⟨(hw ht).symm ▸ (ha ht).mp hE',hd,ht⟩
  have hright : D0 ∩ S = {w | T n w ≠ ⊤ ∧ w ∈ D0} := by ext w; exact and_comm
  have hfresh : (Q ⁻¹' Eraw : Set Omega) =ᵐ[P] {w | T k w ≠ ⊤ ∧ Y k w ∈ B} := by
    filter_upwards [hRawOrig,hEq] with w hr hx
    apply propext
    change Q w ∈ Eraw ↔ _
    rw [show Q w = (fun u => X u w) from funext fun u => (hx u).symm]
    exact hr
  rw [measure_congr hleft,hright,measure_congr hfresh] at he
  exact he
