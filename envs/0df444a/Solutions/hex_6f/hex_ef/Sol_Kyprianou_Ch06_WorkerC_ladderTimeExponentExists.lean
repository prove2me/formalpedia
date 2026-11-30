-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ladderTimeExponentExists
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:56:25.421062+00:00
-- url     : https://prove2.me/submissions/db3e0669-4f94-46c5-9bbf-c54ff2fd592b

import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_58.hex_a0.Thm_Kyprianou_Ch06_WorkerC_scalarSubordinatorLaplaceExponent
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_97.hex_d5.Thm_Kyprianou_Ch06_Bridges_bivariateProjectionSubordinator
import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Mathlib.Probability.Independence.Integration
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (a : NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hOccupation : ∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) :
    let isTimeExponent := fun (kill d : NNReal) (nu : Measure NNReal) =>
      nu {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤ ∧
      ∀ s q : NNReal,
        (∫ omega,
          let tau := inverseLocalTime L s omega
          if tau = ⊤ then (0 : Real) else
            Real.exp (-(q : Real) * (↑(tau.untopD 0) : Real)) ∂P) =
          Real.exp (-(s : Real) * ((kill : Real) +
            (d : Real) * (q : Real) +
            (∫⁻ y : NNReal, ENNReal.ofReal
              (1 - Real.exp (-(q : Real) * (y : Real))) ∂nu).toReal))
    (∃ (kill d : NNReal) (nu : Measure NNReal), isTimeExponent kill d nu) := by
  classical
  dsimp only
  let bounded : Set Omega := {w | BddAbove (Set.range (fun t : NNReal => X t w))}
  let total : Omega → WithTop NNReal := fun w =>
    sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ)
  let ladder : NNReal → Omega → NNReal × NNReal := fun t w =>
    ((inverseLocalTime L t w).untopD 0,
      (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal)
  let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
    fun w t => if (t : WithTop NNReal) < total w then
      (((ladder t w).1 : WithTop NNReal), ((ladder t w).2 : WithTop NNReal))
      else (⊤,⊤)
  obtain ⟨hm,hk,_,h01,hun,hbd⟩ :=
    Kyprianou.Ch06.ascendingLadderSubordinatorDichotomyV3
      P F X L hX hL hComplete hAdapted hIndependentOfPast
  let pr : NNReal × NNReal → Real := fun x => (x.1 : Real)
  have hpr : Continuous pr := by fun_prop
  have hprm : Monotone pr := fun _ _ h => by exact_mod_cast h.1
  have hprz : pr (0,0) = 0 := by rfl
  have hprd : ∀ a b : NNReal × NNReal, b ≤ a → pr (a-b) = pr a-pr b := by
    intro a b h
    change ((a.1-b.1 : NNReal) : Real) = (a.1 : Real)-(b.1 : Real)
    exact NNReal.coe_sub h.1
  let Phi (kill d : NNReal) (nu : Measure NNReal) (s q : NNReal) :=
    Real.exp (-(s : Real) * ((kill : Real) + (d : Real) * (q : Real) +
      (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-(q : Real) * (y : Real))) ∂nu).toReal))
  let val (q : NNReal) (t : WithTop NNReal) : Real :=
    if t = ⊤ then 0 else Real.exp (-(q : Real) * (↑(t.untopD (0 : NNReal)) : Real))
  have hvc (q x : NNReal) : val q (x : WithTop NNReal) =
      Real.exp (-(q : Real) * (x : Real)) := by
    change (if (x : WithTop NNReal) = ⊤ then 0 else
      Real.exp (-(q : Real) * (↑((x : WithTop NNReal).untopD 0) : Real))) = _
    rw [if_neg (show (x : WithTop NNReal) ≠ ⊤ from WithTop.coe_ne_top), WithTop.untopD_coe]
  have hval (q : NNReal) : Measurable (val q) := by
    apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul ((show Measurable (fun t : NNReal => (t : Real)) from by fun_prop).comp
        (WithTop.measurable_untopD 0)))
  change ∃ kill d : NNReal, ∃ nu : Measure NNReal,
    nu {0} = 0 ∧ (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤ ∧
      ∀ s q, (∫ w, val q (inverseLocalTime L s w) ∂P) = Phi kill d nu s q
  have hunk (hs : IsBivariateSubordinator P ladder)
      (hf : ∀ᵐ w ∂P, ∀ s, inverseLocalTime L s w ≠ ⊤) :
      ∃ d : NNReal, ∃ nu : Measure NNReal, nu {0} = 0 ∧
        (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤ ∧
        ∀ s q, (∫ w, val q (inverseLocalTime L s w) ∂P) = Phi 0 d nu s q := by
    have hsub := Kyprianou.Ch06.Bridges.bivariateProjectionSubordinator P ladder hs
      pr hpr hprm hprz hprd
    obtain ⟨d,nu,hn,hi,hLap⟩ :=
      Kyprianou.Ch06.WorkerC.scalarSubordinatorLaplaceExponent P
        (fun t w => (ladder t w).1) hsub
    refine ⟨d,nu,hn,hi,?_⟩
    intro s q
    have he : (∫ w, val q (inverseLocalTime L s w) ∂P) =
        ∫ w, Real.exp (-(q : Real) * ((ladder s w).1 : Real)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hf] with w hw
      simp [val,ladder,hw s]
    rw [he,hLap s q]
    simp [Phi]
  rcases h01 with h0 | h1
  · obtain ⟨hf,hs⟩ := hun h0
    obtain ⟨d,nu,hn,hi,he⟩ := hunk hs hf
    exact ⟨0,d,nu,hn,hi,he⟩
  · rcases hbd h1 with ⟨_,htop,hs⟩ | ⟨k,hkp,_,Q,hQP,hQs,hSurv,hInd,_,hmap⟩
    · have hf : ∀ᵐ w ∂P, ∀ s, inverseLocalTime L s w ≠ ⊤ := by
        filter_upwards [htop] with w hw
        intro s
        apply ((Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s).mp
        rw [show sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ) = ⊤ from hw]
        exact WithTop.coe_lt_top s
      obtain ⟨d,nu,hn,hi,he⟩ := hunk hs hf
      exact ⟨0,d,nu,hn,hi,he⟩
    · letI : IsProbabilityMeasure Q := hQP
      let path := {p : NNReal → NNReal × NNReal //
        p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧
        Monotone (fun t => (p t).2) ∧
        ∀ t, ContinuousWithinAt p (Set.Ici t) t ∧
          (t = 0 ∨ ∃ x, Tendsto p (nhdsWithin t (Set.Iio t)) (nhds x))}
      let S : NNReal → (path × NNReal) → NNReal × NNReal := fun t z => z.1.1 t
      have hsub := Kyprianou.Ch06.Bridges.bivariateProjectionSubordinator Q S hQs
        pr hpr hprm hprz hprd
      obtain ⟨d,nu,hn,hi,hLap⟩ :=
        Kyprianou.Ch06.WorkerC.scalarSubordinatorLaplaceExponent Q
          (fun t z => (S t z).1) hsub
      refine ⟨k.toNNReal,d,nu,hn,hi,?_⟩
      intro s q
      let K : (path × NNReal) → WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal) :=
        fun z => ((z.2 : WithTop NNReal), fun t => if t < z.2 then
          (((z.1.1 t).1 : WithTop NNReal),((z.1.1 t).2 : WithTop NNReal)) else (⊤,⊤))
      have hKm : Measurable K := by
        refine (WithTop.measurable_coe.comp measurable_snd).prodMk ?_
        refine measurable_pi_lambda _ (fun t => ?_)
        apply Measurable.ite (measurableSet_lt measurable_const measurable_snd) _ measurable_const
        exact (WithTop.measurable_coe.comp (hQs.1 t).fst).prodMk
          (WithTop.measurable_coe.comp (hQs.1 t).snd)
      let g : (WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal)) → Real :=
        fun z => val q ((z.2 s).1)
      have hgm : Measurable g := (hval q).comp ((measurable_pi_apply s).comp measurable_snd).fst
      have heq : (∫ w, val q (inverseLocalTime L s w) ∂P) =
          ∫ z, g (K z) ∂Q := by
        have h := congrArg (fun M : Measure (WithTop NNReal ×
          (NNReal → WithTop NNReal × WithTop NNReal)) => ∫ z, g z ∂M) hmap
        change (∫ z, g z ∂Measure.map (fun w => (total w,killed w)) P) =
          ∫ z, g z ∂Measure.map K Q at h
        rw [integral_map (hm.prodMk hk).aemeasurable hgm.aestronglyMeasurable,
          integral_map hKm.aemeasurable hgm.aestronglyMeasurable] at h
        rw [← h]
        apply integral_congr_ae
        apply Eventually.of_forall
        intro w
        have hsurv := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s
        change ((s : WithTop NNReal) < total w ↔ inverseLocalTime L s w ≠ ⊤) at hsurv
        change val q (inverseLocalTime L s w) = val q ((killed w s).1)
        by_cases hf : inverseLocalTime L s w = ⊤
        · have hn : ¬ (s : WithTop NNReal) < total w := fun h => hsurv.mp h hf
          have hK : killed w s = (⊤,⊤) := if_neg hn
          rw [hK,hf]
        
        · have hp := hsurv.mpr hf
          have hK : killed w s = (((ladder s w).1 : WithTop NNReal),((ladder s w).2 : WithTop NNReal)) := if_pos hp
          rw [hK]
          change val q (inverseLocalTime L s w) =
            val q (↑((inverseLocalTime L s w).untopD (0 : NNReal)) : WithTop NNReal)
          rw [hvc]
          exact if_neg hf
      let f : NNReal → Real := fun t => if s < t then 1 else 0
      let e : (NNReal → NNReal × NNReal) → Real :=
        fun p => Real.exp (-(q : Real) * ((p s).1 : Real))
      have hfm : Measurable f := Measurable.ite measurableSet_Ioi measurable_const measurable_const
      have hem : Measurable e := by fun_prop
      have hpath : Measurable (fun z : path × NNReal => z.1.1) :=
        measurable_subtype_coe.comp measurable_fst
      have hind := Kyprianou.Ch06.Bridges.finiteCylindersImplyPathIndependence Q S
        (fun z => z.2) hQs.1 measurable_snd hInd
      have hfact := hind.integral_fun_comp_mul_comp
        (f := f) (g := e) measurable_snd.aemeasurable hpath.aemeasurable
        hfm.aestronglyMeasurable hem.aestronglyMeasurable
      have hkill : (∫ z, g (K z) ∂Q) = ∫ z, f z.2 * e z.1.1 ∂Q := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by
          by_cases hz : s < z.2
          · change val q ((if s < z.2 then
                (((z.1.1 s).1 : WithTop NNReal),((z.1.1 s).2 : WithTop NNReal))
                else (⊤,⊤)).1) = (if s < z.2 then 1 else 0) * e z.1.1
            rw [if_pos hz,if_pos hz,one_mul]
            exact hvc q (z.1.1 s).1
          · simp [g,K,val,f,e,hz])
      have hsurv : (∫ z, f z.2 ∂Q) = Real.exp (-k * (s : Real)) := by
        change (∫ z, ({z : path × NNReal | s < z.2}).indicator (fun _ => (1 : Real)) z ∂Q) = _
        rw [integral_indicator_const 1 (measurableSet_lt measurable_const measurable_snd)]
        simp [Measure.real,hSurv s,ENNReal.toReal_ofReal,Real.exp_nonneg]
      have hE : (∫ z, e z.1.1 ∂Q) =
          Real.exp (-(s : Real) * ((d : Real)*(q : Real) +
            (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-(q : Real) * (y : Real))) ∂nu).toReal)) :=
        hLap s q
      rw [heq,hkill]
      change (∫ z, f z.2 * e z.1.1 ∂Q) = _
      change (∫ z, f z.2 * e z.1.1 ∂Q) =
        (∫ z, f z.2 ∂Q) * ∫ z, e z.1.1 ∂Q at hfact
      rw [hfact,hsurv,hE,← Real.exp_add]
      unfold Phi
      rw [Real.coe_toNNReal k hkp.le]
      congr 1
      ring
