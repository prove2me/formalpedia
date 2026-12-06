-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.measuredMonotoneSupKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:21:11.793907+00:00
-- url     : https://prove2.me/submissions/d7122116-43c0-43a7-9315-f48442c1b228

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_8e.hex_15.Thm_Kyprianou_Ch09_AppellLane_finiteGatedRestartPointwise
import Theorems.hex_8d.hex_0e.Thm_Kyprianou_Ch09_AppellLane_rawFiniteSupObserver
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_aa.hex_96.Thm_Kyprianou_Ch09_McKean_sourceActualRestart
import Theorems.hex_0e.hex_94.Thm_Kyprianou_Ch09_McKean_gatedProductRemoveRestrict
import Theorems.hex_f8.hex_39.Thm_Kyprianou_Ch09_McKean_positiveRateExponentialHorizonFinite
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- For any actual extended stopping time, the monotone fresh supremum test
discounted by its time is bounded by testing the full supremum. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (hq : 0 < q)
    (hX : SourceModel P X F)
    (hM : ∀ s : ℝ≥0, M (Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ))))
    (x : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hgmon : Monotone g)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) :
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let P' := P.restrict {w | τ w ≠ ⊤}
    (∫⁻ w, ENNReal.ofReal (Real.exp (-q*(T w : ℝ))) *
      (∫⁻ p : Ω × WithTop ℝ≥0, g (x + X (T w) w + expMaximum X id p) ∂(P.prod M)) ∂P')
      ≤ ∫⁻ p, g (x + expMaximum X id p) ∂(P.prod M) := by
  intro T P'
  obtain ⟨hτm,_,_,_⟩ := Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw P F X hX τ hτ
  obtain ⟨G,hGm,hG⟩ := Kyprianou.Ch09.AppellLane.rawFiniteSupObserver
  have hMtop : ∀ᵐ s ∂M, s ≠ ⊤ :=
    (Kyprianou.Ch09.McKean.positiveRateExponentialHorizonFinite M q hq hM).mono fun _ h => h.2
  have hPath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      ∀ t : ℝ≥0, BddAbove ((fun s => X s w) '' Iic t) := by
    filter_upwards [hX.1.cadlag_ae] with w hw
    exact ⟨by simp [hX.1.start_zero], fun t => (hw t).1, fun t => by
      convert Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun r => X r w) hw t using 1
      ext z
      constructor
      · rintro ⟨r,hr,rfl⟩; exact ⟨r,hr,rfl⟩
      · rintro ⟨r,hr,rfl⟩; exact ⟨r,hr,rfl⟩⟩
  have hObs : ∀ᵐ p : Ω × WithTop ℝ≥0 ∂(P.prod M),
      G ((fun s => X s p.1),p.2) = expMaximum X id p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hPath,
      Measure.quasiMeasurePreserving_snd.ae hMtop] with p hp hpfin
    rcases h : p.2 with _ | t
    · exact (hpfin h).elim
    · have hc : p.2 = (t : WithTop ℝ≥0) := h
      change G ((fun s => X s p.1),(t : WithTop ℝ≥0)) = pathSupAt X p.2 p.1
      rw [hc,hG _ hp.1 hp.2.1 hp.2.2,pathSupAt]
      rw [show {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
        Iic t by ext s; exact WithTop.coe_le_coe]
  let U := fun w => (T w, X (T w) w)
  let W := fun w r => X (T w+r) w - X (T w) w
  let C := {p : Ω × WithTop ℝ≥0 | τ p.1 < p.2}
  let H := fun p : ((ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) × WithTop ℝ≥0 =>
    g (x + p.1.1.2 + G (p.1.2,p.2))
  have hHm : Measurable H := hg.comp
    ((measurable_const.add (measurable_snd.comp (measurable_fst.comp measurable_fst))).add
      (hGm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  let L := fun p : Ω × WithTop ℝ≥0 => H ((U p.1,W p.1),p.2-(T p.1 : WithTop ℝ≥0))
  have hLaw : ExponentialHorizon M q id := Or.inr ⟨hq,hM⟩
  have hRun := Kyprianou.Ch09.McKean.sourceActualRestart P M F X hX id q
    measurable_id.aemeasurable hLaw τ hτ H hHm
  simp only [Measure.map_id] at hRun
  calc
    _ = (∫⁻ w, ENNReal.ofReal (Real.exp (-q*(T w : ℝ))) *
        (∫⁻ p : Ω × WithTop ℝ≥0, H ((U w,fun s => X s p.1),p.2) ∂(P.prod M)) ∂P') := by
      apply lintegral_congr
      intro w
      congr 1
      exact lintegral_congr_ae (hObs.mono fun p hp => by simp only [H,U,hp])
    _ = ∫⁻ p, C.indicator L p ∂(P.prod M) := by
      exact hRun.symm.trans
        (Kyprianou.Ch09.McKean.gatedProductRemoveRestrict P M τ hτm L)
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hPath,
        Measure.quasiMeasurePreserving_snd.ae hMtop,hObs] with p hp hpfin hO
      lift p.2 to ℝ≥0 using hpfin with s hs
      have hi := (Kyprianou.Ch09.AppellLane.finiteGatedRestartPointwise G hG
        (fun u => X u p.1) hp.1 hp.2.1 hp.2.2 (τ p.1) s x).1 g (fun _ => zero_le) hgmon
      simpa only [C, Set.indicator, mem_setOf_eq, L,H,U,W,T,← hs, hO] using hi
