-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markedClockAdmissibilityFromRegenerationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T19:36:29.923061+00:00
-- url     : https://prove2.me/submissions/76e57c09-a81c-4e0e-b2d7-e91273fba832

import Theorems.hex_dc.hex_c5.Thm_Kyprianou_Ch06_WorkerC_markedClockStieltjesSupport
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

open Set

open scoped Topology
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0))
    (lam : Real) (hl : 0 < lam)
    (Nmono : NNReal → Omega → Nat)
    (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t))
    (hNmono : ∀ w, Monotone (fun t => Nmono t w))
    (hNae : ∀ᵐ w ∂P, ∀ t : NNReal, Nmono t w = ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).ncard)
    (hNloc : ∀ w t, ∀ᶠ u in nhdsWithin t (Set.Ici t), Nmono u w = Nmono t w)
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (hQprob : IsProbabilityMeasure Q) (hQcomp : Q.IsComplete)
    (hpi_meas : Measurable pi) (hpi_map : Measure.map pi Q = P)
    (hm_meas : ∀ i, Measurable (marks i))
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) → Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (hFin : ∀ᵐ omega ∂P, ∀ t : NNReal, Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧ X s omega = runningMaximum X s omega})
    (Fext : NNReal → MeasurableSpace OmegaExt)
    (hExt : IsFiltration Fext ∧ IsRightContinuousFiltration Fext)
    (hClock : ∀ (t : NNReal), @Measurable OmegaExt NNReal (Fext t) inferInstance
      (fun z => ∑ i ∈ Finset.range (Nmono t (pi z) + 1), marks i z))
    (hRegen : LocalTimeRegeneration Q Fext (fun t z => X t (pi z))
      (fun (t : NNReal) (z : OmegaExt) => ∑ i ∈ Finset.range (Nmono t (pi z) + 1), marks i z)) :
    IsAdmissibleLocalTimeAtMaximum Q Fext (fun t z => X t (pi z))
      (fun (t : NNReal) (z : OmegaExt) => ∑ i ∈ Finset.range (Nmono t (pi z) + 1), marks i z) := by
  classical
  letI : IsProbabilityMeasure Q := hQprob
  letI : P.IsComplete := ⟨fun A hA => hF.1.2 0 A (hComplete 0 A hA)⟩
  let Y : NNReal → OmegaExt → Real := fun t z => X t (pi z)
  let L : NNReal → OmegaExt → NNReal :=
    fun t z => ∑ i ∈ Finset.range (Nmono t (pi z) + 1), marks i z
  have hNX : ∀ᵐ z ∂Q, ∀ t,
      Nmono t (pi z) = (MaximumContactTimes Y z ∩ Ioc 0 t).ncard := by
    have h : ∀ᵐ w ∂Q.map pi, ∀ t, Nmono t w = (MaximumContactTimes X w ∩ Ioc 0 t).ncard := by
      rw [hpi_map]
      exact hNae
    exact ae_of_ae_map hpi_meas.aemeasurable h
  have hFX : ∀ᵐ z ∂Q, ∀ t, (MaximumContactTimes Y z ∩ Ioc 0 t).Finite := by
    have h : ∀ᵐ w ∂Q.map pi, ∀ t, (MaximumContactTimes X w ∩ Ioc 0 t).Finite := by
      rw [hpi_map]
      filter_upwards [hFin] with w hw t
      convert hw t using 1
      ext u
      change (X u w = runningMaximum X u w ∧ (0 < u ∧ u ≤ t)) ↔
        (0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w)
      tauto
    exact ae_of_ae_map hpi_meas.aemeasurable h
  have hposMass (i : Nat) : Q {z | 0 < marks i z} = 1 := by rw [hExp i 0]; simp
  have hpos : ∀ᵐ z ∂Q, ∀ i, 0 < marks i z := by
    apply ae_all_iff.mpr
    intro i
    rw [ae_iff]
    have hme : MeasurableSet {z | 0 < marks i z} := measurableSet_lt measurable_const (hm_meas i)
    change Q ({z | 0 < marks i z}ᶜ) = 0
    rw [MeasureTheory.measure_compl hme (by simp), hposMass]
    simp
  have he0 : ∀ᵐ z ∂Q, L 0 z = marks 0 z := by
    filter_upwards [hNX] with z hz
    simp [L, hz 0]
  have hIrY : IsIrregularFor Q Y 0 (Ici 0) := by
    unfold IsIrregularFor at hirreg ⊢
    have hm : MeasurableSet {w | firstEntranceTime X 0 (Ici 0) w = 0} :=
      measurableSet_of_null hirreg
    change Q (pi ⁻¹' {w | firstEntranceTime X 0 (Ici 0) w = 0}) = 0
    rw [← Measure.map_apply hpi_meas hm, hpi_map]
    exact hirreg
  refine ⟨hExt.1,hExt.2,hClock,?_,?_,hRegen,?_,?_⟩
  · filter_upwards [hNX,hFX,hpos] with z hn hf hp
    let C := MaximumContactTimes Y z
    have hL (t : NNReal) : L t z =
        ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard + 1), marks i z := by simp only [L, hn t, C]
    have hPath := Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths C hf (fun i => marks i z)
    have hm : Monotone (fun t => L t z) := by
      intro a b hab
      change L a z ≤ L b z
      rw [hL, hL]
      exact hPath.2.2.1 hab
    have hr (t : NNReal) : ContinuousWithinAt (fun u => L u z) (Ici t) t := by
      have he : (fun u => L u z) =ᶠ[nhdsWithin t (Ici t)] (fun _ => L t z) := by
        filter_upwards [hNloc (pi z) t] with u hu
        simp only [L,hu]
      exact Filter.Tendsto.congr' he.symm tendsto_const_nhds
    obtain ⟨g,hg,hs⟩ := Kyprianou.Ch06.WorkerC.markedClockStieltjesSupport C hf
      (fun i => marks i z) hp (fun t => L t z) hL hm hr
    have hC0 : (0 : NNReal) ∈ C := by
      change Y 0 z = runningMaximum Y 0 z
      simp [runningMaximum]
    have hC : insert 0 (C ∩ Ioi 0) = C := by
      ext t
      by_cases ht : t = 0
      · subst t; simp [hC0]
      · simp [ht, pos_iff_ne_zero]
    exact ⟨hr,hm,g,hg,hs.trans (congrArg closure hC)⟩
  · refine ⟨0,?_⟩
    have hq : Q {z | L 0 z ≠ 0} = Q {z | 0 < marks 0 z} := by
      apply measure_congr
      filter_upwards [he0] with z hz
      change (L 0 z ≠ 0) = (0 < marks 0 z)
      rw [hz, pos_iff_ne_zero]
    rw [hq,hposMass]
    exact zero_lt_one
  · intro h
    unfold IsRegularFor at h
    unfold IsIrregularFor at hIrY
    rw [hIrY] at h
    exact (zero_ne_one h).elim
  · intro _
    refine ⟨lam,hl,marks,hm_meas,hExp,hIID,?_,?_⟩
    · intro k m A B times hA hB
      let S : Set Omega := {w | ∀ j : Fin m, X (times j) w ∈ B j}
      have hS : MeasurableSet S := by
        rw [show S = ⋂ j : Fin m, (X (times j)) ⁻¹' B j by ext w; simp [S]]
        exact MeasurableSet.iInter fun j => hX.1 _ (hB j)
      have he : Q {z | ∀ j : Fin m, Y (times j) z ∈ B j} = P S := by
        change Q (pi ⁻¹' S) = P S
        rw [← Measure.map_apply hpi_meas hS, hpi_map]
      rw [he, mul_comm]
      convert hMarkPath k A S hA hS using 2
      ext z
      change ((∀ i : Fin k, marks i z ∈ A i) ∧ pi z ∈ S) ↔
        (pi z ∈ S ∧ (∀ i : Fin k, marks i z ∈ A i))
      exact and_comm
    · filter_upwards [hFX,hNX] with z hf hn t
      have he : (MaximumContactTimes Y z ∩ Ioc 0 t) =
          {u | 0 < u ∧ u ≤ t ∧ Y u z = runningMaximum Y u z} := by
        ext u
        change (Y u z = runningMaximum Y u z ∧ (0 < u ∧ u ≤ t)) ↔
          (0 < u ∧ u ≤ t ∧ Y u z = runningMaximum Y u z)
        tauto
      have hh := hf t
      rw [he] at hh
      refine ⟨hh,?_⟩
      simp only [L,hn t,he,Set.ncard_eq_toFinset_card _ hh]
