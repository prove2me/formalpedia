-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousLocalTimeImpliesClosedRegular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:44:24.736511+00:00
-- url     : https://prove2.me/submissions/89426a94-1495-4d51-b12d-1e443dd82f76

import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    (∃ L : NNReal → Omega → NNReal, IsContinuousLocalTimeAtMaximum P F X L) →
    IsRegularFor P X 0 (Set.Ici 0) := by
  rintro ⟨L, hL⟩
  have ha : ∀ᵐ w ∂P, firstEntranceTime X 0 (Set.Ici 0) w = 0 := by
    filter_upwards [hX.2.1, hX.2.2.2.2, hL.2.2.1] with w hzero hcad hw
    obtain ⟨hc, hm, hz, f, hf, hs⟩ := hw
    have hsup : runningMaximum X 0 w = X 0 w := by
      simp [runningMaximum, Set.Icc_self]
    have hcontact : (0 : NNReal) ∈ MaximumContactTimes X w := by
      exact hsup.symm
    let mu := f.measure + ENNReal.ofReal (L 0 w : Real) •
      Measure.dirac (0 : NNReal)
    have hmu : mu = f.measure := by simp [mu, hz]
    have hsupport : mu.support = closure (MaximumContactTimes X w) := hs
    have h0 : (0 : NNReal) ∈ mu.support := by
      rw [hsupport]
      exact subset_closure hcontact
    by_contra hn
    let T := firstEntranceTime X 0 (Set.Ici 0) w
    have hT : (0 : WithTop NNReal) < T := bot_lt_iff_ne_bot.mpr hn
    have he : ∃ e : NNReal, 0 < e ∧ (e : WithTop NNReal) < T := by
      by_cases ht : T = ⊤
      · exact ⟨1, zero_lt_one, by simp [ht]⟩
      · let u := T.untopD 0
        have hu : (u : WithTop NNReal) = T := by
          dsimp [u]
          generalize hq : T = v at ht ⊢
          cases v using WithTop.recTopCoe with
          | top => exact (ht rfl).elim
          | coe x => rfl
        have hup : 0 < u := by
          rw [← hu] at hT
          exact_mod_cast hT
        exact ⟨u/2, by positivity, by rw [← hu]; exact_mod_cast half_lt_self hup⟩
    obtain ⟨e, hep, heT⟩ := he
    have hno : MaximumContactTimes X w ⊆ ({0} ∪ Set.Ici e) := by
      intro t ht
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · right
        by_contra h
        have hlt : t < e := lt_of_not_ge h
        have hpos : 0 < t := bot_lt_iff_ne_bot.mpr ht0
        have hle : X 0 w ≤ runningMaximum X t w := by
          apply le_csSup
          · have hb := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
                (fun r => X r w) (fun r => (hcad r).1) (fun r => by
                  rcases (hcad r).2 with hr | hr
                  · subst r
                    exact ⟨X 0 w, by simp⟩
                  · exact hr) t
            obtain ⟨b, hb⟩ := hb
            exact ⟨b, fun x hx => by
              obtain ⟨r, hr, rfl⟩ := hx
              exact hb ⟨⟨r, hr⟩, rfl⟩⟩
          · exact ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
        have hnonneg : 0 ≤ X t w := by
          change X t w = runningMaximum X t w at ht
          rw [ht, ← hzero]
          exact hle
        have hmin : T ≤ (t : WithTop NNReal) :=
          sInf_le ⟨t, ⟨hpos, by simpa using hnonneg⟩, rfl⟩
        exact (not_lt_of_ge hmin) (lt_trans (by exact_mod_cast hlt) heT)
    have hcl : mu.support ⊆ ({0} ∪ Set.Ici e) := by
      rw [hsupport]
      exact closure_minimal hno (isClosed_singleton.union isClosed_Ici)
    have hAtom : mu {0} = 0 := by
      rw [hmu, StieltjesFunction.measure_singleton]
      have hf0 : Function.leftLim (fun t : NNReal => f t) 0 = f 0 :=
        leftLim_eq_of_isBot (fun _ => bot_le)
      rw [hf0, sub_self, ENNReal.ofReal_zero]
    have hnull : mu (Set.Iio e) = 0 := by
      apply le_antisymm _ bot_le
      calc
        mu (Set.Iio e) ≤ mu ({0} ∪ mu.supportᶜ) := measure_mono (by
          intro t ht
          by_cases hm : t ∈ mu.support
          · rcases hcl hm with h | h
            · exact Or.inl h
            · exact False.elim (not_lt_of_ge (show e ≤ t from h) (show t < e from ht))
          · exact Or.inr hm)
        _ ≤ mu {0} + mu mu.supportᶜ := measure_union_le _ _
        _ = 0 := by rw [hAtom, Measure.measure_compl_support, add_zero]
    have hpositive := (Measure.mem_support_iff_forall 0).mp h0
      (Set.Iio e) (Iio_mem_nhds hep)
    exact (ne_of_gt hpositive) hnull
  unfold IsRegularFor
  have heq : {w | firstEntranceTime X 0 (Set.Ici 0) w = 0} =ᵐ[P] Set.univ := by
    filter_upwards [ha] with w hw
    change (firstEntranceTime X 0 (Set.Ici 0) w = 0) = True
    simp [hw]
  rw [measure_congr heq, measure_univ]
