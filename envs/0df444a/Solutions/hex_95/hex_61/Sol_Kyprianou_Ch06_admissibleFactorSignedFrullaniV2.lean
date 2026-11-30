-- Prove2me | solution 1 for Kyprianou.Ch06.admissibleFactorSignedFrullaniV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:46:46.439229+00:00
-- url     : https://prove2.me/submissions/91bc086d-0a06-46a2-988b-a469403c2500

import Theorems.hex_9c.hex_7e.Thm_Kyprianou_Ch06_Bridges_admissiblePairFiniteVariationJumpRepresentationV2
import Theorems.hex_3c.hex_6b.Thm_Kyprianou_Ch06_Bridges_exponentialTimeLevyKernelMeasureV2
import Theorems.hex_e3.hex_cc.Thm_Kyprianou_Ch06_Bridges_finiteVariationJointJumpExponentInjectiveV2
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (p : Real)
    (psi : Real → Complex)
    (muPlus muMinus : Measure (NNReal × Real))
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hPositive : IsAdmissibleWienerHopfFactor true muPlus)
    (hNegative : IsAdmissibleWienerHopfFactor false muMinus)
    (hFirst : ∀ (vartheta theta : Real),
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muPlus) *
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muMinus) =
        (↑p : Complex) /
          ((↑p : Complex) -
            Complex.I * (↑vartheta : Complex) + psi theta)) :
    (∀ vartheta theta : Real,
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muPlus) =
        Complex.exp (∫ t in Set.Ioi (0 : Real),
          ∫ omega,
            if 0 < X t.toNNReal omega then
              (Complex.exp (Complex.I *
                (↑(vartheta * t + theta * X t.toNNReal omega) : Complex)) - 1) *
                  Complex.exp (↑(-p * t) : Complex) / (↑t : Complex)
            else (0 : Complex) ∂P ∂volume)) ∧
    (∀ vartheta theta : Real,
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muMinus) =
        Complex.exp (∫ t in Set.Ioi (0 : Real),
          ∫ omega,
            if X t.toNNReal omega < 0 then
              (Complex.exp (Complex.I *
                (↑(vartheta * t + theta * X t.toNNReal omega) : Complex)) - 1) *
                  Complex.exp (↑(-p * t) : Complex) / (↑t : Complex)
            else (0 : Complex) ∂P ∂volume)) := by
  obtain ⟨mp,mm,hp0,hm0,hps,hms,hpi,hmi,hpk,hmk,hpc,hmc⟩ :=
    Bridges.admissiblePairFiniteVariationJumpRepresentationV2 P X p psi
      muPlus muMinus hp hX hNonCompound hPsi hPositive hNegative hFirst
  obtain ⟨J,hJ0,hJi,hJk,hJc,hJp,hJm⟩ :=
    Bridges.exponentialTimeLevyKernelMeasureV2 P X p psi hp hX hNonCompound hPsi
  have hsum : mp + mm = J := by
    apply Bridges.finiteVariationJointJumpExponentInjectiveV2 (mp+mm) J
    · rw [Measure.add_apply, hp0, hm0, add_zero]
    · exact measure_mono_null (fun z hz => by simpa using congrArg Prod.snd (mem_singleton_iff.mp hz)) hJ0
    · exact hpi.add_measure hmi
    · exact hJi
    · intro v t
      exact (hpk v t).add_measure (hmk v t)
    · exact hJk
    · intro v t
      rw [integral_add_measure (hpk v t) (hmk v t),Complex.exp_add,
        ← hpc v t, ← hmc v t,hFirst v t,hJc v t]
  have hz : mp {z | z.2 = 0} + mm {z | z.2 = 0} = 0 := by
    rw [← Measure.add_apply,hsum,hJ0]
  have hzP := (add_eq_zero.mp hz).1
  have hzM := (add_eq_zero.mp hz).2
  let S : Set (NNReal × Real) := {z | 0 < z.2}
  let T : Set (NNReal × Real) := {z | z.2 < 0}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  have hT : MeasurableSet T := measurableSet_lt measurable_snd measurable_const
  have hSc : Sᶜ ⊆ T ∪ {z | z.2 = 0} := by
    intro z hz
    change ¬ 0 < z.2 at hz
    rcases lt_or_eq_of_le (le_of_not_gt hz) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hTc : Tᶜ ⊆ S ∪ {z | z.2 = 0} := by
    intro z hz
    change ¬ z.2 < 0 at hz
    rcases lt_or_eq_of_le (le_of_not_gt hz) with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  have hmpc : mp Sᶜ = 0 :=
    measure_mono_null hSc (measure_union_null hps hzP)
  have hmmc : mm Tᶜ = 0 :=
    measure_mono_null hTc (measure_union_null hms hzM)
  have hmp : mp.restrict S = mp := by
    have h := Measure.restrict_add_restrict_compl (μ := mp) hS
    rw [Measure.restrict_eq_zero.mpr hmpc,add_zero] at h
    exact h
  have hmm : mm.restrict T = mm := by
    have h := Measure.restrict_add_restrict_compl (μ := mm) hT
    rw [Measure.restrict_eq_zero.mpr hmmc,add_zero] at h
    exact h
  have hP : mp = J.restrict S := by
    have h := congrArg (fun m : Measure (NNReal × Real) => m.restrict S) hsum
    rw [Measure.restrict_add,hmp,Measure.restrict_eq_zero.mpr hms,add_zero] at h
    exact h
  have hM : mm = J.restrict T := by
    have h := congrArg (fun m : Measure (NNReal × Real) => m.restrict T) hsum
    rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr hps,zero_add,hmm] at h
    exact h
  constructor
  · intro v t
    rw [hpc v t,hP,hJp v t]
  · intro v t
    rw [hmc v t,hM,hJm v t]
