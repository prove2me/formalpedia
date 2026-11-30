-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.admissibleSignedFactorDampedComparisonV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:01:16.627889+00:00
-- url     : https://prove2.me/submissions/b31092b3-cc81-4bf0-93bc-7c856779c724

import Theorems.hex_96.hex_79.Thm_Kyprianou_Ch06_Bridges_admissiblePairFullDampedJumpRepresentationV2
import Theorems.hex_44.hex_38.Thm_Kyprianou_Ch06_Bridges_exponentialTimeLevyKernelGenericMeasureV2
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
    (∀ (a c A C : Complex), 0 ≤ a.re → 0 ≤ c.re → 0 ≤ A.re → 0 ≤ C.re →
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂muPlus) *
        Complex.exp (∫ r in Ioi (0 : Real), ∫ w,
          if 0 < X r.toNNReal w then
            (Complex.exp (-A*(r : Complex)-C*(↑(|X r.toNNReal w|) : Complex)) -
             Complex.exp (-a*(r : Complex)-c*(↑(|X r.toNNReal w|) : Complex))) *
              Complex.exp (↑(-p*r) : Complex)/(r : Complex)
          else 0 ∂P ∂volume) =
      ∫ z, Complex.exp (-A*(↑(z.1 : Real) : Complex)-C*(↑(|z.2| : Real) : Complex)) ∂muPlus) ∧
    (∀ (a c A C : Complex), 0 ≤ a.re → 0 ≤ c.re → 0 ≤ A.re → 0 ≤ C.re →
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂muMinus) *
        Complex.exp (∫ r in Ioi (0 : Real), ∫ w,
          if X r.toNNReal w < 0 then
            (Complex.exp (-A*(r : Complex)-C*(↑(|X r.toNNReal w|) : Complex)) -
             Complex.exp (-a*(r : Complex)-c*(↑(|X r.toNNReal w|) : Complex))) *
              Complex.exp (↑(-p*r) : Complex)/(r : Complex)
          else 0 ∂P ∂volume) =
      ∫ z, Complex.exp (-A*(↑(z.1 : Real) : Complex)-C*(↑(|z.2| : Real) : Complex)) ∂muMinus) := by
  obtain ⟨mp,mm,hp0,hm0,hps,hms,hpi,hmi,hpk,hmk,hpc,hmc,hpd,hmd⟩ :=
    Bridges.admissiblePairFullDampedJumpRepresentationV2 P X p psi
      muPlus muMinus hp hX hNonCompound hPsi hPositive hNegative hFirst
  obtain ⟨J,hJ0,hJi,hJk,hJc,hJp,hJm,hgen⟩ :=
    Bridges.exponentialTimeLevyKernelGenericMeasureV2 P X p psi hp hX hNonCompound hPsi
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
  have compare (mu : Measure (NNReal × Real)) (U : Set Real) (hU : MeasurableSet U)
      (hD : ∀ a c : Complex, 0 ≤ a.re → 0 ≤ c.re →
        Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1)
          (J.restrict {z | z.2 ∈ U}) ∧
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) =
          Complex.exp (∫ z in {z | z.2 ∈ U}, Complex.exp
            (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1 ∂J))
      (a c A C : Complex) (ha : 0 ≤ a.re) (hc : 0 ≤ c.re)
      (hA : 0 ≤ A.re) (hC : 0 ≤ C.re) :
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex)) ∂mu) *
        Complex.exp (∫ r in Ioi (0 : Real), ∫ w,
          {w | X r.toNNReal w ∈ U}.indicator (fun w =>
            (Complex.exp (-A*(r : Complex)-C*(↑(|X r.toNNReal w|) : Complex)) -
             Complex.exp (-a*(r : Complex)-c*(↑(|X r.toNNReal w|) : Complex))) *
              Complex.exp (↑(-p*r) : Complex)/(r : Complex)) w ∂P ∂volume) =
      ∫ z, Complex.exp (-A*(↑(z.1 : Real) : Complex)-C*(↑(|z.2| : Real) : Complex)) ∂mu := by
    let f (a c : Complex) (z : NNReal × Real) :=
      Complex.exp (-a*(↑(z.1 : Real) : Complex)-c*(↑(|z.2| : Real) : Complex))-1
    let g (z : NNReal × Real) := f A C z-f a c z
    have hg : Measurable g := by unfold g f; fun_prop
    obtain ⟨hi,hL⟩ := hD a c ha hc
    obtain ⟨hI,hR⟩ := hD A C hA hC
    have h := hgen g U hg hU (hI.sub hi)
    have he : (∫ z in {z | z.2 ∈ U}, g z ∂J) =
        ∫ r in Ioi (0 : Real), ∫ w,
          {w | X r.toNNReal w ∈ U}.indicator (fun w =>
            (Complex.exp (-A*(r : Complex)-C*(↑(|X r.toNNReal w|) : Complex)) -
             Complex.exp (-a*(r : Complex)-c*(↑(|X r.toNNReal w|) : Complex))) *
              Complex.exp (↑(-p*r) : Complex)/(r : Complex)) w ∂P ∂volume := by
      rw [h]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      apply integral_congr_ae
      filter_upwards [] with w
      have hr0 : 0 < r := hr
      have hr' := Real.coe_toNNReal _ hr0.le
      by_cases hw : X r.toNNReal w ∈ U <;> simp [Set.indicator_apply,hw,g,f,hr'] <;> ring
    rw [hL,hR,← he,← Complex.exp_add]
    congr 1
    rw [show g = fun z => f A C z-f a c z from rfl,integral_sub hI hi]
    change (∫ z in {z | z.2 ∈ U}, f a c z ∂J) +
      ((∫ z in {z | z.2 ∈ U}, f A C z ∂J)-(∫ z in {z | z.2 ∈ U}, f a c z ∂J)) =
      ∫ z in {z | z.2 ∈ U}, f A C z ∂J
    ring
  constructor
  · intro a c A C ha hc hA hC
    have h := compare muPlus (Ioi 0) measurableSet_Ioi (by simpa only [hP,mem_Ioi] using hpd)
      a c A C ha hc hA hC
    simpa only [Set.indicator_apply,mem_setOf_eq,mem_Ioi] using h
  · intro a c A C ha hc hA hC
    have h := compare muMinus (Iio 0) measurableSet_Iio (by simpa only [hM,mem_Iio] using hmd)
      a c A C ha hc hA hC
    simpa only [Set.indicator_apply,mem_setOf_eq,mem_Iio] using h
