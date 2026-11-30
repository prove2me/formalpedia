-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyMeshUnitMeanPotential
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:17:09.855421+00:00
-- url     : https://prove2.me/submissions/b048fcd9-6ffb-4cbd-bb2a-43d68ca97517

import Mathlib
import Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
import Theorems.hex_83.hex_d5.Thm_Kyprianou_Ch06_WorkerC1_stoppedDiscountWeightedIntegral
import Theorems.hex_e2.hex_71.Thm_Kyprianou_Ch06_WorkerC1_normalisedRenewalDiscountExpectation
import Theorems.hex_29.hex_d4.Thm_Kyprianou_Ch06_WorkerC1_greedyEpochsAreMaximumContacts
import Theorems.hex_de.hex_79.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshDiscountGeometricBound
import Theorems.hex_fb.hex_16.Thm_Kyprianou_Ch06_WorkerC1_discountedMeshMeasurableIntegrable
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


open Set ProbabilityTheory
open scoped Topology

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
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hd : ∀ n, 0 < d n) (hc : ∀ n, 0 < c n)
    (hclim : Tendsto c atTop (nhds 0))
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal)
    (H : Nat → Nat → (NNReal → Real) → WithTop NNReal)
    (hHm : ∀ n i, Measurable (H n i))
    (hRawT : ∀ᵐ w ∂P, ∀ n i, H n i (fun t => X t w) = T n i w)
    (hRestart : ∀ (tau : Omega → WithTop NNReal), IsStopTime F tau →
        (∀ᵐ w ∂P, tau w ≠ ⊤ → (tau w).untopD 0 ∈ MaximumContactTimes X w) →
        ∀ᵐ w ∂P, tau w ≠ ⊤ →
          let Y := fun u => X ((tau w).untopD 0+u) w-X ((tau w).untopD 0) w
          let y := fun n i => tau w + H n i Y
          (∀ n, y n 0 = tau w) ∧
          ∀ n i, y n (i+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | y n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
              r ∈ MaximumContactTimes X w})) :
    let D (n i : Nat) (w : Omega) : Real :=
      if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))
    ∀ n, (∫ w, (c n : Real) * ∑' i, D n i w ∂P) = 1 := by
  let f (s : WithTop NNReal) : Real :=
    if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))
  obtain ⟨hfm,hfa,hfb,hf0,hftop,hfmul⟩ := WorkerC1.extendedExponentialDiscountAlgebra
  change f ⊤ = 0 at hftop
  change f 0 = 1 at hf0
  change ∀ a b, f (a+b) = f a*f b at hfmul
  let D (n i : Nat) (w : Omega) := f (T n i w)
  let F' : Filtration NNReal (inferInstance : MeasurableSpace Omega) := ⟨F,hF.1.1,hF.1.2⟩
  have hstep (n i : Nat) (w : Omega) : T n i w+(d n : WithTop NNReal) ≤ T n (i+1) w := by
    rw [hRec]
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact hr.1.le
  have hatt := WorkerC1.greedyEpochsAreMaximumContacts P F X hX hF hComplete d T hT0 hRec
  have hDm (n i : Nat) : Measurable (D n i) :=
    (show Measurable f from hfm).comp ((show IsStoppingTime F' (T n i) from hStop n i).measurable.mono
      (show IsStoppingTime F' (T n i) from hStop n i).measurableSpace_le le_rfl)
  have hDb (n : Nat) (w : Omega) := WorkerC1.delayedMeshDiscountGeometricBound
    (fun i => T n i w) (d n) (hd n) (fun i => hstep n i w)
  have hN (n : Nat) : (c n : Real) = 1 - ∫ w, D n 1 w ∂P := by
    have h := WorkerC1.discountedMeshMeasurableIntegrable P F hF.1 (d n) (c n) (hd n) (T n) (hStop n)
      (fun i w => hstep n i w)
    have hInt : Integrable (D n 1) P := by
      apply (integrable_const (1 : Real)).mono' (hDm n 1).aestronglyMeasurable
      filter_upwards with w
      rw [Real.norm_eq_abs,abs_of_nonneg (hfb (T n 1 w)).1]
      exact (hfb (T n 1 w)).2
    have hle : (∫ w, D n 1 w ∂P) ≤ 1 := by
      calc
        _ ≤ ∫ _w : Omega, (1:Real) ∂P := integral_mono hInt (integrable_const _) (fun w => (hfb (T n 1 w)).2)
        _ = 1 := by simp
    have he := congrArg (fun x : NNReal => (x : Real)) (hNorm n)
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hle)] at he
    exact he
  dsimp only
  intro n
  change (∫ w, (c n : Real) * ∑' i, D n i w ∂P) = 1
  apply WorkerC1.normalisedRenewalDiscountExpectation P (D n) (c n)
    (Real.exp (-(d n : Real))) (by exact_mod_cast hc n)
    ⟨Real.exp_nonneg _,Real.exp_lt_one_iff.mpr (by exact_mod_cast neg_lt_zero.mpr (hd n))⟩
    (hDm n) (fun i w => (hDb n w).1 i) (fun w => by change f (T n 0 w) = 1; rw [hT0]; exact hf0)
    (hN n)
  intro i
  let tau := T n i
  let t (w : Omega) := (tau w).untopD 0
  let Y (w : Omega) (u : NNReal) := X (t w+u) w-X (t w) w
  let g (z : NNReal → Real) := f (H n 1 z)
  have hg : Measurable g := (show Measurable f from hfm).comp (hHm n 1)
  have hTau : IsStoppingTime F' tau := hStop n i
  have ht (w : Omega) (hw : tau w ≠ ⊤) : tau w = (t w : WithTop NNReal) := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hw
    change tau w = (((tau w).untopD 0 : NNReal) : WithTop NNReal)
    rw [← hu,WithTop.untopD_coe]
  have hW := WorkerC1.stoppedDiscountWeightedIntegral P F' X hX hIndependentOfPast tau hTau t ht
    Set.univ (fun s => by rw [univ_inter]; exact hTau s) MeasurableSet.univ f g hfm hg hftop
  simp only [Measure.restrict_univ] at hW
  have hW' : (∫ w, f (tau w)*g (Y w) ∂P) = (∫ w, D n i w ∂P) *
      (∫ w, g (fun u => X u w) ∂P) := hW
  have hG : (fun w => g (fun u => X u w)) =ᵐ[P] D n 1 := by
    filter_upwards [hRawT] with w hw
    change f (H n 1 (fun u => X u w)) = f (T n 1 w)
    rw [hw]
  have hE := hRestart tau (hStop n i) (hatt.mono fun w hw => hw n i)
  have he : D n (i+1) =ᵐ[P] fun w => f (tau w)*g (Y w) := by
    filter_upwards [hE] with w hw
    by_cases hf : tau w = ⊤
    · have htop : T n (i+1) w = ⊤ := by
        have hh := hstep n i w
        change tau w + (d n : WithTop NNReal) ≤ _ at hh
        rw [hf,top_add] at hh
        exact top_le_iff.mp hh
      change f (T n (i+1) w) = f (tau w)*g (Y w)
      rw [htop,hf,hftop,zero_mul]
    · have hz := (hw hf).2 n 0
      rw [(hw hf).1 n] at hz
      have heq : T n (i+1) w = tau w+H n 1 (Y w) := (hRec n i w).trans hz.symm
      change f (T n (i+1) w) = f (tau w)*f (H n 1 (Y w))
      rw [heq]
      exact hfmul _ _
  rw [integral_congr_ae he,hW',integral_congr_ae hG]
