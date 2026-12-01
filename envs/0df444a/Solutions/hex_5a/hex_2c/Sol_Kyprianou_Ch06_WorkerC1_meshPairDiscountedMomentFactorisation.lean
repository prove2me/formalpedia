-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshPairDiscountedMomentFactorisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T22:20:51.468543+00:00
-- url     : https://prove2.me/submissions/e2dc5742-1507-4299-82ae-baa888d1e84b

import Mathlib
import Theorems.hex_83.hex_d5.Thm_Kyprianou_Ch06_WorkerC1_stoppedDiscountWeightedIntegral
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_29.hex_d4.Thm_Kyprianou_Ch06_WorkerC1_greedyEpochsAreMaximumContacts
import Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set ProbabilityTheory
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
      (B : Set Omega), (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧ ∀ i : Fin k,
        X (s + times i) omega - X s omega ∈ A i} =
      P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (n i k : Nat) :
    let D (j : Nat) (w : Omega) : Real :=
      if T n j w = ⊤ then 0 else Real.exp (-(((T n j w).untopD 0 : NNReal) : Real))
    (∫ w, D i w * D (i+k) w ∂P) =
      (∫ w, (D i w)^2 ∂P) * (∫ w, D k w ∂P) := by
  let f (s : WithTop NNReal) : Real :=
    if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))
  let D (j : Nat) (w : Omega) : Real :=
    if T n j w = ⊤ then 0 else Real.exp (-(((T n j w).untopD 0 : NNReal) : Real))
  let F' : Filtration NNReal (inferInstance : MeasurableSpace Omega) :=
    ⟨F,hF.1.1,hF.1.2⟩
  obtain ⟨H,hHm,hRawT,hRestart⟩ :=
    WorkerC1.commonRawGreedyMeshRestart P F X hX hF hComplete hAdapted
      hIndependentOfPast d T hT0 hRec
  have hatt := WorkerC1.greedyEpochsAreMaximumContacts
    P F X hX hF hComplete d T hT0 hRec
  let tau := T n i
  let t (w : Omega) := (tau w).untopD 0
  let Y (w : Omega) (u : NNReal) := X (t w+u) w-X (t w) w
  have hTau : IsStoppingTime F' tau := hStop n i
  have ht (w : Omega) (hw : tau w ≠ ⊤) :
      tau w = (t w : WithTop NNReal) := by
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hw
    change tau w = (((tau w).untopD 0 : NNReal) : WithTop NNReal)
    rw [← hv,WithTop.untopD_coe]
  let a (s : WithTop NNReal) := f s * f s
  let g (z : NNReal → Real) := f (H n k z)
  obtain ⟨hf,hfa,hfb,hf0,hftop,hfmul⟩ :=
    WorkerC1.extendedExponentialDiscountAlgebra
  have hfm : Measurable a := hf.mul hf
  have hg : Measurable g := hf.comp (hHm n k)
  have haTop : a ⊤ = 0 := by simp [a,f,hftop]
  have hW := WorkerC1.stoppedDiscountWeightedIntegral
    P F' X hX hIndependentOfPast tau hTau t ht Set.univ
    (fun s => by rw [univ_inter]; exact hTau s) MeasurableSet.univ
    a g hfm hg haTop
  have hRestartContact :
      ∀ᵐ w ∂P, tau w ≠ ⊤ → (tau w).untopD 0 ∈ MaximumContactTimes X w :=
    hatt.mono fun w hw => hw n i
  have hR := hRestart tau hTau hRestartContact
  have hstep (j : Nat) (w : Omega) :
      T n (i+j) w + (d n : WithTop NNReal) ≤ T n (i+j+1) w := by
    rw [hRec]; apply le_sInf; rintro _ ⟨r,hr,rfl⟩; exact hr.1.le
  have hPath : ∀ᵐ w ∂P, D i w * D (i+k) w =
      a (tau w) * g (Y w) := by
    filter_upwards [hR,hRawT] with w hw hraw
    by_cases htop : tau w = ⊤
    · have htop' : T n (i+k) w = ⊤ := by
        have hs (j : Nat) : T n (i+j) w = ⊤ := by
          induction j with
          | zero => simpa [tau] using htop
          | succ j ih =>
              have hle := hstep j w
              rw [ih,top_add] at hle
              exact top_le_iff.mp hle
        exact hs k
      have htopi : T n i w = ⊤ := htop
      have hDi : D i w = 0 := by simp [D,htopi]
      have hDik : D (i+k) w = 0 := by simp [D,htop']
      have ha0 : a (tau w) = 0 := by simp [a,f,tau,htopi]
      rw [hDi,hDik,ha0]
      simp
    · have hseq (j : Nat) :
          tau w + H n j (Y w) = T n (i+j) w := by
        induction j with
        | zero => simpa [Nat.add_zero] using (hw htop).1 n
        | succ j ih =>
            have hnext := (hw htop).2 n j
            dsimp only at hnext
            rw [ih] at hnext
            have hrec := hRec n (i+j) w
            exact hnext.trans hrec.symm
      have hsum := hseq k
      have hti : T n i w = tau w := rfl
      have hdis : f (tau w + H n k (Y w)) =
          f (tau w) * f (H n k (Y w)) := hfmul _ _
      change f (T n i w) * f (T n (i+k) w) =
        (f (tau w) * f (tau w)) * f (H n k (Y w))
      rw [hti, ← hsum, hdis]
      ring
  have hFresh : (∫ w, g (fun u => X u w) ∂P) = ∫ w, D k w ∂P := by
    apply integral_congr_ae
    filter_upwards [hRawT] with w hw
    change f (H n k (fun u => X u w)) = f (T n k w)
    rw [hw n k]
  simp only [Measure.restrict_univ] at hW
  have hL : (∫ w, D i w * D (i+k) w ∂P) =
      ∫ w, a (tau w) * g (Y w) ∂P := integral_congr_ae hPath
  have hA : (∫ w, a (tau w) ∂P) = ∫ w, (D i w)^2 ∂P := by
    apply integral_congr_ae
    filter_upwards with w
    simp only [a,tau,D,f]
    ring
  dsimp only
  rw [hL,hW,hA,hFresh]
