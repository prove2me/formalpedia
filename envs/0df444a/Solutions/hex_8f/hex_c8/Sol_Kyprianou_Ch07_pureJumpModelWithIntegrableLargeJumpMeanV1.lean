-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpModelWithIntegrableLargeJumpMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T15:45:06.178796+00:00
-- url     : https://prove2.me/submissions/e310db61-c400-4322-9d65-e4f3af9be4e8

import Mathlib
import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Theorems.hex_46.hex_db.Thm_Kyprianou_Ch02_prmFiniteCompensatedStronglyAdaptedIntegrableV1
import Theorems.hex_e5.hex_40.Thm_Kyprianou_Ch02_prmFiniteCompensatedConditionalExpectationV1
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Theorems.hex_57.hex_9b.Thm_Kyprianou_Ch01_levyTripletExponentSignBridge
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory ProbabilityTheory Set Filter Kyprianou Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

/-- A pure-jump Lévy law with an integrable large-jump component has
a concrete model and the specified mean at time one. -/
theorem solution (b : ℝ) (Pi : Measure ℝ)
    (hPi : ProbabilityTheory.IsLevyMeasure Pi)
    (hfirst : IntegrableOn (fun x : ℝ => x) {x : ℝ | 1 ≤ |x|} Pi) :
    ∃ (Omega : Type) (m : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := m
      ∃ (P : Measure Omega) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ X : NNReal → Omega → ℝ,
          IsRealLevyProcess P X ∧ IsLevyKhintchineTriplet P X b 0 Pi ∧
          Integrable (X 1) P ∧
          (∫ w, X 1 w ∂P) = b + ∫ x in {x : ℝ | 1 ≤ |x|}, x ∂Pi := by
  classical
  obtain ⟨hSF,Omega,m,P,hP,B,N,G,J,S,F,hG,hJ,hGL,hJL,hSL,hF,hSM,hSL2,hpath,hSC,hInd,hSum,hChar⟩ :=
    Kyprianou.levyItoDecompositionCorrected (-b) 0 Pi hPi
  letI : SigmaFinite Pi := hSF
  letI : MeasurableSpace Omega := m
  letI : IsProbabilityMeasure P := hP
  let A : Set ℝ := {x | 1 ≤ |x|}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  have hAfin : Pi A < ⊤ := by
    have hle : Pi A ≤ ∫⁻ x, ENNReal.ofReal (min 1 (x^2)) ∂Pi := by
      calc
        Pi A = ∫⁻ x in A, (1:ENNReal) ∂Pi := by simp
        _ = ∫⁻ x in A, ENNReal.ofReal (min 1 (x^2)) ∂Pi := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem hA] with x hx
          have hx' : 1 ≤ |x| := hx
          have hs : 1 ≤ x^2 := by nlinarith [sq_abs x]
          simp [min_eq_left hs]
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    exact hle.trans_lt hPi.2
  have hGc (t : NNReal) (w : Omega) : G t w = b * (t : ℝ) := by
    rw [hG]
    simp
  let C (t : NNReal) (w : Omega) :=
    (∫ z in (Ioc (0:ℝ) (t:ℝ) ×ˢ A), z.2 ∂(N.N w)) - (t:ℝ) * (∫ x in A,x ∂Pi)
  have hC := Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedIntegrableV1
    P Pi N A hA hAfin hfirst F hF
  have hCond := Kyprianou.Ch02.prmFiniteCompensatedConditionalExpectationV1
    P Pi N A hA hAfin hfirst F hF
  have hJC (t : NNReal) (w : Omega) : J t w = C t w + (t:ℝ) * (∫ x in A,x ∂Pi) := by
    rw [hJ]
    change (∫ z in (Ioc (0:ℝ) (t:ℝ) ×ˢ A), z.2 ∂(N.N w)) = _
    dsimp [C]
    ring
  have hCm (t : NNReal) : Measurable (C t) :=
    ((hC.1 t).mono (F.le t)).measurable
  have hSm (t : NNReal) : Measurable (S t) :=
    ((hSM.1 t).mono (F.le t)).measurable
  let X (t : NNReal) (w : Omega) := G t w + J t w + S t w
  have hXm (t : NNReal) : Measurable (X t) := by
    have hJm : Measurable (J t) := by
      convert (hCm t).add (measurable_const : Measurable (fun _ : Omega => (t:ℝ)*(∫ x in A,x ∂Pi))) using 1
      funext w
      exact hJC t w
    have hGm : Measurable (G t) := by
      convert (measurable_const : Measurable (fun _ : Omega => b*(t:ℝ))) using 1
      funext w
      exact hGc t w
    exact (hGm.add hJm).add (hSm t)
  have hX := Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource P X hSum hXm
  have htr : IsLevyKhintchineTriplet P X b 0 Pi := by
    refine ⟨hPi.1,hPi.2,?_,?_⟩
    · intro theta
      convert ProbabilityTheory.integrable_levyCompensatedIntegrand hPi theta using 1
      funext x
      unfold ProbabilityTheory.levyCompensatedIntegrand
      push_cast
      split_ifs <;> ring
    · intro t theta
      have hh := hChar t theta
      change charFun (P.map (X t)) theta = _ at hh
      rw [charFun_apply_real,integral_map (hXm t).aemeasurable (by fun_prop)] at hh
      have hfun : (fun w => Complex.exp ((theta:ℂ)*(X t w:ℂ)*Complex.I)) =
          fun w => Complex.exp (Complex.I * (↑(theta*X t w):ℂ)) := by
        funext w
        push_cast
        congr 1
        ring
      rw [hfun] at hh
      have he := Kyprianou.Ch01.levyTripletExponentSignBridge
        (⟨-(-b), (0:NNReal)^2, Pi, hPi⟩ : ProbabilityTheory.LevyKhintchineTriple) theta
      have hfun2 : (fun x => ProbabilityTheory.levyCompensatedIntegrand theta x) =
          fun x => Complex.exp (Complex.I * (↑(theta*x):ℂ)) - 1 -
            (if |x| < 1 then Complex.I * (↑(theta*x):ℂ) else 0) := by
        funext x
        unfold ProbabilityTheory.levyCompensatedIntegrand
        push_cast
        split_ifs <;> ring
      rw [hfun2] at he
      have he' := neg_eq_iff_eq_neg.mp he
      rw [he'] at hh
      convert hh using 2 <;> simp <;> try ring <;> simp
  have hCi : Integrable (C 1) P := hC.2 1
  have hJi : Integrable (J 1) P := by
    exact (hCi.add (integrable_const (((1:NNReal):ℝ) * (∫ x in A,x ∂Pi)))).congr
      (Eventually.of_forall (fun w => (hJC 1 w).symm))
  have hSi : Integrable (S 1) P := (hSL2 1).integrable (by norm_num)
  have hGi : Integrable (G 1) P := by
    convert (integrable_const (b*((1:NNReal):ℝ)) : Integrable (fun _ : Omega => _) P) using 1
    funext w
    exact hGc 1 w
  have hCmean : (∫ w, C 1 w ∂P) = 0 := by
    have hc : P[C 1 | F 0] =ᵐ[P] C 0 := hCond 0 1 zero_le_one
    rw [← integral_condExp (F.le 0),integral_congr_ae hc]
    have hzero : C 0 = fun _ => 0 := by
      funext w
      simp [C]
    rw [hzero,integral_zero]
  have hJmean : (∫ w, J 1 w ∂P) = ∫ x in A,x ∂Pi := by
    simp_rw [hJC]
    rw [integral_add hCi (integrable_const _),hCmean,integral_const]
    simp
  have hSmean : (∫ w, S 1 w ∂P) = 0 := by
    have hs := hSM.condExp_ae_eq (show (0:NNReal) ≤ 1 by simp)
    rw [← integral_condExp (F.le 0),integral_congr_ae hs,hSL.start_zero,integral_zero]
  refine ⟨Omega,m,P,hP,X,hX,htr,(hGi.add hJi).add hSi,?_⟩
  calc
    (∫ w, X 1 w ∂P) = (∫ w, G 1 w + J 1 w ∂P) + (∫ w, S 1 w ∂P) :=
      integral_add (hGi.add hJi) hSi
    _ = ((∫ w, G 1 w ∂P) + (∫ w, J 1 w ∂P)) + (∫ w, S 1 w ∂P) := by
      exact congrArg (fun a : ℝ => a + (∫ w, S 1 w ∂P)) (integral_add hGi hJi)
    _ = _ := by
      rw [hJmean,hSmean]
      simp_rw [hGc]
      simp [A]
