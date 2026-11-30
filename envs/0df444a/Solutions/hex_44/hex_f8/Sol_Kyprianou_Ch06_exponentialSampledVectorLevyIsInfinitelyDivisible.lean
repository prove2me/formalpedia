-- Prove2me | solution 1 for Kyprianou.Ch06.exponentialSampledVectorLevyIsInfinitelyDivisible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:36:28.247105+00:00
-- url     : https://prove2.me/submissions/780bc2f4-4322-4ab7-9a06-83b9c368ea2e

import Theorems.hex_d7.hex_bb.Thm_Kyprianou_Ch01_frullani_complex
import Theorems.hex_6c.hex_62.Thm_Kyprianou_Ch06_vectorExponentialClockRationalTransform
import Theorems.hex_7c.hex_b4.Thm_Kyprianou_Ch06_vectorExponentialClockConvolutionRoots
import Definitions.hex_b8.hex_3b.Def_Kyprianou_Ch06_VectorLevyProcess
import Definitions.hex_85.hex_3c.Def_Kyprianou_Ch06_TimePositionCharFun
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (d : Nat) (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → (Fin d → Real))
    (e : Omega → NNReal) (p : Real)
    (psi : (Fin d → Real) → Complex)
    (hp : 0 < p)
    (hX : IsVectorLevyProcess d P X)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent :
      ∀ (k : Nat) (times : Fin k → NNReal)
        (A : Fin k → Set (Fin d → Real)) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | e omega ∈ B ∧
          (∀ i : Fin k, X (times i) omega ∈ A i)} =
          P {omega | e omega ∈ B} *
          P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Fin d → Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(∑ i : Fin d, theta i * X t omega i) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hJointMeas : Measurable
      (fun omega => (e omega, X (e omega) omega))) :
    let mu : Measure (NNReal × (Fin d → Real)) :=
      Measure.map (fun omega => (e omega, X (e omega) omega)) P
    (∀ n : Nat, 0 < n →
      ∃ nu : Measure (NNReal × (Fin d → Real)),
        IsProbabilityMeasure nu ∧
        ∀ (vartheta : Real) (theta : Fin d → Real),
          TimePositionCharFun d mu vartheta theta =
            (TimePositionCharFun d nu vartheta theta) ^ n) ∧
    (∀ (vartheta : Real) (theta : Fin d → Real),
      TimePositionCharFun d mu vartheta theta =
        Complex.exp (-
          (∫ t in Set.Ioi (0 : Real),
            (Complex.exp (-(↑(p * t) : Complex)) /
               (↑t : Complex)) *
            (1 - ∫ omega,
              Complex.exp (Complex.I *
                (↑(vartheta * t +
                  ∑ i : Fin d, theta i *
                    X t.toNNReal omega i) : Complex)) ∂P) ∂volume)) ∧
      TimePositionCharFun d mu vartheta theta =
        (↑p : Complex) /
          ((↑p : Complex) -
            Complex.I * (↑vartheta : Complex) + psi theta)) := by
  dsimp only
  have hr := Kyprianou.Ch06.vectorExponentialClockRationalTransform
    d P X e p psi hp hX hExp hExpIndependent hPsi hJointMeas
  have hi := Kyprianou.Ch06.vectorExponentialClockConvolutionRoots
    d P X e p psi hp hX hExp hExpIndependent hPsi hJointMeas
  refine ⟨hi, ?_⟩
  intro vartheta theta
  refine ⟨?_, hr vartheta theta⟩
  rw [hr vartheta theta]
  symm
  have hnorm (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hnonneg : 0 ≤ (psi theta).re := by
    have h := norm_integral_le_integral_norm (μ := P)
      (fun w => Complex.exp (Complex.I *
        (↑(∑ i : Fin d, theta i * X 1 w i) : ℂ)))
    simp_rw [hnorm] at h
    rw [hPsi 1 theta, Complex.norm_exp] at h
    simpa [Complex.mul_re] using h
  let z : ℂ := Complex.I * (vartheta : ℂ) - psi theta
  have hz : z.re ≤ 0 := by
    simpa [z, Complex.sub_re, Complex.mul_re, Complex.mul_im] using hnonneg
  have hm (t : ℝ) (ht : 0 < t) :
      (∫ w, Complex.exp (Complex.I *
        (↑(vartheta * t + ∑ i : Fin d, theta i * X t.toNNReal w i) : ℂ)) ∂P)
        = Complex.exp (z * (t : ℂ)) := by
    calc
      _ = ∫ w, Complex.exp (Complex.I * (↑(vartheta * t) : ℂ)) *
          Complex.exp (Complex.I *
            (↑(∑ i : Fin d, theta i * X t.toNNReal w i) : ℂ)) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with w
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      _ = _ := by
        rw [integral_const_mul, hPsi, Real.coe_toNNReal _ ht.le, ← Complex.exp_add]
        congr 1
        push_cast
        dsimp [z]
        ring
  have hF := (Kyprianou.Ch01.frullani_complex p 1 z hp zero_lt_one hz).2
  have heq :
      (∫ t in Ioi (0 : ℝ),
        (Complex.exp (-(↑(p * t) : ℂ)) / (↑t : ℂ)) *
        (1 - ∫ w, Complex.exp (Complex.I *
          (↑(vartheta * t + ∑ i : Fin d, theta i * X t.toNNReal w i) : ℂ)) ∂P)
        ∂volume) =
      (∫ t in Ioi (0 : ℝ),
        (1 - Complex.exp (z * (t : ℂ))) *
        (((1 : ℝ) : ℂ) * Complex.exp (-(p : ℂ) * (t : ℂ)) / (t : ℂ))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [hm t ht]
    push_cast
    rw [show -((p : ℂ) * (t : ℂ)) = -(p : ℂ) * (t : ℂ) by ring]
    ring
  have hqpos : 0 < (1 - z / (p : ℂ)).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
    have hdiv : z.re / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hp.le
    linarith
  have hqne : 1 - z / (p : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.zero_re] at hre
    linarith
  rw [heq, ← hF]
  simp only [Complex.ofReal_one, neg_one_mul, Complex.exp_neg, Complex.exp_log hqne]
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have hd : (p : ℂ) - z ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith
  calc
    _ = (p : ℂ) / ((p : ℂ) - z) := by
      field_simp
    _ = _ := by
      congr 1
      dsimp [z]
      ring
