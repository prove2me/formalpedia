-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteVariationJointExponentUnwrapV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:03:03.887946+00:00
-- url     : https://prove2.me/submissions/e76dfcc8-fae4-4e3d-8fa2-d18de3e9ac5e

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution (M N : Measure (NNReal × Real))
    (hM : Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) M)
    (hN : Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) N)
    (heq : ∀ v t : Real,
      Complex.exp (∫ z, Complex.exp (Complex.I *
        (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂M) =
      Complex.exp (∫ z, Complex.exp (Complex.I *
        (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂N)) :
    ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I *
        (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂M) =
      (∫ z, Complex.exp (Complex.I *
        (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂N) := by
  intro v t
  let c (s : Real) := max 0 (min 1 s)
  let F (s : Real) (z : NNReal × Real) :=
    Complex.exp (Complex.I * (↑(c s * v * (z.1 : Real) + c s * t * z.2) : Complex)) - 1
  let B (z : NNReal × Real) := (2 * (1 + |v| + |t|)) *
    min 1 ((z.1 : Real) + |z.2|)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hc0 (s : Real) : 0 ≤ c s := le_max_left _ _
  have hc1 (s : Real) : c s ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hFbound (s : Real) (z : NNReal × Real) : ‖F s z‖ ≤ B z := by
    let a := c s * v * (z.1 : Real) + c s * t * z.2
    let r := (z.1 : Real) + |z.2|
    let K := 1 + |v| + |t|
    have hr : 0 ≤ r := add_nonneg z.1.2 (abs_nonneg _)
    have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg v, abs_nonneg t]
    have hA : |a| ≤ K * r := by
      dsimp [a]
      calc
        _ ≤ |c s * v * (z.1 : Real)| + |c s * t * z.2| := abs_add_le _ _
        _ = c s * |v| * (z.1 : Real) + c s * |t| * |z.2| := by
          simp only [abs_mul, abs_of_nonneg (hc0 s),
            abs_of_nonneg (show 0 ≤ (z.1 : Real) from z.1.2)]
        _ ≤ |v| * (z.1 : Real) + |t| * |z.2| := by
          have hv := mul_le_mul_of_nonneg_right (hc1 s) (abs_nonneg v)
          have ht := mul_le_mul_of_nonneg_right (hc1 s) (abs_nonneg t)
          simp only [one_mul] at hv ht
          exact add_le_add (mul_le_mul_of_nonneg_right hv z.1.2)
            (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
        _ ≤ K * r := by
          have hv : |v| ≤ K := by dsimp [K]; linarith [abs_nonneg t]
          have ht : |t| ≤ K := by dsimp [K]; linarith [abs_nonneg v]
          calc
            _ ≤ K * (z.1 : Real) + K * |z.2| :=
              add_le_add (mul_le_mul_of_nonneg_right hv z.1.2)
                (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
            _ = K * r := by dsimp [r]; ring

    have hn : ‖Complex.I * (a : Complex)‖ = |a| := by simp [norm_mul, Real.norm_eq_abs]
    have htwo : ‖F s z‖ ≤ 2 := by
      change ‖Complex.exp (Complex.I * (a : Complex)) - 1‖ ≤ 2
      calc
        _ ≤ ‖Complex.exp (Complex.I * (a : Complex))‖ + ‖(1 : Complex)‖ :=
          norm_sub_le _ _
        _ = 2 := by simp [Complex.norm_exp, Complex.mul_re]; norm_num
    have hlin : ‖F s z‖ ≤ 2 * |a| := by
      by_cases h : |a| ≤ 1
      · change ‖Complex.exp (Complex.I * (a : Complex)) - 1‖ ≤ 2 * |a|
        have hh := Complex.norm_exp_sub_one_le (show ‖Complex.I * (a : Complex)‖ ≤ 1 by rwa [hn])
        rwa [hn] at hh
      · linarith
    change ‖F s z‖ ≤ (2*K)*min 1 r
    by_cases h : r ≤ 1
    · rw [min_eq_right h]
      linarith [hlin, hA]
    · rw [min_eq_left (le_of_not_ge h)]
      linarith
  have hcont (m : Measure (NNReal × Real))
      (hm : Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) m) :
      Continuous (fun s : Real => ∫ z, F s z ∂m) := by
    apply continuous_of_dominated (bound := B)
    · intro s
      exact (show Measurable (F s) by unfold F; fun_prop).aestronglyMeasurable
    · intro s
      exact Eventually.of_forall (hFbound s)
    · exact hm.const_mul _
    · exact Eventually.of_forall fun z => by unfold F; fun_prop
  let f : C(Real,Complex) := ⟨fun s => ∫ z, F s z ∂M, hcont M hM⟩
  let g : C(Real,Complex) := ⟨fun s => ∫ z, F s z ∂N, hcont N hN⟩
  have hf0 : f 0 = 0 := by simp [f,F,c]
  have hg0 : g 0 = 0 := by simp [g,F,c]
  have hfg (s : Real) : Complex.exp (f s) = Complex.exp (g s) := heq (c s*v) (c s*t)
  let q : C(Real,Complex) := ⟨fun s => Complex.exp (f s),
    Complex.continuous_exp.comp f.continuous⟩
  obtain ⟨u,hu,hu_unique⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (A := Real) q (a₀ := 0) (e₀ := 0) (by change _ = Complex.exp (f 0); rw [hf0])
    (fun s => by simpa [q] using Complex.exp_ne_zero (f s))
  have hfu : f = u := hu_unique f ⟨hf0,rfl⟩
  have hgu : g = u := hu_unique g ⟨hg0,funext fun s => (hfg s).symm⟩
  have h1 := congrArg (fun h : C(Real,Complex) => h 1) (hfu.trans hgu.symm)
  simpa [f,g,F,c] using h1
