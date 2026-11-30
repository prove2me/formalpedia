-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.hasFDerivAt_fsv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T16:45:20.791415+00:00
-- url     : https://prove2.me/submissions/48182d74-8fe6-441a-b92a-1202d3f2fc65

import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate ContDiff
open Filter Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution {m : ℕ} (t : ℂ) (l : Fin m) (c : Fin m → ℂ) :
    ∃ D : (Fin m → ℂ) →L[ℝ] ℂ, HasFDerivAt (fun c' : Fin m → ℂ => fsv t (c' l)) D c ∧
      D (Pi.single l 1) = (t - conj t) * fsv t (c l) ∧
      D (Pi.single l Complex.I) = Complex.I * (t + conj t) * fsv t (c l) := by
  classical
  let L : (Fin m → ℂ) →L[ℝ] ℂ := t • (ContinuousLinearMap.proj l : (Fin m → ℂ) →L[ℝ] ℂ) -
    (conj t) • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj l : (Fin m → ℂ) →L[ℝ] ℂ))
  have hL : ∀ c' : Fin m → ℂ, L c' = t * c' l - conj t * conj (c' l) := by
    intro c'
    simp [L]
  refine ⟨fsv t (c l) • L, ?_, ?_, ?_⟩
  · have h2 := (L.hasFDerivAt (x := c)).cexp
    have he : (fun c' : Fin m → ℂ => fsv t (c' l)) = fun c' => Complex.exp (L c') := by
      funext c'
      rw [hL]
      rfl
    have hc : Complex.exp (L c) = fsv t (c l) := by
      rw [hL]
      rfl
    rw [he, ← hc]
    exact h2
  · simp only [ContinuousLinearMap.smul_apply, hL, Pi.single_eq_same, map_one, smul_eq_mul]
    ring
  · simp only [ContinuousLinearMap.smul_apply, hL, Pi.single_eq_same, Complex.conj_I, smul_eq_mul]
    ring
end Formalism.FourierDecayAlt.P5
