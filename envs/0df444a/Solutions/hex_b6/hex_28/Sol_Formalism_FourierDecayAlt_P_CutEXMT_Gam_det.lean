-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEXMT.Gam_det
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:02:23.828681+00:00
-- url     : https://prove2.me/submissions/4f909812-07d0-427b-bc84-eddbd4163ddb

import Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
import Definitions.hex_9b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTC
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}
variable {r : ℕ} {X : Type}
theorem _root_.solution (p : ((Fin r → Fin r → ℂ) × X) × (G.UT r → ℂ)) :
    (Matrix.of (Gam p).1).det = (Matrix.of p.1.1).det  := by
  have hW : (Wm (Matrix.of p.1.1)).BlockTriangular id := by
    intro i j hij
    have h1 : ¬ (i.val < j.val) := by have := Fin.lt_def.mp hij; simp at this; omega
    have h2 : i ≠ j := ne_of_gt hij
    simp only [Wm, Matrix.of_apply]
    rw [dif_neg h1, if_neg h2]
  have hU : (Formalism.FourierDecayAlt.G.upper p.2).BlockTriangular id := by
    intro i j hij
    have h1 : ¬ (i < j) := not_lt_of_gt hij
    have h2 : i ≠ j := ne_of_gt hij
    simp [Formalism.FourierDecayAlt.G.upper, Formalism.FourierDecayAlt.G.strictUpper, Matrix.one_apply, h1, h2]
  have hW1 : (Wm (Matrix.of p.1.1)).det = 1 := by
    rw [Matrix.det_of_upperTriangular hW]
    exact Finset.prod_eq_one (fun i _ => by simp [Wm])
  have hU1 : (Formalism.FourierDecayAlt.G.upper p.2).det = 1 := by
    rw [Matrix.det_of_upperTriangular hU]
    exact Finset.prod_eq_one (fun i _ => by simp [Formalism.FourierDecayAlt.G.upper, Formalism.FourierDecayAlt.G.strictUpper, Matrix.one_apply])
  simp only [Gam, Equiv.apply_symm_apply, Matrix.det_mul, hW1, hU1, mul_one]

