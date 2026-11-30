-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.exists_fderiv_chi_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:56:15.720695+00:00
-- url     : https://prove2.me/submissions/49499019-7b74-4e65-964c-3b50622ea245

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix MeasureTheory Filter
open scoped ComplexConjugate ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem _root_.solution : ∃ C : ℝ, ∀ w, ‖fderiv ℝ chi w‖ ≤ C  := by
  have hs : ContDiff ℝ 1 Formalism.FourierDecayAlt.P5.HerB.chi :=
    Complex.ofRealCLM.contDiff.comp (Formalism.FourierDecayAlt.P5.HerB.bump0.contDiff (n := 1))
  have hc : HasCompactSupport Formalism.FourierDecayAlt.P5.HerB.chi :=
    Formalism.FourierDecayAlt.P5.HerB.bump0.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  exact (hs.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hc.fderiv ℝ)

