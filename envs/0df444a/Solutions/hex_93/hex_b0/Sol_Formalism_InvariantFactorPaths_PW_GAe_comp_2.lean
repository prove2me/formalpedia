-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.PW.GAe_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:33:53.585838+00:00
-- url     : https://prove2.me/submissions/13952af3-0635-48aa-85bc-2b206b844abd

import Definitions.hex_33.hex_1e.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_HasLatBasis
import Definitions.hex_e1.hex_b9.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_WeightCompApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW
open Formalism.GM.M Formalism.GM.DimensionMonotonicity MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {N r n : ℕ}
theorem solution (LL : Letters N) (j : ℕ) (e : Fin n ↪o Fin r) (μ : Fin n → ℤ) :
    (GAe p LL j e).comp μ = weightedHomogeneousComponent (fun x => (wv LL j x) ∘ e) μ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
