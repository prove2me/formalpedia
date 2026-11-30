-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.mrel_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:49:25.300791+00:00
-- url     : https://prove2.me/submissions/7d46955e-f856-4578-9a69-d3f8817f14c4

import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
import Definitions.hex_3b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MrelConjTranspose
import Theorems.hex_e0.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBH_rel_zero
import Theorems.hex_0e.hex_f3.Thm_Formalism_FourierDecayAlt_P_PBH_rel_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {T : V →ₗ[ℂ] V'}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution : MRel T (1 : Matrix (Fin 2) (Fin 2) (Pr V)) 1 := by
  intro a b
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact rel_one
  · exact rel_zero
end Formalism.FourierDecayAlt.P.PBH
