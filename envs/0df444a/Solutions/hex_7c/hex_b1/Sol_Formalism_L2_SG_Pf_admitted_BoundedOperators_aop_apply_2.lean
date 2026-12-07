-- Prove2me | solution 2 for Formalism.L2.SG.Pf.admitted.BoundedOperators.aop_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:38.150181+00:00
-- url     : https://prove2.me/submissions/77e45126-6a30-4449-9939-fe51e05023de

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_bd.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_ImInnerSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ComplexConjugate
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted Formalism.L2.SG.Pf.admitted.BoundedOperators
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem solution (D : Submodule ℂ H) (T : H → H) (hadd : ∀ u ∈ D, ∀ v ∈ D, T (u + v) = T u + T v)
    (hsm : ∀ (c : ℂ), ∀ v ∈ D, T (c • v) = c • T v) (u : D) :
    aop D T hadd hsm u = T u + Complex.I • (u : H) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
