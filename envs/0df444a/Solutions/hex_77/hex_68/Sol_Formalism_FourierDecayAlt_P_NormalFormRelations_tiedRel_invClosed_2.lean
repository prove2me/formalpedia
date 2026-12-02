-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.tiedRel_invClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:51.252162+00:00
-- url     : https://prove2.me/submissions/d0681702-67ac-4e40-b2bb-d1f864607b5a

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Theorems.hex_0d.hex_23.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_tiedOp_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable {P : M.Par} {V : Type} [AddCommGroup V] [Module ℂ V] (τ : V →ₗ[ℂ] (M.Ty P → MA.SmQ P.r P.TT))
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution : (intertwiningRelation τ).InvClosed := fun a a' b b' h h1 h2 h3 h4 =>
  ⟨tiedOp_inv τ h.1 h1 h4, tiedOp_inv τ h.2 (by rw [← star_mul, h2, star_one]) (by rw [← star_mul, h3, star_one])⟩
end Formalism.FourierDecayAlt.P.NormalFormRelations
