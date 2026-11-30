-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.tiedOp_neg_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:54:13.429834+00:00
-- url     : https://prove2.me/submissions/eeed26a0-f24f-4b25-bbee-476eab3f6042

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Theorems.hex_d9.hex_d2.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_act_sc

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
variable {τ}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {X : Module.End ℂ V} {w w' : (MA.DQ P).Pr} (h : IsIntertwinedEndomorphism τ X (MA.sc P (MA.DQ P) w))
    (hw : w'.1 = -w.1) : IsIntertwinedEndomorphism τ (-X) (MA.sc P (MA.DQ P) w') := fun Φ => by
  rw [LinearMap.neg_apply, map_neg, h, act_sc, act_sc, hw]
  rfl
end Formalism.FourierDecayAlt.P.NormalFormRelations
