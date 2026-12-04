-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.HC.isClosed_sLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:50:13.700764+00:00
-- url     : https://prove2.me/submissions/a806d6f1-4e77-42ae-8ee3-afd16ae911b5

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_5a.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UpMatZero
import Definitions.hex_ed.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SigmaFiniteOfFcG
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_f8.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IsClosedSLoc
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_ca.hex_71.Thm_Formalism_REAL_uJEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Topology
open scoped ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.HC
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
variable {n r : ℕ}
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.HC
theorem _root_.solution (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) : IsClosed (SLoc ε e z) := by
  have hc : Continuous (fun g : Formalism.REAL.UJ ε => uMat g) := (Formalism.REAL.uJEmb n ε).1.continuous
  have hcl : ∀ (W : Submodule ℂ (Fin n → ℂ)) (v : Fin n → ℂ),
      IsClosed {g : Formalism.REAL.UJ ε | (uMat g - 1) *ᵥ v ∈ W} := by
    intro W v
    have h1 : Continuous fun g : Formalism.REAL.UJ ε => (uMat g - 1) *ᵥ v :=
      Continuous.matrix_mulVec (hc.sub continuous_const) continuous_const
    exact IsClosed.preimage h1 (Submodule.closed_of_finiteDimensional W)
  have hset : SLoc ε e z = (⋂ a : Fin r, {g : Formalism.REAL.UJ ε | (uMat g - 1) *ᵥ e a ∈ spanLt e a.1}) ∩
      {g | (uMat g - 1) *ᵥ z ∈ spanLt e r} := by
    ext g
    constructor
    · intro hg
      obtain ⟨h1, h2⟩ := hg
      exact ⟨Set.mem_iInter.2 h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Set.mem_iInter.1 h1, h2⟩
  rw [hset]
  exact (isClosed_iInter fun a => hcl _ _).inter (hcl _ _)
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.HC
