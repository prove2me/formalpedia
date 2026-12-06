-- Prove2me | solution 2 for GlobalTheory.TermCoset.qi_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:10:12.693576+00:00
-- url     : https://prove2.me/submissions/a85bb7df-9d1d-49a5-92c3-9c56a8ca814d

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_84.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointTermAndLiftSameRealDoubleCoset
import Theorems.hex_94.hex_f1.Thm_GlobalTheory_TermCoset_q_e
import Theorems.hex_6b.hex_d1.Thm_Formalism_L2_SG_Pf_Choice_frS_ne
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermCoset
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace GlobalTheory.TermCoset
theorem _root_.solution (C : Choice X θ) (τ : D.what₂.Tau) (b : Fin D.R.rS) :
    C.Qi τ *ᵥ rv X.B.I (vOf X τ) (X.eR b) = (frS D ^ (D.R.rS - (b : ℕ)))⁻¹ • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS b) := by
  have h1 := (C.isT τ).1
  have hc : (frS D ^ (D.R.rS - (b : ℕ))) ≠ 0 := pow_ne_zero _ (Formalism.L2.SG.Pf.Choice.frS_ne D)
  have h2 : C.Qi τ *ᵥ (C.Q τ *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS b)) =
      Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS b) := by
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [q_e C τ b, Matrix.mulVec_smul] at h2
  rw [← h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
end GlobalTheory.TermCoset
