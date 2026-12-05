-- Prove2me | solution 1 for GlobalTheory.TermCoset.trG_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:45:50.823342+00:00
-- url     : https://prove2.me/submissions/4bb2dbf2-9175-4465-892f-8ff85754e84d

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_84.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointTermAndLiftSameRealDoubleCoset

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
open Formalism.L2.SG.TermOp Formalism.L2.SG.Pf.FinXP
theorem solution {n m : ℕ} {ε : Fin n → Bool} (Q : Matrix (Fin n) (Fin m) ℂ) (Qi : Matrix (Fin m) (Fin n) ℂ)
    (h1 : Qi * Q = 1) (hQ : Q * Qi = 1) (a : Formalism.REAL.UJ ε) :
    Formalism.L2.SG.RealObj.trG Q Qi a⁻¹ = (Formalism.L2.SG.RealObj.trG Q Qi a)⁻¹ := by
  show Qi * uMat a⁻¹ * Q = (Qi * uMat a * Q)⁻¹
  symm
  apply Matrix.inv_eq_right_inv
  have hm : uMat a * uMat a⁻¹ = 1 := by
    show ((a : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
      (((a⁻¹ : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [Subgroup.coe_inv, Units.mul_inv]
  calc Qi * uMat a * Q * (Qi * uMat a⁻¹ * Q) = Qi * uMat a * (Q * Qi) * uMat a⁻¹ * Q := by
        simp only [Matrix.mul_assoc]
    _ = Qi * Q := by rw [hQ, Matrix.mul_one, Matrix.mul_assoc Qi (uMat a), hm, Matrix.mul_one]
    _ = 1 := h1
