-- Prove2me | solution 1 for GlobalTheory.QuotExist.isClosed_stSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:24:21.307634+00:00
-- url     : https://prove2.me/submissions/ea74b319-d491-4fec-b7de-17e643f68cee

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_c9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsQuotientMeasureUnipotentStabilisers
import Theorems.hex_2d.hex_94.Thm_GlobalTheory_QuotExist_isClosed_nLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QuotExist
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n r : ℕ} (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ)
variable {ε e z}
variable (ε e z)
variable (z' : Fin n → ℂ) (γ : Formalism.REAL.UJ ε)
namespace GlobalTheory.QuotExist
theorem _root_.solution : IsClosed (stSub ε e z z' γ : Set (Formalism.REAL.UJ ε)) := by
  have h1 : (stSub ε e z z' γ : Set (Formalism.REAL.UJ ε)) =
      NLoc ε e z ∩ (fun y => γ⁻¹ * y * γ) ⁻¹' NLoc ε e z' := rfl
  have h2 : Continuous (fun y : Formalism.REAL.UJ ε => γ⁻¹ * y * γ) :=
    (continuous_mul_right γ).comp (continuous_mul_left γ⁻¹)
  rw [h1]
  exact (isClosed_nLoc ε e z).inter ((isClosed_nLoc ε e z').preimage h2)
end GlobalTheory.QuotExist
