-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.hsetU_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:24:06.279058+00:00
-- url     : https://prove2.me/submissions/6846f7ff-9cc5-4131-a69f-05f42f5487d7

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Theorems.hex_94.hex_5d.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_uMat_inv_mul__dfadc70623e4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.InfCut
theorem _root_.solution (u : D.what₂.Word) {h : X.B.I.Ginf} (hh : h ∈ HsetU X u) : h⁻¹ ∈ HsetU X u := by
  intro v x hx
  have hv := hh v x hx
  calc uMat (h⁻¹ v) *ᵥ rv X.B.I v x = uMat (h⁻¹ v) *ᵥ (uMat (h v) *ᵥ rv X.B.I v x) := by rw [hv]
    _ = rv X.B.I v x := by
      rw [Matrix.mulVec_mulVec, show uMat (h⁻¹ v) * uMat (h v) = 1 from uMat_inv_mul' (h v), Matrix.one_mulVec]
end Formalism.L2.SG.RealObj.InfCut
