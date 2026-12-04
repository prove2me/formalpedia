-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ProductExactness.tvm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:55:57.699345+00:00
-- url     : https://prove2.me/submissions/b68ec3cf-3d4a-46fa-98a8-08c98b95960d

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_c2.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameWZeroExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n : ℕ} (ε : Fin n → Bool) {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
theorem _root_.solution (u : ι → Fin n → ℂ) (ξ : ι → ℂ) (v : Fin n → ℂ) :
    tvm ε u ξ *ᵥ v = v - ∑ b, (ξ b * hJ ε (u b) v) • u b := by
  show LinearMap.toMatrix' (tvmL ε u ξ) *ᵥ v = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl
end Formalism.L2.SG.RealObj.InfCut.ProductExactness
