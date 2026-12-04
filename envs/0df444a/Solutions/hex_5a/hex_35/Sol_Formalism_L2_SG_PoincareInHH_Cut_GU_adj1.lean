-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.adj1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:13:13.801285+00:00
-- url     : https://prove2.me/submissions/efac89d8-2954-46aa-b7a0-ba46791de9ef

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_ac.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
import Theorems.hex_ea.hex_d1.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_sub_right
import Theorems.hex_71.hex_6f.Thm_Formalism_L2_SG_PoincareInHH_Cut_fmat_mul_inv
import Theorems.hex_45.hex_fe.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_fmat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution (κ : X.B.I.Gf) (a b : VA X.B.I) :
    hA X.B.I a ((X.B.I.fmat κ - 1) *ᵥ b) = hA X.B.I ((X.B.I.fmat κ⁻¹ - 1) *ᵥ a) b := by
  have h0 : hA X.B.I a (X.B.I.fmat κ *ᵥ b) = hA X.B.I (X.B.I.fmat κ⁻¹ *ᵥ a) b := by
    have := hA_fmat X κ (X.B.I.fmat κ⁻¹ *ᵥ a) b
    rwa [mulVec_mulVec, fmat_mul_inv, one_mulVec] at this
  rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, unitaryCongruence.hA_sub_right, hA_sub_left, h0]
end Formalism.L2.SG.PoincareInHH.Cut.GU
