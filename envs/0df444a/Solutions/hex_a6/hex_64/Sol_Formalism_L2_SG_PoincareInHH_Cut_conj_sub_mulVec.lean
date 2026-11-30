-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.conj_sub_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:17.495211+00:00
-- url     : https://prove2.me/submissions/0907182f-1506-4a01-8bf3-0fd676aebe0d

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_71.hex_6f.Thm_Formalism_L2_SG_PoincareInHH_Cut_fmat_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (h n : X.B.I.Gf) (y : VA X.B.I) :
    (X.B.I.fmat (h * n * h⁻¹) - 1) *ᵥ y =
      X.B.I.fmat h *ᵥ ((X.B.I.fmat n - 1) *ᵥ (X.B.I.fmat h⁻¹ *ᵥ y)) := by
  rw [fmat_mul, fmat_mul, mulVec_mulVec, mulVec_mulVec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    fmat_mul_inv]
end Formalism.L2.SG.PoincareInHH.Cut
