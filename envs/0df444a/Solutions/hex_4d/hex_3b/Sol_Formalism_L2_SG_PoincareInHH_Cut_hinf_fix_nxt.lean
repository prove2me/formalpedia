-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.hinf_fix_nxt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:28.596391+00:00
-- url     : https://prove2.me/submissions/d25ab23f-d65f-4ca8-957e-74a4f19c35e5

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_a8.hex_9a.Thm_Formalism_L2_SG_PoincareInHH_Cut_eR_mem_fix
import Theorems.hex_8e.hex_06.Thm_Formalism_L2_SG_PoincareInHH_Cut_zR_mem_fix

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
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (η : X.B.I.Ginf) (hη : η ∈ Hinf X u) (v : InfinitePlace X.B.I.F) (a : Fin D.R.rS) :
    uMat (η v) *ᵥ nxt (fun b => rv X.B.I v (X.eR b)) (rv X.B.I v (X.zR u)) a =
      nxt (fun b => rv X.B.I v (X.eR b)) (rv X.B.I v (X.zR u)) a := by
  unfold Formalism.L2.SG.HidaSetting.nxt
  split_ifs
  · exact hη v _ (eR_mem_fix X u _)
  · exact hη v _ (zR_mem_fix X u)
end Formalism.L2.SG.PoincareInHH.Cut
