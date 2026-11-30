-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.nfin_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:52:14.394105+00:00
-- url     : https://prove2.me/submissions/33807c8a-38f4-4139-b960-a2370ee33566

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_02.hex_8a.Thm_Formalism_L2_SG_PoincareInHH_Cut_usp_mono
import Theorems.hex_44.hex_d6.Thm_Formalism_L2_SG_PoincareInHH_Cut_nfin_sub_le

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {X u}
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution {n : X.B.I.Gf} (hn : n ∈ X.NfinU u) (m : ℕ) :
    ∀ y ∈ Usp X m, X.B.I.fmat n *ᵥ y ∈ Usp X m := by
  intro y hy
  have h1 : X.B.I.fmat n *ᵥ y = (X.B.I.fmat n - 1) *ᵥ y + y := by rw [sub_mulVec, one_mulVec, sub_add_cancel]
  rw [h1]
  exact add_mem (usp_mono X (Nat.sub_le m 1) (nfin_sub_le hn m y hy)) hy
end Formalism.L2.SG.PoincareInHH.Cut
