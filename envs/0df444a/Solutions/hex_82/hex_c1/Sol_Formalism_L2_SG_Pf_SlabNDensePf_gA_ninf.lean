-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.gA_ninf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:32:12.581575+00:00
-- url     : https://prove2.me/submissions/c66f9d5d-bbec-4ce5-bbde-ab97cf0d9e84

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Definitions.hex_be.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseRat
import Theorems.hex_94.hex_e9.Thm_Formalism_L2_SG_Pf_SlabNDensePf_Mv_gA
import Theorems.hex_38.hex_ca.Thm_Formalism_L2_SG_Pf_UnipB_inN_of_pat
import Theorems.hex_46.hex_ad.Thm_Formalism_L2_SG_Pf_Unip_cay_sub_one
import Theorems.hex_15.hex_dd.Thm_Formalism_L2_SG_Pf_Unip_inPat_map
import Theorems.hex_b5.hex_a9.Thm_Formalism_L2_SG_Pf_Unip_inPat_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k) {Y : Matrix (Kap X) (Kap X) X.B.I.E} (hY : InPat (lvk X) k Y)
    (hYs : Yᴴ * JB X = -(JB X * Y)) : (gA X hk hY hYs).1 ∈ X.NinfU u := by
  intro v
  apply inN_of_pat X u v
  have := Mv_gA X hk v hY hYs
  unfold Mv at this
  rw [this]
  exact inPat_mono hk (cay_sub_one _ (inPat_map (X.B.I.φ v) hY))
end Formalism.L2.SG.Pf.SlabNDensePf
