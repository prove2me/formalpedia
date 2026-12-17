-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.IthCheck.vDeg_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:14:54.929516+00:00
-- url     : https://prove2.me/submissions/ceff264e-f273-4d29-9880-c952f18a858e

import Mathlib
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
import Definitions.hex_a6.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CapDegUniformiserLine
import Definitions.hex_0f.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsVResEqZero
import Theorems.hex_19.hex_5b.Thm_GlobalTheory_AbLaw_H1Iso_val_res
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_CubeValues_val_res
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_KS_AdjDlog_val_res
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_3c.hex_5f.Thm_GlobalTheory_KS_VertReg_val_res
import Theorems.hex_ea.hex_ad.Thm_GlobalTheory_PowUnif_val_res
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_2b.hex_dc.Thm_GlobalTheory_ShFam_Pad_NModel_vCls_vRes
import Theorems.hex_d0.hex_97.Thm_GlobalTheory_ShFam_Pad_NModel_vDeg_apply
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_5e.hex_c6.Thm_GlobalTheory_TorsionZero_val_res
import Theorems.hex_d2.hex_b2.Thm_GlobalTheory_Vert_Check_vDeg_symm
import Theorems.hex_8a.hex_9f.Thm_GlobalTheory_Vert_picSymPull_c1Pic
import Theorems.hex_ef.hex_49.Thm_GlobalTheory_WeilExp_val_res
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.IthCheck
open NModel
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : NModel O}
namespace GlobalTheory.ShFam.Pad.IthCheck
theorem _root_.solution (d : ℕ) (D D' : Z.VDivZ) (Q : PicSym Z.X) :
    Z.vDeg d D (firstChernPic (Z.vCls D') * Q) = Z.vDeg d D' (firstChernPic (Z.vCls D) * Q) := by
  rw [vDeg_apply, vDeg_apply]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [map_mul (picSymPull _), map_mul (picSymPull _), picSymPull_c1Pic, picSymPull_c1Pic, ← vCls_vRes, ← vCls_vRes]
  exact Check.vDeg_symm _ _ _
end GlobalTheory.ShFam.Pad.IthCheck
