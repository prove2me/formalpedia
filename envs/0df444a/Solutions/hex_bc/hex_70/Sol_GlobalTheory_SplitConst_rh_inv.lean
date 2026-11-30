-- Prove2me | solution 1 for GlobalTheory.SplitConst.rh_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:57:53.196587+00:00
-- url     : https://prove2.me/submissions/03d4ce21-a96b-486b-a163-6b5428feff3d

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsBoundedByPowerOfAtLeastTwoInvD4ep0
import Theorems.hex_12.hex_aa.Thm_GlobalTheory_SplitConst_PB_mono
import Theorems.hex_9d.hex_d0.Thm_GlobalTheory_SplitConst_PB_add
import Theorems.hex_c4.hex_3b.Thm_GlobalTheory_SplitConst_PB_mul
import Theorems.hex_16.hex_d0.Thm_GlobalTheory_SplitConst_PB_const
import Theorems.hex_51.hex_4f.Thm_GlobalTheory_SplitConst_PB_base
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.SplitConst
variable {X a b : ℝ} {i j : ℕ}
namespace GlobalTheory.SplitConst
theorem _root_.solution {c w : ℝ} (hX : 2 ≤ X) (hc : 0 < c) (hw : 1 ≤ w) (hc' : c ≤ X) (hw' : w ≤ X) :
    PB X 8 (d6rh c w)⁻¹ := by
  have pc := PB.base hX hc.le hc'
  have pw := PB.base hX (by linarith) hw'
  have p12 : PB X 4 12 := PB.const hX 4 (by norm_num) (by norm_num)
  have ppi : PB X 2 Real.pi := PB.const hX 2 Real.pi_pos.le (by linarith [Real.pi_le_four])
  unfold d6rh
  rw [one_div, inv_inv]
  exact ((p12.mul ppi).mul (pc.add pw)).mono (by norm_num)
end GlobalTheory.SplitConst
