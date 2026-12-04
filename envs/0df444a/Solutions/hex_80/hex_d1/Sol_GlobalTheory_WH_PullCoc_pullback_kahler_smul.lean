-- Prove2me | solution 1 for GlobalTheory.WH.PullCoc.pullback_kahler_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:17:42.14091+00:00
-- url     : https://prove2.me/submissions/85461940-ffc6-4f3a-bc0f-669ee96f627e

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
import Theorems.hex_8e.hex_90.Thm_P2M_GlobalTheory_WH_PullCoc_mapDR_smul__999f673ada3b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory GlobalTheory.WH GlobalTheory.WH.PullCoc
variable {K K' : Type} [Field K] [Field K'] [Algebra ℂ K] [Algebra ℂ K']
namespace GlobalTheory.WH.PullCoc
theorem _root_.solution (j2 : K →ₐ[ℂ] K') (b : K) (w : DR ℂ K) : pr2L j2 (b • w) = j2 b • pr2L j2 w := by
  letI : Algebra K K' := j2.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ K K' := IsScalarTower.of_algebraMap_eq fun c => (j2.commutes c).symm
  exact mapDR_smul' (L := K') b w
end GlobalTheory.WH.PullCoc
