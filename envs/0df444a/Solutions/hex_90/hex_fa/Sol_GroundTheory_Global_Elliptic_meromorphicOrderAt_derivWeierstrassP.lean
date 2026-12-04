-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.meromorphicOrderAt_derivWeierstrassP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:16.162241+00:00
-- url     : https://prove2.me/submissions/26fbb4ef-0947-4dd7-bd65-dd787d1823a2

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {z : ℂ} (hz : z ∈ L.lattice) :
    meromorphicOrderAt ℘'[L] z = -3 := by
  have h := meromorphicOrderAt_deriv_eq_sub_one (f := ℘[L]) (x := z) (n := -2)
    (by norm_num) (by rw [L.order_weierstrassP z hz]; rfl)
  rw [L.deriv_weierstrassP] at h
  rw [h]
  rfl
end GroundTheory.Global.Elliptic
