-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.limPunctured_eq_zero_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:45.404661+00:00
-- url     : https://prove2.me/submissions/8799c3dd-211c-4787-8c9c-8dd4a69f4b3d

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Theorems.hex_5f.hex_e6.Thm_GroundTheory_Global_Elliptic_tendsto_limPunctured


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
theorem _root_.solution {f : ℂ → ℂ} {z : ℂ}
    (ho : 0 < meromorphicOrderAt f z) : limPunctured f z = 0 := by
  have hf : MeromorphicAt f z := by
    by_contra h
    rw [meromorphicOrderAt_of_not_meromorphicAt h] at ho
    exact lt_irrefl _ ho
  exact tendsto_nhds_unique (tendsto_limPunctured hf ho.le) (tendsto_zero_of_meromorphicOrderAt_pos ho)
end GroundTheory.Global.Elliptic
