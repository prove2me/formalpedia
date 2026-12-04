-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.vcPoint_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:30.112813+00:00
-- url     : https://prove2.me/submissions/77968e37-babe-4ac6-ae64-aaf63c27a9c9

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification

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
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {C C' : VariableChange ℂ} (e : C = C') {W W' : WeierstrassCurve ℂ}
    (h : C • W = W') (h' : C' • W = W') (P : W.toAffine.Point) : vcPoint C h P = vcPoint C' h' P := by
  subst e
  rfl
end GroundTheory.Global.Elliptic
