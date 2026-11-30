-- Prove2me | solution 1 for ReciprocityTheory.PGsh.Up.ED.fg_range
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:18:15.136483+00:00
-- url     : https://prove2.me/submissions/e2aa6fdb-7915-44d6-a0af-cc530da85732

import Definitions.hex_1a.hex_ad.Def_ReciprocityTheory_DualLattices_DotSingle
import Definitions.hex_15.hex_c4.Def_ReciprocityTheory_DualLattices_EmbeddingSeparatingGroupStatement
import Definitions.hex_71.hex_d0.Def_ReciprocityTheory_DualLattices_UnramifiedCokernelLengthOfLengthEigenLengthProduct
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_f4.hex_cc.Def_ReciprocityTheory_DualLattices_ElementaryDivisorStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
open ReciprocityTheory.PGsh.Up.ED
variable {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C]
namespace ReciprocityTheory.PGsh.Up.ED
theorem _root_.solution {α β : Type} [Fintype α] [Fintype β] (A : Matrix β α R) :
    (LinearMap.range (Matrix.mulVecLin A)).FG := by
  rw [LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _
end ReciprocityTheory.PGsh.Up.ED
