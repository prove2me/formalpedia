-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_lattice_cf9e27fa7b82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:29.169183+00:00
-- url     : https://prove2.me/submissions/8549b6c0-b6d2-4534-966b-8ee2bd4c58b6

import Mathlib
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Definitions.hex_4f.hex_42.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariant
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution (L : PeriodPair) : latticeDiscr L.lattice = discr L := rfl
end GroundTheory.Heights₂.Heights.ChowlaSelberg
