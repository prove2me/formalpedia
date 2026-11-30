-- Prove2me | solution 1 for GlobalTheory.TorsRootParam.cycUnit_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:59.186056+00:00
-- url     : https://prove2.me/submissions/3c625f93-50a6-4464-bfc9-23049462f12f

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_e3.hex_47.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteSchemeLatticeTorsionHomPrimitiveRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.TorsRootParam
open Polynomial
namespace GlobalTheory.TorsRootParam
theorem _root_.solution {n : ℕ} (hn : 0 < n) : (cycUnit hn : CycRing n) = AdjoinRoot.root (cyclotomic n ℤ) := rfl
end GlobalTheory.TorsRootParam
