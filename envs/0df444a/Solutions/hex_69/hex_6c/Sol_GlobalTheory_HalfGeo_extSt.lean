-- Prove2me | solution 1 for GlobalTheory.HalfGeo.extSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:40:15.091214+00:00
-- url     : https://prove2.me/submissions/bec651bf-48db-47e5-97ed-d2974fd87282

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueLiftSpecOfIsLocalizationAway
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_d3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniversalTorsionPairPolAV
import Definitions.hex_90.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionResult
import Theorems.hex_96.hex_f6.Thm_GlobalTheory_HalfGeo_exists_ext_torsion
import Theorems.hex_62.hex_d5.Thm_GlobalTheory_AbTorsionAnyBase_isFinite_and_flat_torsion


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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MonObj
open GlobalTheory GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HalfGeo
theorem _root_.solution : ExtSt := by
  intro E _ _ _ H Dw l Xo c O _ β Z R K _ _ _ _ _ _ x₀ ξ₀ h q hq s hs
  haveI : IsFinite (torsion Z.oF.t.G q).hom :=
    (GlobalTheory.AbTorsionAnyBase.isFinite_and_flat_torsion _ _ (GlobalTheory.Obj.toPolAV Z.oF).isAb q (Nat.one_le_iff_ne_zero.2 hq)).1
  exact exists_ext_torsion Z.oF.t.G q R K x₀ ξ₀ h s hs
end GlobalTheory.HalfGeo
