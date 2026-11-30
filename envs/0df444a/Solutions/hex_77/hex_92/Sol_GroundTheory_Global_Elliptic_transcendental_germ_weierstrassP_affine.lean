-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.transcendental_germ_weierstrassP_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:06:20.143998+00:00
-- url     : https://prove2.me/submissions/3f8af518-233b-4aad-b09c-b172afecf7d8

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
import Theorems.hex_73.hex_18.Thm_GroundTheory_Global_Elliptic_affineComp_germ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (t s : ℂ) (ht : t ≠ 0) :
    Transcendental ℂ (germ fun z ↦ ℘[L] (t * z + s)) := by
  rw [← affineComp_germ t s ht L.meromorphic_weierstrassP]
  intro h
  exact transcendental_germ_weierstrassP L
    ((isAlgebraic_algHom_iff (affineComp t s ht) (affineComp t s ht).toRingHom.injective).1 h)
end GroundTheory.Global.Elliptic
