-- Prove2me | solution 1 for GlobalTheory.KeyEven.dualMap_eps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T14:00:22.970835+00:00
-- url     : https://prove2.me/submissions/c44260f6-f29d-4c06-9153-95184666f77b

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyDatumFibreOfComposableBaseChange
import Theorems.hex_8d.hex_71.Thm_Formalism_L2_Pj_dualMap_eps
import Theorems.hex_40.hex_30.Thm_GlobalTheory_Frames_ChgBC_dualMap_eps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.KeyEven
theorem solution {B K : Type} [CommRing B] [CommRing K] (h : B →+* K) :
    GlobalTheory.MBLow.dualMap h DualNumber.eps = DualNumber.eps := by
  show TrivSqZeroExt.inl (h (DualNumber.eps : DualNumber B).fst) + TrivSqZeroExt.inr (h (DualNumber.eps : DualNumber B).snd) = _
  rw [DualNumber.eps]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr]; simp [DualNumber.fst_eps]
  · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr]; simp [DualNumber.snd_eps]
