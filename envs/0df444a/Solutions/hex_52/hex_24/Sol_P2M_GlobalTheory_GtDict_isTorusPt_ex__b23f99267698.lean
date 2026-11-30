-- Prove2me | solution 1 for P2M_GlobalTheory_GtDict_isTorusPt_ex__b23f99267698
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:33:35.786911+00:00
-- url     : https://prove2.me/submissions/bdd8b9a0-1584-442c-a402-a5cee02bb1c8

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ZeroFLeftExt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Theorems.hex_f5.hex_2a.Thm_GlobalTheory_GtDict_ex_zero
import Theorems.hex_9c.hex_88.Thm_P2M_GlobalTheory_GtDict_gt__eq_580822ec292d
import Theorems.hex_d9.hex_07.Thm_GlobalTheory_GtDict_top_le_gtChart_iff
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y



set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
open GlobalTheory.GtDict
variable {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
namespace GlobalTheory.GtDict
theorem _root_.solution {v : d.A.V} (hv : v.2 = 0) : IsTorusPt (d.ex₀ v) fun x => eTwoPi (v.1 (d.eX.symm x)) := by
  refine ⟨by rw [d.ex₀_b, hv, d.ex_zero], fun x j hc hj => ?_⟩
  obtain ⟨x, rfl⟩ := d.eX.surjective x
  have h01 : j 0 = j 1 := hc 0 1 ((d.gtφ_eq v x 0).trans (Eq.trans (by simp [hv]) (d.gtφ_eq v x 1).symm))
  have h23 : j 2 = j 3 := hc 2 3 ((d.gtφ_eq v x 2).trans (Eq.trans (by simp [hv]) (d.gtφ_eq v x 3).symm))
  have n1 := d.u.fr_ne _ _ ((d.top_le_gtChart_iff v x j).1 hj 1)
  have n3 := d.u.fr_ne _ _ ((d.top_le_gtChart_iff v x j).1 hj 3)
  rw [d.chi_val v x j hj, frameProd, Fin.prod_univ_four, h01, h23]
  simp [hv, Out.DegPre.gtε] at n1 n3 ⊢
  field_simp
end GlobalTheory.GtDict
