-- Prove2me | solution 1 for P2M_GlobalTheory_GtDict_fn__mem_303b016e9812
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:40.019222+00:00
-- url     : https://prove2.me/submissions/33b09c1f-0108-4cb0-97ec-17b3f4fca7dd

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ZeroFLeftExt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Theorems.hex_ed.hex_86.Thm_GlobalTheory_GtDict_fr_eq_ah_mul
import Theorems.hex_85.hex_fb.Thm_GlobalTheory_GtDict_ex_add_lam
import Theorems.hex_6d.hex_79.Thm_P2M_GlobalTheory_GtDict_isFn_fn__a6cf767c35b2
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution (th : D₀.P.L.Sec) : d.fn₁ th ∈ d.A.Theta 1 0 := by
  refine ⟨fun z => ?_, fun l z => ?_⟩
  · obtain ⟨i, hi⟩ := exists_chart_complexPoint D₀.P.isLB (d.u.ex z).left
    obtain ⟨ho, hd⟩ := d.u.hol _ (th.f i)
    refine DifferentiableOn.differentiableAt ((hd.mul ((d.u.fr_hol i).inv (d.u.fr_ne i))).congr fun z' hz' => ?_)
      (ho.mem_nhds hi)
    exact eq_div_of_mul_eq (d.u.fr_ne i z' hz') (d.isFn_fn₁ th i z' hz').symm
  · obtain ⟨i, hi⟩ := exists_chart_complexPoint D₀.P.isLB (d.u.ex z).left
    have hi' : ⊤ ≤ (d.u.ex (z + l)).left ⁻¹ᵁ D₀.P.L.U i := by rwa [d.ex_add_lam]
    have h1 := d.isFn_fn₁ th i _ hi'
    rw [d.ex_add_lam, d.isFn_fn₁ th i z hi, d.fr_eq_ah_mul l i z hi] at h1
    refine mul_right_cancel₀ (d.u.fr_ne i _ hi') ?_
    rw [← h1]
    simp only [map_zero, AnArc.H_zero_left, mul_zero, Complex.exp_zero]
    ring
end GlobalTheory.GtDict
