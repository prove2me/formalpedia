-- Prove2me | solution 1 for GlobalTheory.GtDict.hol_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:00.931601+00:00
-- url     : https://prove2.me/submissions/64ee0aa9-0fae-4b89-b175-92d9c1295a3f

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ZeroFLeftExt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Theorems.hex_d9.hex_07.Thm_GlobalTheory_GtDict_top_le_gtChart_iff
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
theorem _root_.solution (x : D₀.X) (j : Fin 4 → D₀.P.L.ι) : DifferentiableOn ℂ (fun v => chiVal (d.ex₀ v) x j)
    {v | ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφ D₀ ℂ (d.ex₀ v).b x) j} := by
  obtain ⟨x, rfl⟩ := d.eX.surjective x
  refine DifferentiableOn.congr ?_ fun v hv => d.chi_val v x j hv
  have h1 : Differentiable ℂ fun v : d.A.V => v.1 x := (d.A.evalCLM x).differentiable.comp differentiable_fst
  refine DifferentiableOn.mul (Differentiable.differentiableOn (by unfold eTwoPi; fun_prop)) ?_
  suffices hk : ∀ k, DifferentiableOn ℂ
      (fun v : d.A.V => d.u.fr (j k) (![d.A.ct x + v.2, d.A.ct x, v.2, 0] k) ^ Out.DegPre.gtε k)
      {v | ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφ D₀ ℂ (d.ex₀ v).b (d.eX x)) j} by
    simp only [frameProd, Fin.prod_univ_four]
    exact (((hk 0).mul (hk 1)).mul (hk 2)).mul (hk 3)
  refine fun k => DifferentiableOn.zpow ?_
    (Or.inl fun v hv => d.u.fr_ne _ _ ((d.top_le_gtChart_iff v x j).1 hv k))
  refine (d.u.fr_hol (j k)).comp (f := fun v : d.A.V => ![d.A.ct x + v.2, d.A.ct x, v.2, 0] k)
    (Differentiable.differentiableOn ?_) fun v hv => (d.top_le_gtChart_iff v x j).1 hv k
  fin_cases k <;> simp
end GlobalTheory.GtDict
