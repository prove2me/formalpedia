-- Prove2me | solution 1 for GroundTheory.Global.pushPt_redU_some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:49:38.808608+00:00
-- url     : https://prove2.me/submissions/797a0d14-4cfb-44b2-a9f8-e6852b367122

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
import Theorems.hex_86.hex_13.Thm_GroundTheory_Arith_Abelian_pointCongr_some
import Theorems.hex_40.hex_d8.Thm_GroundTheory_Global_pointMapRing_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable [DecidableEq (ResidueField (gaussRing (gaussCurve W W)))]
namespace GroundTheory.Global
private theorem _root_.p2mImportedProof (V : WeierstrassCurve 𝒪) [V.IsElliptic]
    {x y : gaussRing (gaussCurve W W)}
    (h : ((V.baseChange K).baseChange (liftField K W)).toAffine.Nonsingular
      (algebraMap _ (liftField K W) x) (algebraMap _ (liftField K W) y)) :
    ∃ h' : ((V.map (residue 𝒪)).baseChange (univField (W.map (residue 𝒪)))).toAffine.Nonsingular
        (pushField W (residue _ x)) (pushField W (residue _ y)),
      pushPt W V (redU K W V (.some _ _ h)) = .some _ _ h' := by
  have h₁ : (curveK (liftField K W) (V.map (liftJ W))).Nonsingular
      (algebraMap _ (liftField K W) x) (algebraMap _ (liftField K W) y) := by
    show ((V.map (liftJ W)).map (algebraMap _ (liftField K W))).toAffine.Nonsingular _ _
    rw [← map_baseChange_eq_map_of K V (liftJ W) (liftField K W) (liftJ_algebraMap K W)]
    exact h
  have n := nonsingular_residue_of_isElliptic (liftField K W) (V.map (liftJ W)) h₁.1
  obtain ⟨h', e⟩ := pointMapRing_some (pushField W) ((V.map (liftJ W)).map (residue _)) n
  refine ⟨by rw [← pushCurve_eq W V]; exact h', ?_⟩
  have e₁ : pointCongr (map_baseChange_eq_map_of K V (liftJ W) (liftField K W)
      (liftJ_algebraMap K W)) (Point.some _ _ h) = Point.some _ _ h₁ := pointCongr_some _ h
  have e₂ : redU K W V (.some _ _ h) = .some _ _ n := by
    show reducePoint (liftField K W) (V.map (liftJ W)) (pointCongr _ (.some _ _ h)) = _
    rw [e₁, reducePoint_some_integral _ _ h₁ n]
  rw [e₂]
  exact (congrArg (pointCongr (pushCurve_eq W V)) e).trans (pointCongr_some _ _)
end GroundTheory.Global

private abbrev p2mImportedClaim.{p2mUniv0,p2mUniv1} : Prop := type_of% @p2mImportedProof.{p2mUniv0,p2mUniv1}
theorem _root_.solution.{p2mUniv0,p2mUniv1} : p2mImportedClaim.{p2mUniv0,p2mUniv1} := @p2mImportedProof.{p2mUniv0,p2mUniv1}
