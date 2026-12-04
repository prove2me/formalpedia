-- Prove2me | solution 1 for P2M_GroundTheory_Global_pushPt_redU_liftPt__b751d2d46cad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:48.195819+00:00
-- url     : https://prove2.me/submissions/db1d4b01-35e2-4a7d-b45b-184b0d7e43c1

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
import Theorems.hex_7f.hex_df.Thm_GroundTheory_Global_pushPt_redU_some
import Theorems.hex_e9.hex_d1.Thm_P2M_GroundTheory_Global_liftPt__eq_ad5418880bf6
import Theorems.hex_a8.hex_8e.Thm_GroundTheory_Global_gaussResidue_gaussX
import Theorems.hex_fe.hex_72.Thm_GroundTheory_Global_gaussResidue_gaussY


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
variable [W.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution :
    pushPt W W (redU K W W (liftPt₁ K W)) = univPt₁ (W.map (residue 𝒪)) := by
  obtain ⟨h, e⟩ := liftPt₁_eq K W
  obtain ⟨h', e'⟩ := pushPt_redU_some K W W h
  rw [e, e', univPt₁, GroundTheory.Arith.Abelian.genericPoint, Point.map_some, Point.some.injEq]
  constructor
  · rw [pushField_residue_algebraMap, gaussResidue_gaussX]; rfl
  · rw [pushField_residue_algebraMap, gaussResidue_gaussY]; rfl
end GroundTheory.Global
