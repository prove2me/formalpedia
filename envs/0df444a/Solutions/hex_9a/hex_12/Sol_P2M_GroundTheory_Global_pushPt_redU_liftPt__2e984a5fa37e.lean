-- Prove2me | solution 1 for P2M_GroundTheory_Global_pushPt_redU_liftPt__2e984a5fa37e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:42.646565+00:00
-- url     : https://prove2.me/submissions/2eeccdfa-076f-4052-892b-ed12787ef89e

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
import Theorems.hex_2e.hex_04.Thm_GroundTheory_Global_pushField_gaussX
import Theorems.hex_bb.hex_56.Thm_GroundTheory_Global_pushField_gaussY
import Theorems.hex_7f.hex_df.Thm_GroundTheory_Global_pushPt_redU_some
import Theorems.hex_df.hex_15.Thm_P2M_GroundTheory_Global_liftPt__eq_f77e450c76a5
import Theorems.hex_86.hex_13.Thm_GroundTheory_Arith_Abelian_pointCongr_some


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
    pushPt W W (redU K W W (liftPt₂ K W)) = univPt₂ (W.map (residue 𝒪)) := by
  obtain ⟨h, e⟩ := liftPt₂_eq K W
  obtain ⟨h', e'⟩ := pushPt_redU_some K W W h
  rw [e, e', univPt₂, GroundTheory.Arith.Abelian.genericPoint, pointCongr_some, Point.some.injEq]
  exact ⟨pushField_gaussX W, pushField_gaussY W⟩
end GroundTheory.Global
