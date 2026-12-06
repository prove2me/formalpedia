-- Prove2me | solution 1 for GlobalTheory.CurvSQ.covDel_orthLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:39.224435+00:00
-- url     : https://prove2.me/submissions/5e7aa630-93d4-406a-83c4-1da647dc1a98

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CurvSubQuotTautPairGram
import Definitions.hex_a8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingTorsionPoints
import Theorems.hex_21.hex_7f.Thm_GlobalTheory_CurvSQ_quotMap_mul_mdel_orthLift
import Theorems.hex_df.hex_47.Thm_GlobalTheory_CurvSQ_orthProj_mul_covDel_orthLift
import Theorems.hex_b2.hex_c5.Thm_GlobalTheory_HermFrame_incl_mul_orthProj_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.CurvSQ
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
variable {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ}
namespace GlobalTheory.CurvSQ
theorem _root_.solution (h : IsHermFrame U H) (hs : ∀ z ∈ U, IsUnit (subGram (H z)).det)
    {x : V} (hx : x ∈ U) (ξ : V) :
    mdel (fun y => orthLift (H y)) x ξ + conn H x ξ * orthLift (H x) =
      orthLift (H x) * blockQQ (H x) (conn H x ξ) := by
  calc _ = (incl m l * orthProj (H x) + orthLift (H x) * quotMap m l) *
        (mdel (fun y => orthLift (H y)) x ξ + conn H x ξ * orthLift (H x)) := by
          rw [incl_mul_orthProj_add, Matrix.one_mul]
    _ = _ := by
      rw [Matrix.add_mul, Matrix.mul_assoc, orthProj_mul_covDel_orthLift h hs hx,
        Matrix.mul_zero, zero_add, Matrix.mul_assoc, Matrix.mul_add,
        quotMap_mul_mdel_orthLift, zero_add, blockQQ, Matrix.mul_assoc]
end GlobalTheory.CurvSQ
