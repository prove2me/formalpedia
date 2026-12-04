-- Prove2me | solution 1 for GlobalTheory.GJInt.det_mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:16:49.222226+00:00
-- url     : https://prove2.me/submissions/08009ef5-1b3d-493e-8694-39129c69afd6

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_ee.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAbsPowIntegersFiniteStatement
import Definitions.hex_55.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAffineAbsPowBoundStatement
import Definitions.hex_4d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMatrixFirstRowColumnStatement
import Definitions.hex_b7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralDetPowIntegerMatricesFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
open scoped ENNReal
open GlobalTheory GlobalTheory.GJInt
namespace GlobalTheory.GJInt
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] {n : ℕ} {X : Matrix (Fin n) (Fin n) k}
    (hX : X ∈ intM k (Fin n) (Fin n)) : X.det ∈ 𝒪[k] := by
  have h1 := (𝒪[k].subtype).map_det (fun i j => (⟨X i j, hX i j⟩ : 𝒪[k]))
  have h2 : (𝒪[k].subtype).mapMatrix (fun i j => (⟨X i j, hX i j⟩ : 𝒪[k])) = X := by ext; rfl
  rw [h2] at h1
  rw [← h1]
  exact SetLike.coe_mem _
end GlobalTheory.GJInt
