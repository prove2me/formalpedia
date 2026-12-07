-- Prove2me | solution 1 for GlobalTheory.BcUnique.Deform.isSplit_graded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:28:44.829683+00:00
-- url     : https://prove2.me/submissions/23c0a87e-2993-4328-b204-956d9287a1d8

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationToSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.AnForm.M (crd0 crd1 projectiveLineChartAtZero projectiveLineChartAtInfinity)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.Deform
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}
namespace GlobalTheory.BcUnique.Deform
theorem _root_.solution (T : HermSeq A r s) : (graded T).IsSplit := fun _ =>
  ⟨fun _ => 0, fun _ _ _ => differentiableOn_const 0, fun _ _ => by rw [fromBlocks_one, chg_one]; rfl⟩
end GlobalTheory.BcUnique.Deform
