-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaPrefixPotential.value_eq_native
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T18:28:35.420269+00:00
-- url     : https://prove2.me/submissions/c61e19c1-eefb-44e5-b9f0-4cab7bb48abc

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_32.hex_06.Def_Submission_Weighted_Global_TernaryArenaPrefixPairs
import Definitions.hex_b7.hex_f0.Def_Submission_ThreeSum_TernaryPairedMinorReindex
import Definitions.hex_74.hex_4a.Def_Submission_Weighted_Global_TernaryNativeTensorScore
import Definitions.hex_bd.hex_6a.Def_Submission_Weighted_Global_TernaryArenaPrefixPotential
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_32.hex_39.Thm_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_3c.hex_a0.Thm_ThreeSum_TernaryPairedMinorReindex_paired_rowWeight
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightWeightedCountFrontend.row



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPrefixPotential
open Finset TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps TernaryCoverLocal
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaPrefixGroups WeightedGlobalArenaPrefixPairs
open WeightedGlobalNativePrefixLineage TernaryPairedPotential TernaryPairedContraction
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
variable {p m F Λ : ℕ} [Fact p.Prime]
variable (maps : Fin F→Weight m p) (τ cap : ℕ) (I : Input) (L R : ℕ→Fin Λ→ℤ)
    (row : ℕ→(Fin Λ→ZMod p)→ₗ[ZMod p] ZMod p) (root : ℕ→ℕ→ZMod p)
    (Q : WeightedGlobalGoodOutputCatalog.Output m)
namespace ThreeSum.WeightedGlobalArenaPrefixPotential
theorem _root_.solution {J : ℕ} (maps : Fin F→Weight m p) (τ cap : ℕ) (I : Input)
    (A B : ℕ→ℕ→ℤ) (row : ℕ→(Fin (J+2)→ZMod p)→ₗ[ZMod p] ZMod p)
    (root : ℕ→ℕ→ZMod p) (Q : WeightedGlobalGoodOutputCatalog.Output m) (r K : ℕ) :
    value maps τ cap I (fun i t => A i t.val) (fun i t => B i t.val) row root Q r K=
      WeightedGlobalNativeTensorScore.pairedPotential
        (S (r := r) maps τ cap I (fun i t => A i t.val) (fun i t => B i t.val) row root Q) K J A B := by
  unfold value potential WeightedGlobalNativeTensorScore.pairedPotential
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro e he
  rw [TernaryPairedMinorReindex.paired_rowWeight]
  rfl
end ThreeSum.WeightedGlobalArenaPrefixPotential
