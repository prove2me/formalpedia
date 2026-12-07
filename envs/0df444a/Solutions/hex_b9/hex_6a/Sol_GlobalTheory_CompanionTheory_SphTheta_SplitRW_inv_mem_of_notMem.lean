-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.SplitRW.inv_mem_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:47.032439+00:00
-- url     : https://prove2.me/submissions/a93a1f46-1adb-4ddb-9599-b00a380f57ff

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_47.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultHaarConstToRealNeZero
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Theorems.hex_c1.hex_07.Thm_GroundTheory_LocalField_modulus_inv
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRW
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {χ : AddChar F Circle}
namespace GlobalTheory.CompanionTheory.SphTheta.SplitRW
theorem _root_.solution {δ : F} (hδ : δ ∉ 𝒪[F]) : δ ≠ 0 ∧ δ⁻¹ ∈ 𝒪[F] := by
  have h0 : δ ≠ 0 := fun h => hδ (h ▸ zero_mem _)
  refine ⟨h0, ?_⟩
  rw [← modulus_le_one_iff, modulus_inv]
  have : 1 < modulus δ := not_le.1 fun h => hδ (modulus_le_one_iff.1 h)
  exact inv_le_one_of_one_le₀ this.le
end GlobalTheory.CompanionTheory.SphTheta.SplitRW
