-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.tens_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:08.835066+00:00
-- url     : https://prove2.me/submissions/585f6851-1385-45d0-98a8-fc2563e385a9

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_01.hex_1a.Thm_GlobalTheory_Dict_SumFree_tens_smul_le
import Theorems.hex_39.hex_0a.Thm_GlobalTheory_Dict_SumFree_smul_tens_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {M : ℕ} {Λ Λ₁ Λ₂ : Lt E n} {𝔪 𝔞 𝔟 : Ideal (𝓞 E)} {N : Lt E r}
  {y : Matrix (Fin n) (Fin r) E}
omit [IsCMField E]
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution (h : 𝔟 • Λ₁ ≤ Λ₂) : tens Λ₁ (𝔟 • N) ≤ tens Λ₂ N :=
  tens_smul_le fun _ hb _ hy => smul_tens_left (fun _ hv => h (Submodule.smul_mem_smul hb hv)) hy
end GlobalTheory.Dict.SumFree
