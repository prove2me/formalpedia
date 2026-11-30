-- Prove2me | solution 1 for P2M_GlobalTheory_Dict_SumFree_move__5066557b1290
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:49:44.057025+00:00
-- url     : https://prove2.me/submissions/dc0a742b-caf3-460a-9d5f-5bbb0348bb14

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_27.hex_b1.Thm_GlobalTheory_Dict_SumFree_mul_tens
import Theorems.hex_53.hex_42.Thm_GlobalTheory_Dict_SumFree_lowD_mul
import Theorems.hex_81.hex_ce.Thm_GlobalTheory_Dict_SumFree_quot_mul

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
variable {D : SW.Level X} {M : ℕ} {𝔐 𝔍 𝔞 : Ideal (𝓞 E)} {α : 𝓞 E} {Λ Λ' Λ'' : Lt E n}
  {L N : Lt E r} {y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution (h0 : α ≠ 0) (hm : Moves (lowD r n (cc (α : E) / (α : E))) Λ Λ'')
    (hy : y ∈ tens Λ'' N) : lowD r n ((α : E) / cc (α : E)) * y ∈ tens Λ N :=
  mul_tens (fun v hv => (hm _).2 (by
    rwa [Matrix.mulVec_mulVec, lowD_mul (quot_mul h0), Matrix.one_mulVec])) hy
end GlobalTheory.Dict.SumFree
