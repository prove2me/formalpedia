-- Prove2me | solution 1 for GlobalTheory.SW.RecSum.Near.inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:36:52.19864+00:00
-- url     : https://prove2.me/submissions/2c2fb240-8b66-4c3d-9199-97b0a6a8ea10

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Theorems.hex_da.hex_bc.Thm_GlobalTheory_SW_RecSum_cop_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.RecSum
open TensLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
namespace GlobalTheory.SW.RecSum
namespace Near
theorem _root_.solution {𝔪 : Ideal (𝓞 E)} {L L' : Lt E r} (h : Near X 𝔪 L) (h' : Near X 𝔪 L') :
    Near X 𝔪 (L ⊓ L') := by
  obtain ⟨s, hs, h1, h2⟩ := h
  obtain ⟨t, ht, h3, h4⟩ := h'
  refine ⟨s * t, cop_mul hs ht, fun v hv => ?_, fun v hv => ⟨?_, ?_⟩⟩
  · rw [mul_comm, mul_smul]; exact X.Λ.smul_mem _ (h1 v hv.1)
  · rw [mul_comm, mul_smul]; exact L.smul_mem _ (h2 v hv)
  · rw [mul_smul]; exact L'.smul_mem _ (h4 v hv)
end Near
end GlobalTheory.SW.RecSum
