-- Prove2me | solution 1 for GlobalTheory.SW.RecSum.cong_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:49:46.791178+00:00
-- url     : https://prove2.me/submissions/1ff0cfc2-22c2-4ecc-a1e6-942fc6dad60b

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
import Theorems.hex_f3.hex_19.Thm_GlobalTheory_SW_RecSum_mul_smul_mem
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4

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
variable {M : ℕ} {Λ : Lt E n} {𝔪 𝔠 : Ideal (𝓞 E)} {N : Lt E r} {y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.SW.RecSum
theorem _root_.solution (hΛ : Λ ∈ Vset E n M) (hM : (M : 𝓞 E) ∈ 𝔪) (hN : Near X 𝔪 N)
    {y y' : Matrix (Fin n) (Fin r) E} (hy : y - y' ∈ tens Λ ((𝔠 * 𝔪) • N)) (k : Fin n) :
    Cong X 𝔪 (y k) (y' k) := by
  obtain ⟨s, hs, h⟩ := what₂ (r := r) hΛ hM
  obtain ⟨t, ht, h1, -⟩ := hN
  refine ⟨t * s, cop_mul ht hs, ?_⟩
  rw [mul_smul]
  have h2 : s • (y k - y' k) ∈ (𝔠 * 𝔪) • N := (h ((𝔠 * 𝔪) • N) (y - y')).1 hy k
  have h3 : (𝔠 * 𝔪) • N ≤ 𝔪 • N := Submodule.smul_mono_left Ideal.mul_le_right
  exact mul_smul_mem h1 𝔪 (h3 h2)
end GlobalTheory.SW.RecSum
