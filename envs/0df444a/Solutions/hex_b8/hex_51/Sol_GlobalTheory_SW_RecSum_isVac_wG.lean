-- Prove2me | solution 1 for GlobalTheory.SW.RecSum.isVac_wG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:59:15.666646+00:00
-- url     : https://prove2.me/submissions/b56fbfaa-f6a7-4606-a139-99661623ad11

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Theorems.hex_c8.hex_3a.Thm_GlobalTheory_SW_RecSum_mul_mem_tens
import Theorems.hex_3d.hex_02.Thm_GlobalTheory_SW_RecSum_epsW_mul
import Theorems.hex_34.hex_48.Thm_GlobalTheory_SW_RecSum_mul_inv_transpose
import Theorems.hex_58.hex_38.Thm_GlobalTheory_SW_RecSum_inv_mulVec
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_SW_wG_laws
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {w : E}
  {A : AddSubgroup (Matrix (Fin n) (Fin r) E)} {v : TF n g}
namespace GlobalTheory.SW.RecSum
theorem _root_.solution (hs : IsSympl X bas) (hn : Even n) {γ : GL (Fin r) E} (hγ : IsUn X γ)
    {Λ : Lt E n} {S : Lt E r} (hv : IsVac X bas w (tens Λ S) v) :
    IsVac X bas w (tens Λ (mapL γ S)) (wG X bas idx γ v) := by
  have H := wG_laws E r X g bas idx n hs hn γ hγ
  refine ⟨(H v hv.1).1, ((H v hv.1).2.2.1 v hv.1).1.trans hv.2.1, fun y hy => ?_⟩
  have h1 : y * ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)ᵀ ∈ tens Λ S := by
    refine mul_mem_tens ?_ hy
    rintro _ ⟨u, hu, rfl⟩
    exact (inv_mulVec γ u).symm ▸ hu
  rw [← mul_inv_transpose γ y, epsW_mul hγ, ← (H v hv.1).2.2.2.2.2.2,
    ← (H _ ((heisG_laws E r X g bas idx n hs hn).2.2.2 _ v hv.1).1).2.2.2.1, hv.2.2 _ h1]
end GlobalTheory.SW.RecSum
