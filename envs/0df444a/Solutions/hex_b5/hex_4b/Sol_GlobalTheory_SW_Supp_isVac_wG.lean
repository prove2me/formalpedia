-- Prove2me | solution 1 for GlobalTheory.SW.Supp.isVac_wG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:42:54.392715+00:00
-- url     : https://prove2.me/submissions/ddf86425-0fb6-4d97-b3d4-30e50fb94f94

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionOverlapEqZeroOutsideLevel
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_SW_Supp_tens_mapL
import Theorems.hex_7c.hex_61.Thm_GlobalTheory_SW_Supp_epsW_mul
import Theorems.hex_3d.hex_02.Thm_GlobalTheory_SW_RecSum_epsW_mul
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_SW_wG_laws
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Supp
open Lev TensVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
variable {D : Level X}
variable {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
  (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
include idx hs hn
namespace GlobalTheory.SW.Supp
theorem _root_.solution {γ : GL (Fin r) E} (hγ : IsUn X γ) {Λ : Lt E n} {L : Lt E r} {v : TF n g}
    (hv : IsVac X bas w (tens Λ L) v) :
    IsVac X bas w (tens Λ (mapL γ L)) (wG X bas idx γ v) := by
  obtain ⟨h1, -, h2, -, -, -, h3⟩ := wG_laws E r X g bas idx n hs hn γ hγ v hv.1
  refine ⟨h1, (h2 v hv.1).1.trans hv.2.1, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := tens_mapL hy
  rw [epsW_mul hγ, ← h3, ← (wG_laws E r X g bas idx n hs hn γ hγ _
    (laws idx hs hn z hv.1).1).2.2.2.1, hv.2.2 z hz]
end GlobalTheory.SW.Supp
