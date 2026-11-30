-- Prove2me | solution 1 for GlobalTheory.SW.RecSum.wG_unitv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:08.877052+00:00
-- url     : https://prove2.me/submissions/b73748a8-7ede-4205-b9e1-31b57e5215f0

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Theorems.hex_b8.hex_51.Thm_GlobalTheory_SW_RecSum_isVac_wG
import Theorems.hex_a5.hex_b7.Thm_GlobalTheory_SW_RecSum_unitv_proj
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_SW_TensVac_ip_smul_left
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_SW_wG_laws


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
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {D : Level X} {M : ℕ} {Λ : Lt E n} {L : Lt E r}
namespace GlobalTheory.SW.RecSum
theorem _root_.solution (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (he : Even n)
    (hΛ : Λ ∈ Vset E n M) {S : Lt E r} (hS : SelfD X S) {γ : GL (Fin r) E} (hγ : IsUn X γ)
    (hS' : SelfD X (mapL γ S)) {v₀ v₀' : TF n g} (h0 : IsVac X bas D.w (tens (stdL E n) S) v₀)
    (h0' : IsVac X bas D.w (tens (stdL E n) (mapL γ S)) v₀') {t : ℂ} (ht : ‖t‖ = 1)
    (e : wG X bas idx γ v₀ = t • v₀') :
    wG X bas idx γ (unitv (projA X bas D.w (tens Λ S) v₀)) =
      t • unitv (projA X bas D.w (tens Λ (mapL γ S)) v₀') := by
  have H := wG_laws E r X g bas idx n hs he γ hγ
  obtain ⟨v, hv⟩ := (TensVac.vacua E r X g bas idx n hs he D.w D.w_int D.w_tr S hS M Λ hΛ).1
  have hv' := isVac_wG (idx := idx) hs he hγ hv
  rw [(unitv_proj idx hs he hΛ hS h0 hv).2, (unitv_proj idx hs he hΛ hS' h0' hv').2,
    (H v hv.1).2.2.2.1, ← ((H v₀ h0.1).2.2.1 v hv.1).1, e, TensVac.ip_smul_left t h0'.1 hv'.1,
    norm_mul, ht, one_mul, smul_smul, mul_div_assoc]
end GlobalTheory.SW.RecSum
