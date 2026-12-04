-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_mul_eq_of_isAnalyticUniformization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:14:24.613421+00:00
-- url     : https://prove2.me/submissions/b4bb724d-4543-4e38-a62d-ff3bba1109ea

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_bd.hex_03.Thm_GroundTheory_Global_Elliptic_vcPoint_inv_vcPoint
import Theorems.hex_c0.hex_5b.Thm_GroundTheory_Global_Elliptic_vcPoint_congr
import Theorems.hex_96.hex_11.Thm_GroundTheory_Global_Elliptic_exists_mul_of_isAnalyticUniformization
import Theorems.hex_4b.hex_0a.Thm_GroundTheory_Global_Elliptic_exists_vcPoint_of_isAnalyticUniformization
import Theorems.hex_47.hex_63.Thm_GroundTheory_Arith_Abelian_vcPointEquiv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {E : WeierstrassCurve ℂ} [E.IsElliptic] {L : PeriodPair}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {f₁ f₂ : ℂ →+ E.toAffine.Point}
    (hf₁ : IsAnalyticUniformization L.lattice f₁) (hf₂ : IsAnalyticUniformization L.lattice f₂) :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ z, z ∈ L.lattice ↔ c * z ∈ L.lattice) ∧ ∀ z, f₂ z = f₁ (c * z) := by
  obtain ⟨C, hC, hf₁C⟩ := exists_vcPoint_of_isAnalyticUniformization hf₁
  have hinv : C⁻¹ • E = weierstrassCurve L := by rw [← hC, inv_smul_smul]
  have hg := hf₂.vcPoint C⁻¹ hinv
  obtain ⟨c, hc, hker, hgz⟩ := exists_mul_of_isAnalyticUniformization hg
  refine ⟨c, hc, hker, fun z ↦ ?_⟩
  have e := hgz z
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, vcPointEquiv_apply] at e
  rw [hf₁C, ← e]
  have := vcPoint_inv_vcPoint C⁻¹ hinv (f₂ z)
  rw [vcPoint_congr (inv_inv C) _ hC] at this
  exact this.symm
end GroundTheory.Global.Elliptic
