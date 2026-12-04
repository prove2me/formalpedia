-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_vcPoint_of_isAnalyticUniformization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:05:01.991858+00:00
-- url     : https://prove2.me/submissions/8481cd23-2f2a-45e5-aba7-dbf82d44e81d

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_6b.hex_89.Thm_GroundTheory_Global_Elliptic_vcPoint_mul_apply
import Theorems.hex_bd.hex_03.Thm_GroundTheory_Global_Elliptic_vcPoint_inv_vcPoint
import Theorems.hex_96.hex_11.Thm_GroundTheory_Global_Elliptic_exists_mul_of_isAnalyticUniformization
import Theorems.hex_a0.hex_04.Thm_GroundTheory_Global_Elliptic_exists_variableChange_eq_weierstrassCurve
import Theorems.hex_22.hex_a8.Thm_GroundTheory_Global_Elliptic_vcPoint_scaleVC_toPoint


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
theorem _root_.solution {f : ℂ →+ E.toAffine.Point}
    (hf : IsAnalyticUniformization L.lattice f) :
    ∃ (C : VariableChange ℂ) (h : C • weierstrassCurve L = E), ∀ z, f z = vcPoint C h (toPoint L z) := by
  obtain ⟨L', C', hC'⟩ := exists_variableChange_eq_weierstrassCurve E
  have hg := hf.vcPoint C' hC'
  obtain ⟨α, hα, hker, hgz⟩ := exists_mul_of_isAnalyticUniformization hg
  have hlat : (L'.lattice : Set ℂ) = (α * ·) '' L.lattice := by
    ext y
    constructor
    · intro hy
      refine ⟨α⁻¹ * y, (hker _).2 (by rw [mul_inv_cancel_left₀ hα]; exact hy), ?_⟩
      show α * (α⁻¹ * y) = y
      rw [mul_inv_cancel_left₀ hα]
    · rintro ⟨z, hz, rfl⟩
      exact (hker z).1 hz
  have hinv : C'⁻¹ • weierstrassCurve L' = E := by rw [← hC', inv_smul_smul]
  refine ⟨C'⁻¹ * scaleVC hα, by rw [mul_smul, scaleVC_smul hα hlat, hinv], fun z ↦ ?_⟩
  rw [vcPoint_mul_apply (C'⁻¹) (scaleVC hα) (scaleVC_smul hα hlat) hinv,
    vcPoint_scaleVC_toPoint hα hlat, ← hgz z]
  show f z = vcPoint C'⁻¹ hinv (vcPoint C' hC' (f z))
  exact (vcPoint_inv_vcPoint C' hC' (f z)).symm
end GroundTheory.Global.Elliptic
