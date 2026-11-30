-- Prove2me | solution 1 for GlobalTheory.LieDisc.exists_skewLat_trProj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:04:03.774648+00:00
-- url     : https://prove2.me/submissions/9622108c-f9ce-4065-988f-8f0242236efe

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_34.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointPropertiesStatement
import Definitions.hex_4c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointMemEndLatticeStatement
import Definitions.hex_39.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndLatticeTraceIntegralStatement
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEndLatticeOfTraceDualStatement
import Definitions.hex_77.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEndLatticeTraceOneStatement
import Definitions.hex_61.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfTraceIntegralUnramifiedStatement
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralTraceOneUnramifiedStatement
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndexStatement
import Definitions.hex_70.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeDualIndex
import Theorems.hex_05.hex_14.Thm_GlobalTheory_LieDisc_trace_mul_hAdj
import Theorems.hex_58.hex_35.Thm_GlobalTheory_LieDisc_isIntegral_trace_mul_of_trace_eq_zero
import Theorems.hex_42.hex_94.Thm_GlobalTheory_LieDisc_trace_hAdj_one
import Theorems.hex_22.hex_cf.Thm_GlobalTheory_LieDisc_smul_mem_endLat
import Theorems.hex_17.hex_47.Thm_GlobalTheory_T_end_lattice_trace_integral
import Theorems.hex_99.hex_51.Thm_GlobalTheory_T_exists_end_lattice_trace_one
import Theorems.hex_81.hex_a5.Thm_GlobalTheory_T_exists_integral_trace_one_unramified
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_T_hermitian_adjoint_mem_end_lattice
import Theorems.hex_55.hex_e1.Thm_GlobalTheory_T_hermitian_adjoint_properties
import Theorems.hex_1b.hex_27.Thm_GlobalTheory_T_mem_end_lattice_of_trace_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LieDisc
theorem _root_.solution (hr : r ≠ 0) (hU : Unr E) {G : Matrix (Fin r) (Fin r) E}
    {Λ : Submodule (𝓞 E) (Fin r → E)} (hS : SelfDualLat G Λ) {Y : Matrix (Fin r) (Fin r) E}
    (hY : Y ∈ dualLie G Λ) : ∃ Z ∈ skewLat G Λ, trProj Z = Y := by
  obtain ⟨-, -, h3, h4, h5, -, h7, h8⟩ := GlobalTheory.T.hermitian_adjoint_properties E r G hS.1 hS.2.1
  obtain ⟨Z₁, hZ₁, hZ₁1⟩ := GlobalTheory.T.exists_end_lattice_trace_one E r G Λ (Nat.one_le_iff_ne_zero.2 hr) hS
  set c₀ := -(Y * Z₁).trace with hc₀

  have hb : ∀ Z ∈ endLat Λ, IsIntegral ℤ ((Y * Z).trace + c₀ * Z.trace) := by
    intro Z hZ
    have hZt := GlobalTheory.T.end_lattice_trace_integral E r G Λ Z hS hZ
    have hm : Z - Z.trace • Z₁ ∈ endLat Λ := (endLat Λ).sub_mem hZ (smul_mem_endLat hZt hZ₁)
    have h0 : (Z - Z.trace • Z₁).trace = 0 := by
      rw [trace_sub, trace_smul, hZ₁1, smul_eq_mul, mul_one, sub_self]
    have := isIntegral_trace_mul_of_trace_eq_zero hU hS hY hm h0
    rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul] at this
    convert this using 1; rw [hc₀]; ring

  have hs : IsIntegral ℤ (c₀ + cc c₀) := by
    have := hb _ (GlobalTheory.T.hermitian_adjoint_mem_end_lattice E r G Λ Z₁ hS hZ₁)
    rw [trace_mul_hAdj hS.1 hS.2.1 hY.2.1, trace_hAdj_one hS.1 hS.2.1 hZ₁1, mul_one] at this
    convert this using 1
    rw [hc₀]; simp only [cc, map_neg]; ring
  obtain ⟨t, ht, ht1⟩ := GlobalTheory.T.exists_integral_trace_one_unramified E hU
  set s := c₀ + cc c₀ with hsdef
  set c := c₀ - s * t with hcdef
  have hccs : cc s = s := by rw [hsdef]; simp only [cc, map_add, IsCMField.complexConj_apply_apply]; ring
  have hcc : cc c = -c := by
    have e1 : cc c = cc c₀ - s * cc t := by
      rw [hcdef]; simp only [cc, map_sub, map_mul] at hccs ⊢; rw [hccs]
    rw [e1, hcdef]
    have e2 : cc t = 1 - t := by rw [← ht1]; ring
    rw [e2, hsdef]; ring
  refine ⟨Y + c • 1, ⟨?_, ?_⟩, ?_⟩
  · rw [h8, h3, h4, h5, (h8 Y).1 hY.2.1, hcc, neg_add, neg_smul]
  · refine GlobalTheory.T.mem_end_lattice_of_trace_dual E r G Λ _ hS fun Z hZ => ?_
    have e : ((Y + c • 1) * Z).trace = ((Y * Z).trace + c₀ * Z.trace) - s * t * Z.trace := by
      rw [Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, hcdef]; ring
    rw [e]
    exact (hb Z hZ).sub ((hs.mul ht).mul (GlobalTheory.T.end_lattice_trace_integral E r G Λ Z hS hZ))
  · have hrE : (r : E) ≠ 0 := by exact_mod_cast hr
    simp only [trProj, trace_add, hY.1, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, zero_add]
    rw [mul_div_assoc, div_self hrE, mul_one, add_sub_cancel_right]
end GlobalTheory.LieDisc
