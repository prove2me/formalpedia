-- Prove2me | solution 1 for GlobalTheory.SW.CharLink.mem_spanChi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:37:18.52243+00:00
-- url     : https://prove2.me/submissions/615054c4-ccf1-4571-9b9a-ff99d8b96074

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
import Theorems.hex_cc.hex_a9.Thm_GlobalTheory_SW_CharLink_isIntegral_iff_int
import Theorems.hex_06.hex_9b.Thm_GlobalTheory_SW_CharLink_ind_mem
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.CharLink
noncomputable section
variable {n g : ℕ}
namespace GlobalTheory.SW.CharLink
theorem _root_.solution {φ : TF n g} (hφ : IsSB φ) : φ ∈ spanChi n g := by
  obtain ⟨R, hR, h0, hp⟩ := hφ
  have hq : (R : ℚ) ≠ 0 := by exact_mod_cast hR.ne'
  have hz : (0 : ℤ) < R * R := by positivity
  let T : Finset (Fin n → Fin g → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (R * R)
  have h := (spanChi n g).sum_mem fun c (_ : c ∈ T) => (spanChi n g).smul_mem
    (φ fun k i => (c k i : ℚ) / R) (ind_mem hR fun k i => (c k i : ℚ) / R)
  convert h using 1
  funext m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : IntM ((R : ℚ) • m)
  · choose z hzm using fun k i => (isIntegral_iff_int _).1 (h1 k i)
    simp only [Matrix.smul_apply, smul_eq_mul] at hzm
    have h2 : ∀ k i, m k i - ((z k i % (R * R) : ℤ) : ℚ) / R = R * ((z k i / (R * R) : ℤ) : ℚ) := by
      intro k i
      rw [Int.emod_def]
      generalize z k i / (R * R) = w
      push_cast
      rw [hzm]
      field_simp
      ring
    rw [Finset.sum_eq_single_of_mem (fun k i => z k i % (R * R))]
    · rw [if_pos fun k i => ⟨_, h2 k i⟩, mul_one,
        ← hp (fun k i => ((z k i % (R * R) : ℤ) : ℚ) / R) (fun k i => ((z k i / (R * R) : ℤ) : ℚ))
          fun k i => (isIntegral_iff_int _).2 ⟨_, rfl⟩]
      congr 1
      ext k i
      change m k i = ((z k i % (R * R) : ℤ) : ℚ) / R + R * ((z k i / (R * R) : ℤ) : ℚ)
      linear_combination h2 k i
    · simp only [T, Fintype.mem_piFinset, Finset.mem_Ico]
      exact fun k i => ⟨Int.emod_nonneg _ hz.ne', Int.emod_lt_of_pos _ hz⟩
    · intro c hc hne
      rw [if_neg, mul_zero]
      intro h3
      refine hne (funext fun k => funext fun i => ?_)
      simp only [T, Fintype.mem_piFinset, Finset.mem_Ico] at hc
      obtain ⟨w, hw⟩ := h3 k i
      have h4 : z k i = c k i + R * R * w := by
        have : (z k i : ℚ) = c k i + R * R * w := by
          rw [hzm]
          field_simp at hw
          linear_combination hw
        exact_mod_cast this
      rw [h4, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hc k i).1 (hc k i).2]
  · rw [not_not.1 (mt (h0 m) h1), Finset.sum_eq_zero]
    intro c _
    rw [if_neg, mul_zero]
    intro h3
    refine h1 fun k i => ?_
    obtain ⟨w, hw⟩ := h3 k i
    refine (isIntegral_iff_int _).2 ⟨c k i + R * R * w, ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp at hw
    linear_combination -hw
end GlobalTheory.SW.CharLink
