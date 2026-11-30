-- Prove2me | solution 1 for GlobalTheory.EisAL.qs_eq_of_MF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:34.620117+00:00
-- url     : https://prove2.me/submissions/60639907-2ed1-4826-b73c-42118cba2716

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeFunctionIsModularFormCoeffSeq
import Definitions.hex_94.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumDirectionIndep
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KillsTranslatesSumMulMeanDifferenceEq
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableRegularizedEisensteinLatticeTerm
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumSlTwoSmul
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformProperties
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_13.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFormCoeffSeqDirichletTwistLevelMulSq
import Definitions.hex_c3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumDilateStatement
import Definitions.hex_84.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeFunctionDivisibleFirstSubstitutionStatement
import Definitions.hex_fb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletFourierMixedTwistMultipleStatement
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerEis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8a.hex_6d.Thm_GlobalTheory_EisM_CharTwist_summable_of_polyB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisAL
namespace GlobalTheory.EisAL
theorem _root_.solution (k L : ℕ) (χ : ℤ → ℂ) (a a' : ℕ → ℂ) (hk : 1 ≤ k) (hL : 0 < L)
    (ha : MF k L χ a) (ha' : MF k L χ a') (h : ∀ n, n ≠ 0 → a n = a' n) : qs a = qs a' := by
  set K := a 0 - a' 0 with hK
  have hd : ∀ τ, qs a τ = qs a' τ + K := by
    intro τ
    have s := GlobalTheory.EisM.CharTwist.summable_of_polyB ha.1 τ
    have s' := GlobalTheory.EisM.CharTwist.summable_of_polyB ha'.1 τ
    unfold qs
    rw [s.tsum_eq_zero_add, s'.tsum_eq_zero_add]
    have : ∀ n : ℕ, a (n + 1) = a' (n + 1) := fun n => h _ (Nat.succ_ne_zero n)
    simp only [this, hK]
    simp
    ring
  suffices hK0 : K = 0 by funext τ; rw [hd, hK0, add_zero]
  let γ : SL(2, ℤ) := ⟨!![1, 0; (L : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  let τ0 : ℍ := ⟨2 * Complex.I, by simp⟩
  have i1 := ha.2 γ (by simp [γ]) τ0
  have i2 := ha'.2 γ (by simp [γ]) τ0
  have j1 := ha.2 1 (by simp) τ0
  have j2 := ha'.2 1 (by simp) τ0
  simp only [one_smul] at j1 j2
  rw [hd, hd] at i1
  simp [γ] at i1 i2 j1 j2
  set w : ℂ := ((L : ℂ) * τ0 + 1) ^ k with hw
  have hw1 : w ≠ 1 := by
    intro hw1
    have hn : ‖((L : ℂ) * τ0 + 1)‖ ≥ 2 := by
      have := Complex.abs_im_le_norm ((L : ℂ) * τ0 + 1)
      have him : ((L : ℂ) * τ0 + 1).im = 2 * L := by simp [τ0]; ring
      rw [him] at this
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      rw [abs_of_nonneg (by positivity)] at this
      linarith
    have : ‖w‖ = 1 := by rw [hw1]; simp
    rw [hw, norm_pow] at this
    have h2 : (2 : ℝ) ^ k ≤ ‖((L : ℂ) * τ0 + 1)‖ ^ k := pow_le_pow_left₀ (by norm_num) hn k
    have h3 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  rw [hd] at j1
  have hK1 : K = χ 1 * K := by linear_combination j1 - j2
  have hK2 : K = χ 1 * w * K := by linear_combination i1 - i2
  have h0 : (w - 1) * K = 0 := by linear_combination w * hK1 - hK2
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hw1)
end GlobalTheory.EisAL
