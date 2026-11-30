-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.HalfW.twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:33:38.560886+00:00
-- url     : https://prove2.me/submissions/8e8fd2a5-e3d2-4038-a148-4eb02f049203

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO



set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open GlobalTheory.ThLoc.GoodTwo.HalfW
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
namespace GlobalTheory.ThLoc.GoodTwo.HalfW
theorem _root_.solution : Twist := by
  intro K _ _ _ W g2 g3 hΔ hD hrel
  have hcr := W.c_relation
  obtain ⟨G2, hG2⟩ : ∃ G2 : K, G2 = W.c₄ / 12 := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G3 : K, G3 = W.c₆ / 216 := ⟨_, rfl⟩
  rw [← hG2, ← hG3]
  have hc4 : W.c₄ = 12 * G2 := by rw [hG2]; ring
  have hc6 : W.c₆ = 216 * G3 := by rw [hG3]; ring
  have hΔG : W.Δ = G2 ^ 3 - 27 * G3 ^ 2 := by
    have h1728 : (1728 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h1728
    rw [hcr, hc4, hc6]; ring
  rw [hc4, hΔG] at hrel
  rw [hΔG] at hΔ
  have key : G2 ^ 3 * g3 ^ 2 = g2 ^ 3 * G3 ^ 2 := by
    have h : (46656 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h
    linear_combination (-1 : K) * hrel
  by_cases hg2 : g2 = 0
  · subst hg2
    have hg3 : g3 ≠ 0 := by
      rintro rfl; exact hD (by ring)
    have hG2z : G2 = 0 := by
      have h0 : (12 * G2) ^ 3 * ((0 : K) ^ 3 - 27 * g3 ^ 2) = 0 := by rw [hrel]; ring
      rcases mul_eq_zero.1 h0 with h | h
      · have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h
        simpa using this
      · exact absurd h hD
    subst hG2z
    have hG3 : G3 ≠ 0 := by
      rintro rfl; exact hΔ (by ring)
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (G3 / g3) (by norm_num : 0 < 6)
    have hu0 : u ≠ 0 := by
      rintro rfl; exact div_ne_zero hG3 hg3 (by rw [← hu]; ring)
    exact ⟨u, hu0, by ring, by rw [hu, div_mul_cancel₀ _ hg3]⟩
  by_cases hg3 : g3 = 0
  · subst hg3
    have hG3z : G3 = 0 := by
      have h0 : g2 ^ 3 * G3 ^ 2 = 0 := by rw [← key]; ring
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h) hg2
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    subst hG3z
    have hG2 : G2 ≠ 0 := by
      rintro rfl; exact hΔ (by ring)
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (G2 / g2) (by norm_num : 0 < 4)
    have hu0 : u ≠ 0 := by
      rintro rfl; exact div_ne_zero hG2 hg2 (by rw [← hu]; ring)
    exact ⟨u, hu0, by rw [hu, div_mul_cancel₀ _ hg2], by ring⟩
  have hG2 : G2 ≠ 0 := by
    rintro rfl
    have h0 : g2 ^ 3 * G3 ^ 2 = 0 := by rw [← key]; ring
    have hG3 : G3 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h) hg2
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    subst hG3; exact hΔ (by ring)
  have hG3 : G3 ≠ 0 := by
    rintro rfl
    have h0 : G2 ^ 3 * g3 ^ 2 = 0 := by rw [key]; ring
    rcases mul_eq_zero.1 h0 with h | h
    · exact hG2 (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h)
    · exact hg3 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)
  obtain ⟨s, hs⟩ : ∃ s : K, s = (G3 / g3) / (G2 / g2) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by
    rw [hs]; exact div_ne_zero (div_ne_zero hG3 hg3) (div_ne_zero hG2 hg2)
  have hs2 : s ^ 2 = G2 / g2 := by
    rw [hs, div_pow, div_pow, div_pow, div_div_eq_mul_div, div_eq_div_iff (by positivity) hg2]
    field_simp
    linear_combination (-1 : K) * key
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq s (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl; exact hs0 (by rw [← hu]; ring)
  refine ⟨u, hu0, ?_, ?_⟩
  · rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu, hs2, div_mul_cancel₀ _ hg2]
  · rw [show u ^ 6 = (u ^ 2) ^ 2 * u ^ 2 by ring, hu, hs2, hs]
    field_simp
end GlobalTheory.ThLoc.GoodTwo.HalfW
