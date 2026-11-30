-- Prove2me | solution 1 for Formalism.L2.Th1.F2.theta0_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:48:18.116246+00:00
-- url     : https://prove2.me/submissions/963ebef6-3e87-4c7b-b598-4cc0c9738e71

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_e6.hex_d0.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne
import Theorems.hex_ec.hex_e5.Thm_Formalism_L2_Th1_F2_eq_all
import Theorems.hex_2f.hex_82.Thm_P2M_Formalism_L2_Th1_F2_exp_pi_int__7724209fe6c3
import Theorems.hex_d2.hex_24.Thm_Formalism_L2_Th1_F2_altE_right
import Theorems.hex_69.hex_a3.Thm_Formalism_L2_Th1_F2_exists_char
import Theorems.hex_3d.hex_16.Thm_Formalism_L2_Th1_F2_cm_sign_eq_one_or_neg_one
import Theorems.hex_8d.hex_f8.Thm_Formalism_L2_Th1_F2_fe_of_isTheta0
import Theorems.hex_82.hex_03.Thm_Formalism_L2_Th1_F_IsogenySigmaQuotient_semiChar_sq
import Theorems.hex_24.hex_52.Thm_Formalism_L2_Th1_F_ModifiedSigmaBounds_semiChar_sq
import Theorems.hex_25.hex_e7.Thm_Formalism_L2_Th1_F_PeriodLatticeBasisLemmas_semiChar_sq
import Theorems.hex_4d.hex_10.Thm_Formalism_L2_Th1_F_SigmaAdditionFormula_semiChar_sq
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Th1_F_altEInt
import Theorems.hex_dd.hex_e7.Thm_Formalism_L2_Th1_F_sgStarBasic
import Theorems.hex_32.hex_32.Thm_Formalism_L2_Th1_F_th0Line
import Theorems.hex_b7.hex_8a.Thm_Formalism_L2_Th1_F_thetaLine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
namespace Formalism.L2.Th1.F2
theorem _root_.solution (d : ℕ) (L : PeriodPair) :
    ∃ ω₀ ∈ L.lattice, ∀ G, IsTheta0 d L.lattice.toAddSubgroup G → ω₀ / 2 ∉ L.lattice ∧ G = F.th0 L (ω₀ / 2) := by
  obtain ⟨ω₀, h0, c1, c2⟩ := exists_char L _ _ (cm_sign_eq_one_or_neg_one d L.lattice.toAddSubgroup L.ω₁) (cm_sign_eq_one_or_neg_one d L.lattice.toAddSubgroup L.ω₂)
  refine ⟨ω₀, h0, fun G hG => ?_⟩
  have hall := eq_all L ω₀ G (fun z => by rw [c1]; exact fe_of_isTheta0 d L G hG _ L.ω₁_mem_lattice z)
    (fun z => by rw [c2]; exact fe_of_isTheta0 d L G hG _ L.ω₂_mem_lattice z)
  have hhalf : ω₀ / 2 ∉ L.lattice := by
    intro hh
    have hline := F.thetaLine L G hG.1 (fun ω hω z => by
      obtain ⟨k, hk⟩ := F.altEInt L ω (ω₀ / 2) hω hh
      have hE : F.altE L ω ω₀ = ((2 * k : ℤ) : ℝ) := by
        have : ω₀ = ((2 : ℤ) : ℂ) * (ω₀ / 2) + ((0 : ℤ) : ℂ) * 0 := by push_cast; ring
        rw [this, altE_right, hk]; push_cast; ring
      have hc : F.thetaZeroCharacter L ω₀ ω = F.semiChar L ω := by
        unfold F.thetaZeroCharacter
        rw [hE, exp_pi_int', zpow_mul]
        norm_num
      unfold F.opU
      rw [hall ω hω z, hc]
      have hexp : ee L z ω * Complex.exp (-(Real.pi : ℂ) * F.herm L z ω - (Real.pi : ℂ) * F.herm L ω ω / 2) = 1 := by
        unfold ee
        rw [← Complex.exp_add]
        convert Complex.exp_zero using 2
        ring
      linear_combination (F.semiChar L ω * F.semiChar L ω * G z) * hexp + G z * semiChar_sq L ω)
    obtain ⟨c, hc⟩ := hline
    have h1 := hG.2.2
    rw [hc 0, ((F.sgStarBasic L).2.2.1 0).mpr (zero_mem _), mul_zero] at h1
    exact zero_ne_one h1
  refine ⟨hhalf, ?_⟩
  funext z
  have := F.th0Line L ω₀ G h0 hhalf hG.1 hall z
  rw [this, hG.2.2, one_mul]
end Formalism.L2.Th1.F2
