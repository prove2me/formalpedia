-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.eW_sim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:23:43.746348+00:00
-- url     : https://prove2.me/submissions/8cfc9411-29c0-4bbf-8542-2984153ee38e

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_3d.hex_e5.Thm_Formalism_L2_Th1_E_TransW_norm_root
import Theorems.hex_eb.hex_7e.Thm_Formalism_L2_Th1_E_TransW_inW_const_mul
import Theorems.hex_da.hex_20.Thm_Formalism_L2_Th1_E_TransW_opU_add_lattice
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Th1_F_altEInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open Formalism.L2.Th1.E.TransW
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l L ι W}
variable (l L ι W)
namespace Formalism.L2.Th1.E.TransW
theorem _root_.solution (a b : ℂ) (M : ℕ) (hM : 0 < M) (hb : (M : ℂ) * b ∈ L.lattice)
    (hab : a - b ∈ L.lattice) : Sim (eW l L ι W a) (eW l L ι W b) := by
  obtain ⟨k, hk⟩ := Formalism.L2.Th1.F.altEInt L ((M : ℂ) * b) (a - b) hb hab
  have hh : Formalism.L2.Th1.F.herm L ((M : ℂ) * b) (a - b)
      = ((M : ℝ) : ℂ) * Formalism.L2.Th1.F.herm L b (a - b) := by
    unfold Formalism.L2.Th1.F.herm
    push_cast
    ring
  have halt : (M : ℝ) * Formalism.L2.Th1.F.altE L b (a - b) = k := by
    rw [← hk]
    unfold Formalism.L2.Th1.F.altE
    rw [hh, Complex.im_ofReal_mul]
  have halt' : (M : ℂ) * (Formalism.L2.Th1.F.altE L b (a - b) : ℂ) = (k : ℂ) := by
    exact_mod_cast halt
  set c := (Complex.exp (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L b (a - b) : ℂ)))⁻¹ *
    Formalism.L2.Th1.F.semiChar L (a - b) with hc
  have hs2 : Formalism.L2.Th1.F.semiChar L (a - b) ^ 2 = 1 := by
    unfold Formalism.L2.Th1.F.semiChar
    split_ifs <;> norm_num
  have he : Complex.exp (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L b (a - b) : ℂ)) ^ (2 * M)
      = 1 := by
    rw [← Complex.exp_nat_mul]
    have h2 : ((2 * M : ℕ) : ℂ) * (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L b (a - b) : ℂ))
        = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      linear_combination (-2 * (Real.pi : ℂ) * Complex.I) * halt'
    rw [h2, Complex.exp_int_mul_two_pi_mul_I]
  have hc1 : c ^ (2 * M) = 1 := by
    rw [hc, mul_pow, inv_pow, he, inv_one, one_mul, pow_mul, hs2, one_pow]
  have hop : opU L a (sgStar L) = fun z => c * opU L b (sgStar L) z := by
    have h := opU_add_lattice L b (a - b) hab
    rw [show b + (a - b) = a by ring] at h
    exact h
  refine ⟨ι c, norm_root (l := l) (ι := ι) (by positivity) hc1, ?_⟩
  unfold eW
  rw [hop, inW_const_mul]
end Formalism.L2.Th1.E.TransW
