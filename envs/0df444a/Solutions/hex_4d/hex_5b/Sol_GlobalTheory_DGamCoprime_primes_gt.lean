-- Prove2me | solution 1 for GlobalTheory.DGamCoprime.primes_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:34:15.245138+00:00
-- url     : https://prove2.me/submissions/045dff11-e612-41b2-8ca3-acc8c24bf483

import Mathlib
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
import Theorems.hex_25.hex_39.Thm_GlobalTheory_DGamCoprime_two_f_N_le
import Theorems.hex_b9.hex_38.Thm_GlobalTheory_DGamCoprime_one_le_b
import Theorems.hex_e0.hex_7a.Thm_GlobalTheory_DGamCoprime_f_mul_m_le
import Theorems.hex_4d.hex_63.Thm_GlobalTheory_DGamCoprime_q_le_sqrt_b
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.DGamCoprime
variable {D : D7} (L : SizeData₂ D)
namespace GlobalTheory.DGamCoprime
theorem _root_.solution (hS : SizesAt L) (hT : L.TuGe) :
    (∀ u, 2 * D.R.f * D.R.N D.R.m + 1 < (D.mem u).A.T) ∧
    (∀ a, 2 * D.R.f * D.R.N D.R.m + 1 < D.host.g a) ∧
    2 * D.R.f * D.R.N D.R.m + 1 < D.host.q ∧ 2 * D.R.f * D.R.N D.R.m + 1 < D.host.d := by
  obtain ⟨-, -, -, hK, -, hC, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hG, -⟩ := hS
  have h0 := two_f_N_le D.R (f_mul_m_le L hK)
  obtain ⟨hq, hd⟩ := D.host.qd_big
  have hq' : 2 * D.R.f * D.R.N D.R.m + 1 < D.host.q := by omega
  have hd' : 2 * D.R.f * D.R.N D.R.m + 1 < D.host.d := by omega
  have hs := q_le_sqrt_b L hC (by omega) (by omega)
  have hb := one_le_b L
  have hsb : Real.sqrt L.sc.b ≤ L.sc.b := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hqb : (D.host.q : ℝ) ≤ L.sc.b := hs.trans hsb
  refine ⟨fun u => ?_, fun a => ?_, hq', hd'⟩
  · have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
    have h1 : L.sc.b ^ (1 : ℝ) ≤ L.sc.b ^ ((D.R.m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith)
    rw [Real.rpow_one] at h1
    have : (D.host.q : ℝ) ≤ ((D.mem u).A.T : ℝ) := hqb.trans (h1.trans (hT u))
    have : D.host.q ≤ (D.mem u).A.T := by exact_mod_cast this
    omega
  · have hk : (1 : ℝ) ≤ D.R.k := by
      have := D.R.m_add_three_le_k
      exact_mod_cast (show 1 ≤ D.R.k by omega)
    have h1 : L.sc.b ≤ (D.R.k : ℝ) * L.sc.b := by nlinarith
    have h2 : (D.R.k : ℝ) * L.sc.b ≤ ((D.R.k : ℝ) * L.sc.b) ^ 8 := le_self_pow₀ (hb.trans h1) (by norm_num)
    have : (D.host.q : ℝ) ≤ (D.host.g a : ℝ) := hqb.trans (h1.trans (h2.trans (hG a a).1))
    have : D.host.q ≤ D.host.g a := by exact_mod_cast this
    omega
end GlobalTheory.DGamCoprime
