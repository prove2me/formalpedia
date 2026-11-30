-- Prove2me | solution 1 for GlobalTheory.DGamCoprime.q_le_sqrt_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:38:43.736646+00:00
-- url     : https://prove2.me/submissions/401940ae-bc12-4425-b48e-db048eb1b936

import Mathlib
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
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
theorem _root_.solution (h : SizeCond L) (hd : 0 < D.host.d) (hq : 0 < D.host.q) :
    (D.host.q : ℝ) ≤ Real.sqrt L.sc.b := by
  unfold SizeCond at h
  have hd' : (1 : ℝ) ≤ D.host.d := by exact_mod_cast hd
  have hq' : (1 : ℝ) ≤ D.host.q := by exact_mod_cast hq
  have ht : (1 : ℝ) ≤ D.R.t := by
    have := D.R.three_m_lt_t
    exact_mod_cast (show 1 ≤ D.R.t by omega)
  have c1 : (D.host.q : ℝ) ≤ szCond L := by
    unfold szCond
    calc (D.host.q : ℝ) = 1 * D.host.q * 1 := by ring
      _ ≤ (D.host.QS : ℝ) * D.host.q * D.host.d := by gcongr; exact_mod_cast D.host.QS_pos
  have c2 : szCond L ≤ szCond L ^ 36 := le_self_pow₀ (hq'.trans c1) (by norm_num)
  have c3 : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 150 := one_le_pow₀ ht
  have c4 : 0 ≤ szCond L ^ 36 := by linarith
  nlinarith
end GlobalTheory.DGamCoprime
