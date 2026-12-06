-- Prove2me | solution 1 for GlobalTheory.BigTop.Fun.RamSum.le_PPF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:47.299624+00:00
-- url     : https://prove2.me/submissions/f45374d7-7965-4071-8bcb-65ee92b0cb26

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsSeventhEstimate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.RamSum
namespace GlobalTheory.BigTop.Fun.RamSum
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
    (O : FunData K Df) {C b : ℝ} (hC : 42 ≤ C) (hb : 1 ≤ b) (hf : 1 ≤ O.f) (hn : 1 ≤ O.nr) (h1 : 1 ≤ O.g1) (h2 : 1 ≤ O.g2)
    (h3 : 1 ≤ O.pd) (h4 : 1 ≤ O.pd') (h5 : O.dE ≠ 0) : 42 * (O.f * Real.log b) ≤ O.PPF C b := by
  have hf' : (1 : ℝ) ≤ O.f := by exact_mod_cast hf
  have hn' : (1 : ℝ) ≤ O.nr := by exact_mod_cast hn
  have h1' : (1 : ℝ) ≤ O.g1 := by exact_mod_cast h1
  have h2' : (1 : ℝ) ≤ O.g2 := by exact_mod_cast h2
  have h3' : (1 : ℝ) ≤ O.pd := by exact_mod_cast h3
  have h4' : (1 : ℝ) ≤ O.pd' := by exact_mod_cast h4
  have h5' : (1 : ℝ) ≤ |(O.dE : ℝ)| := by exact_mod_cast Int.one_le_abs h5
  have hl : 0 ≤ Real.log b := Real.log_nonneg hb
  have e1 : Real.log b ≤ Real.log (b * O.nr * O.g1 * O.g2 * O.pd * O.pd' * |(O.dE : ℝ)|) := by
    refine Real.log_le_log (by linarith) ?_
    calc b = b * 1 * 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have e2 : (O.f : ℝ) ≤ (O.f : ℝ) ^ 2 := le_self_pow₀ hf' two_ne_zero
  have e3 : (1 : ℝ) ≤ (O.nr : ℝ) ^ 6 := one_le_pow₀ hn'
  unfold FunData.PPF
  calc 42 * (O.f * Real.log b) = 42 * O.f * 1 * Real.log b := by ring
    _ ≤ _ := by gcongr
end GlobalTheory.BigTop.Fun.RamSum
