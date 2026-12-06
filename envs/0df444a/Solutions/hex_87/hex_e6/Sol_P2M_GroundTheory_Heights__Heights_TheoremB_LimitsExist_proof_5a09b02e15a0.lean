-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_LimitsExist_proof_5a09b02e15a0
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:36:42.10301+00:00
-- url     : https://prove2.me/submissions/39d86953-4f09-4924-a102-a1536fde788e

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_ce.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PLimitsExist
import Theorems.hex_83.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_combo_tendsto_4dd06e261bd7
import Theorems.hex_97.hex_95.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_homDecomp_exists_15f4a9058557
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
theorem solution (h82 : HeightSumIdentity.Statement) (hpair : ShTotInvertiblePair.Statement)
    (hsum : RestSummable.Statement) : LimitsExist.Statement := by
  intro d S hin B0
  obtain ⟨F1, F2, hF1, hF2, hdet⟩ := hpair d S.f_pos
  obtain ⟨Q1, hQ1⟩ := homDecomp_exists hF1
  obtain ⟨Q2, hQ2⟩ := homDecomp_exists hF2
  obtain ⟨L1, h1⟩ := combo_tendsto h82 hsum S hin B0 F1 Q1 hQ1
  obtain ⟨L2, h2⟩ := combo_tendsto h82 hsum S hin B0 F2 Q2 hQ2
  have hdetR : (shSum d F1 : ℝ) * (totSum d F2 : ℝ) - (totSum d F1 : ℝ) * (shSum d F2 : ℝ) ≠ 0 := by
    exact_mod_cast hdet
  refine ⟨((totSum d F2 : ℝ) * L1 - (totSum d F1 : ℝ) * L2) /
      ((shSum d F1 : ℝ) * (totSum d F2 : ℝ) - (totSum d F1 : ℝ) * (shSum d F2 : ℝ)),
    ((shSum d F1 : ℝ) * L2 - (shSum d F2 : ℝ) * L1) /
      ((shSum d F1 : ℝ) * (totSum d F2 : ℝ) - (totSum d F1 : ℝ) * (shSum d F2 : ℝ)), ?_, ?_⟩
  · refine (((h1.const_mul (totSum d F2 : ℝ)).sub (h2.const_mul (totSum d F1 : ℝ))).div_const
      _).congr (fun B => ?_)
    rw [div_eq_iff hdetR]
    ring
  · refine (((h2.const_mul (shSum d F1 : ℝ)).sub (h1.const_mul (shSum d F2 : ℝ))).div_const
      _).congr (fun B => ?_)
    rw [div_eq_iff hdetR]
    ring
