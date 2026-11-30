-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_TermC_proof_fec65c106b2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:02.248539+00:00
-- url     : https://prove2.me/submissions/2135501a-6c3b-493d-9c0b-abcd8dcdfe47

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_e6.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PFlagVandermondeHomogeneous
import Definitions.hex_40.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTermC
import Theorems.hex_42.hex_71.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_exists_intFl_eq_one_efb938c0ce1e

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
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace TermC
theorem _root_.solution (h₁ : HeightLimitIdentity.Statement) : TermC.Statement := by
  intro d S h82 hfl B0 A0 b0 hA hb hF
  obtain ⟨Q, hQ, hQ1⟩ := exists_intFl_eq_one d
  have e := h₁ d S h82 hfl B0 A0 b0 hA hb (tau0 S) Q hQ hQ1
  have hv : S.vol ≠ 0 := S.vol_pos.ne'
  have hval : (d.j : ℝ) * A0 + (d.N : ℝ) * b0 = -S.hB B0 := by
    rw [e, hF.1 (tau0 S) Q hQ, hQ1]
    field_simp
    push_cast
    ring
  rw [hval, abs_neg]
  exact hF.2
end TermC
end GroundTheory.Heights₂.Heights.TheoremB
