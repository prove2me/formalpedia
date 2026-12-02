-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pc_VV_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:55:25.15015+00:00
-- url     : https://prove2.me/submissions/eac69261-fe17-4cbd-9e45-95c21a2be40e

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_65.hex_74.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Loss_pc_X__le_7e6f7a9d9e08
import Theorems.hex_e4.hex_6b.Thm_UpperTheory_even_addOrderOf_hP_of_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
variable {X K Cr}
variable (X K Cr)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (p : ℕ) (h : NoGain X K Cr p) :
    G.VV X K (G.aL L) (G.bL L) p = ∅ := by
  classical
  unfold G.VV
  rw [if_neg]
  rintro ⟨hc, hs⟩
  obtain ⟨hpp, hpX, hc0, hord, hband⟩ := hc
  rcases h with ⟨-, -, h | h | h⟩ | h | h | h
  · exact absurd hord (not_le.2 h)
  · obtain ⟨hp0, i, hi, hab⟩ := h
    refine hband hp0 ⟨hp0, hpX, i, hi, ?_, ?_⟩
    · have := (abs_le.1 hab).1
      nlinarith
    · have := (abs_le.1 hab).2
      nlinarith
  · exact absurd hs (not_le.2 h.2)
  · have := pc_X'_le L
    linarith
  · exact h (Or.inl hc0)
  · exact (Nat.not_odd_iff_even.2 (UpperTheory.even_addOrderOf_hP_of_pow_le.2 D L p hord)) h.2.1
end Formalism.L2.GlobalTheoryTheory.Loss
