-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.RhoH.fP_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:20:43.527066+00:00
-- url     : https://prove2.me/submissions/7bf5d334-abfc-456d-a0f4-4371165e925d

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_08.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupFamilyZariskiDense
import Definitions.hex_d8.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRhoF
import Theorems.hex_00.hex_ff.Thm_PositivityTheory_Rg_Sw_Glob_RhoH_evX_eq_zero
import Theorems.hex_ca.hex_63.Thm_PositivityTheory_Rg_Sw_Glob_RhoH_gs_ne_zero
import Theorems.hex_f9.hex_2f.Thm_Formalism_FrobeniusOrbits_Cond_gs_ne_zero
import Theorems.hex_67.hex_97.Thm_ReciprocityTheory_ReducedBases_T2_gs_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.RhoH
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.RhoH
theorem _root_.solution {m : ℕ} (c : ℝ) {P Q : PX m n} (h : fP c P = fP c Q) : P = Q := by
  have h0 : P - Q = 0 := by
    apply evX_eq_zero
    intro u
    have := congrFun h u
    unfold fP at this
    have h2 := mul_right_cancel₀ (gs_ne_zero c u) this
    unfold evX at h2 ⊢
    rw [map_sub, h2, sub_self]
  exact sub_eq_zero.1 h0
end PositivityTheory.Rg.Sw.Glob.RhoH
