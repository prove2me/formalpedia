-- Prove2me | solution 1 for GlobalTheory.CovTop.WtShape.one_le_nWn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-11T05:00:40.001201+00:00
-- url     : https://prove2.me/submissions/665ca157-8d7d-4b27-a4d8-9cb1aa85dc13

import Mathlib
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_fa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorCast
import Definitions.hex_41.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterPrecisionLeLengthAndRank
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.WtShape
namespace GlobalTheory.CovTop.WtShape
theorem _root_.solution (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (T : ParamsT D L P) : 1 ≤ T.nWn := by
  refine le_trans ?_ T.nW_lo.1
  have hf : 0 < D.R.f := by unfold Ranks.f Ranks.n; have := And.intro (Nat.one_le_two_pow (n := D.R.e)) (show 0 < D.R.ord by positivity); omega
  have hr : 0 < D.R.r := by unfold Ranks.r; have := D.R.two_le_m; omega
  exact Nat.mul_pos (Nat.mul_pos hf hr) (Nat.succ_pos _)
end GlobalTheory.CovTop.WtShape
