-- Prove2me | solution 2 for GlobalTheory.KapSplitNorm.norm_iota_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:55.408841+00:00
-- url     : https://prove2.me/submissions/c82e9980-0b9c-4cb4-a240-7f7475016a31

import Mathlib
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ComplexPadicNormKappaSplitPrime
import Theorems.hex_ce.hex_06.Thm_GlobalTheory_KapSplitNorm_norm_le_one_of_isIntegral
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory GlobalTheory.KapSplitNorm
namespace GlobalTheory.KapSplitNorm
theorem _root_.solution (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (z : ℂ) (hz : IsIntegral ℤ z) : ‖ι z‖ ≤ 1 :=
  norm_le_one_of_isIntegral (by
    convert map_isIntegral_int (ι : ℂ →+* ℂ_[q]) hz using 1 <;> first | exact Subsingleton.elim _ _ | rfl)
end GlobalTheory.KapSplitNorm
