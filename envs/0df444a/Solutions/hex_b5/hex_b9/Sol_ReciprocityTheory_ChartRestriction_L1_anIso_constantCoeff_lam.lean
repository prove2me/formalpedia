-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.anIso_constantCoeff_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:41:23.95713+00:00
-- url     : https://prove2.me/submissions/f340f41d-d627-424e-a48a-be21bd084b0c

import Mathlib
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
import Definitions.hex_4e.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnIso
import Theorems.hex_5b.hex_b0.Thm_ReciprocityTheory_ChartRestriction_L1_anIso_constantCoeff_dblInt
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (e : PowerSeries K) (s2 : K) :
    PowerSeries.constantCoeff (C.lam e s2) = 0 := by
  simp [C.lam, anIso_constantCoeff_dblInt]
end ReciprocityTheory.ChartRestriction.L1
