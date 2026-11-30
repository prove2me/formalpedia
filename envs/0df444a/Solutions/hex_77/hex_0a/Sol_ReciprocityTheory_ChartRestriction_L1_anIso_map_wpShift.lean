-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.anIso_map_wpShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:48:26.595953+00:00
-- url     : https://prove2.me/submissions/35ffcb60-42cc-466f-9ff7-5dcb51d6871b

import Mathlib
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
import Definitions.hex_4e.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnIso
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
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
theorem _root_.solution (e : PowerSeries K) (c : K) :
    PowerSeries.map φ (C.wpShift e c) = C.wpShift (PowerSeries.map φ e) (φ c) := by
  simp only [C.wpShift, map_add, map_one, map_mul, map_pow, map_sub, PowerSeries.map_C,
    PowerSeries.map_X]
end ReciprocityTheory.ChartRestriction.L1
