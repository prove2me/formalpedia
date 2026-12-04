-- Prove2me | solution 1 for Formalism.L2.KerInert.K2.second_kernel_nonzero_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:40:03.29815+00:00
-- url     : https://prove2.me/submissions/28393d13-c500-4a73-8716-40ffa653aeed

import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Theorems.hex_e2.hex_67.Thm_Formalism_L2_KerInert_K2_kernel_of_smul
import Theorems.hex_33.hex_be.Thm_Formalism_L2_KerInert_K2_body_of_span
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K2
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
namespace Formalism.L2.KerInert.K2
theorem _root_.solution : K2OfAgreements := by
  intro D p _ X Y R hC hR hS hRd hCl hSer hDel hSp
  have body : K2NonzeroUnit X Y := by
    intro j hj
    obtain ⟨cK, h1, h2, h3, hD⟩ := hDel j hj
    refine ⟨cK, h1, h2, h3, ?_⟩
    intro F hF
    refine body_of_span Y j cK (R.cmp j '' R.Sh j) ?_ F (hSp j hj hF)
    rintro _ ⟨x, hx, rfl⟩ c' L' hL
    rw [hC j hj x, hRd j hj _ c' L' hL, hR j hj x, hS j hj x hx, map_sum]
    rw [← Equiv.sum_comp (R.e j), ← Finset.sum_coe_sort (Y.Rep j)]
    refine Finset.sum_congr rfl fun La _ => ?_
    rw [map_smulₛₗ, map_inv₀, map_natCast, hCl j hj La, hD La x hx c' L' hL,
      kernel_of_smul p X Y j La.1 (c', L') _ (hSer j hj La.1 La.2 c' L' hL), mul_smul]
  refine ⟨body, fun j hj => ?_⟩
  obtain ⟨cK, h1, h2, _, h⟩ := body j hj
  exact ⟨cK, h1, h2, h⟩
end Formalism.L2.KerInert.K2
