-- Prove2me | solution 1 for PI.LocHaarRRW.memO_of_integral_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:31:29.58638+00:00
-- url     : https://prove2.me/submissions/ddbe1892-f833-4bcd-a194-24791a883a6c

import Mathlib
import Definitions.hex_3c.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalHaarSubgroup_ExistsHaarOfSubgroup
import Theorems.hex_2c.hex_6e.Thm_PI_LocHaarRRW_memO_of_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel MeasureTheory Topology Polynomial
open PI PI.LocHaarRRW
variable {K V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CharZero K] [CommRing V] [Algebra K V]
namespace PI.LocHaarRRW
theorem _root_.solution [Nontrivial V] {y : K} (h : IsIntegral 𝒪[K] (algebraMap K V y)) :
    y ∈ 𝒪[K] :=
  memO_of_integral ((isIntegral_algebraMap_iff (algebraMap K V).injective).1 h)
end PI.LocHaarRRW
