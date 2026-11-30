-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_Fb_li_e8ab3baa2e7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:43:31.459015+00:00
-- url     : https://prove2.me/submissions/cb0f89e2-aca7-4b1e-a3de-298610caff05

import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Definitions.hex_8a.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevK
import Theorems.hex_e6.hex_7f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_EV_ne_ec79addb10a7
import Theorems.hex_65.hex_6d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_624c24228979


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0) (C : Type) [Fintype C] [DecidableEq C]
variable (v0 : Fin P.nV)
include v0
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : LinearIndependent Kf (Fb P hp C) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha c
  have h1 := congrFun (congrFun ha c) (standardTuple P)
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single c] at h1
  · change a c • (if c = c then valE P hp (standardTuple P) else 0) = 0 at h1
    rw [if_pos rfl, value_standardTuple P hp v0] at h1
    exact (smul_eq_zero.mp h1).resolve_right (EV_ne P)
  · intro c' _ hc'
    show a c' • (if c = c' then valE P hp (standardTuple P) else 0) = 0
    rw [if_neg (Ne.symm hc'), smul_zero]
  · intro h; exact absurd (Finset.mem_univ c) h
end Formalism.BasicNotions.Examples₂.NZ
