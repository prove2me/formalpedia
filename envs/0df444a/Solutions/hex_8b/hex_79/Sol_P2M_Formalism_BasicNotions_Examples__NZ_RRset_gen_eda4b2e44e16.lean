-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_RRset_gen_eda4b2e44e16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:40:24.420558+00:00
-- url     : https://prove2.me/submissions/93e35567-44e9-431f-839d-205a1143e6a1

import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
import Theorems.hex_b2.hex_e3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sub_projQ_mem_99f1b8fd8c68

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (μ) : S.RRset μ = S.iota μ '' ((S.Mtilde μ).carrier ∩ (S.V0 μ : Set (S.Amb μ))) := by
  unfold RowSide.RRset RowSide.LamSet
  rw [Set.image_image]
  refine Set.image_congr fun x hx => ?_
  have h : S.iota μ (x - (S.Qsp μ).starProjection x) = 0 := (sub_projQ_mem S μ hx.2).2
  rw [map_sub, sub_eq_zero] at h
  exact h.symm
end Formalism.BasicNotions.Examples₂.NZ
