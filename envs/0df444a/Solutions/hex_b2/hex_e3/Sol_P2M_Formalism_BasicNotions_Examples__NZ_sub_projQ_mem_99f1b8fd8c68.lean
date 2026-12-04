-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_sub_projQ_mem_99f1b8fd8c68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:36:34.700915+00:00
-- url     : https://prove2.me/submissions/f55f07f4-cb99-4cfb-a945-6cd3dc52db5b

import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
import Theorems.hex_3e.hex_c3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_unipotentSpace_le_baseSubspace_4e319e27e6aa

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
theorem _root_.solution (μ) {x : S.Amb μ} (hx : x ∈ S.V0 μ) : x - (S.Qsp μ).starProjection x ∈ S.Usp μ := by
  set u := (S.Usp μ).starProjection x with hu
  have huU : u ∈ S.Usp μ := Submodule.starProjection_apply_mem _ _
  have hq : x - u ∈ S.Qsp μ :=
    ⟨Submodule.sub_mem _ hx (unipotentSpace_le_baseSubspace S μ huU), Submodule.sub_starProjection_mem_orthogonal x⟩
  have hp : (S.Qsp μ).starProjection x = x - u := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hq fun w hw => ?_
    rw [sub_sub_cancel]
    exact Submodule.inner_right_of_mem_orthogonal huU hw.2
  rw [hp, sub_sub_cancel]
  exact huU
end Formalism.BasicNotions.Examples₂.NZ
