-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_bij__df7969f362db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:37:53.431528+00:00
-- url     : https://prove2.me/submissions/1f54f46b-e316-4f4c-8e57-b914ed6583fe

import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
import Theorems.hex_0b.hex_63.Thm_P2M_Formalism_BasicNotions_Examples__NZ_mem_Qsp_iff_badb1421beae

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
variable {μ : D.what₂.Tup} (s : EE →ₗ[ℂ] S.Amb μ) (hs : ∀ y, S.iota μ (s y) = y)
  (hV : ∀ y, s y ∈ S.V0 μ) (hU : ∀ y, ∀ u ∈ S.Usp μ, inner ℂ u (s y) = 0)
  (hiso : ∀ y z, inner ℂ (s y) (s z) = inner ℂ y z)
include hs hV hU
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : Function.Bijective (S.iotaQ μ) := by
  refine ⟨fun a b h => Subtype.ext ?_, fun y => ⟨⟨s y, (mem_Qsp_iff S s hs hV hU _).mpr (by rw [hs])⟩, hs y⟩⟩
  rw [(mem_Qsp_iff S s hs hV hU _).mp a.2, (mem_Qsp_iff S s hs hV hU _).mp b.2]
  exact congrArg s h
end Formalism.BasicNotions.Examples₂.NZ
