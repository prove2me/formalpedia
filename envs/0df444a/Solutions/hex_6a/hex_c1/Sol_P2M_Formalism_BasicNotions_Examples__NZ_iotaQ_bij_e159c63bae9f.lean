-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_bij_e159c63bae9f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:27:34.90461+00:00
-- url     : https://prove2.me/submissions/5f6bbd39-54c4-40cd-836a-3e70909e5765

import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
import Theorems.hex_79.hex_12.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inj_of_iso_599a76180782
import Theorems.hex_8b.hex_50.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Qsp_top_f7036ba3d27e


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
theorem _root_.solution {μ} (he : S.eOp μ = LinearMap.id)
    (hiso : ∀ x y, inner ℂ (S.iota μ x) (S.iota μ y) = inner ℂ x y)
    (hs : Function.Surjective (S.iota μ)) : Function.Bijective (S.iotaQ μ) := by
  have hi := inj_of_iso S hiso
  refine ⟨fun a b h => Subtype.ext (hi h), fun y => ?_⟩
  obtain ⟨z, rfl⟩ := hs y
  exact ⟨⟨z, by rw [Qsp_top S he hi]; trivial⟩, rfl⟩
end Formalism.BasicNotions.Examples₂.NZ
