-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_adj_67cbf3369c74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:27:32.28676+00:00
-- url     : https://prove2.me/submissions/1007234d-fb9e-4013-a1af-24c44a558d6f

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
    (hs : Function.Surjective (S.iota μ)) : S.iotaQ μ ∘ₗ LinearMap.adjoint (S.iotaQ μ) = LinearMap.id := by
  have hi := inj_of_iso S hiso
  ext x
  refine ext_inner_right ℂ fun y => ?_
  obtain ⟨z, rfl⟩ := hs y
  have hz : z ∈ S.Qsp μ := by rw [Qsp_top S he hi]; trivial
  show inner ℂ (S.iota μ (LinearMap.adjoint (S.iotaQ μ) x : S.Amb μ)) (S.iota μ z) = inner ℂ x (S.iota μ z)
  rw [hiso]
  have h1 : inner ℂ (LinearMap.adjoint (S.iotaQ μ) x) (⟨z, hz⟩ : S.Qsp μ) =
      inner ℂ x (S.iotaQ μ ⟨z, hz⟩) := LinearMap.adjoint_inner_left _ _ _
  exact h1
end Formalism.BasicNotions.Examples₂.NZ
