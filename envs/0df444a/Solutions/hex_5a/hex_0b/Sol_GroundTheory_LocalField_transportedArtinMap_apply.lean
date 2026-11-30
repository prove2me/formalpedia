-- Prove2me | solution 1 for GroundTheory.LocalField.transportedArtinMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:11.353131+00:00
-- url     : https://prove2.me/submissions/426455b0-347c-491c-92de-dc84d3033270

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Theorems.hex_b5.hex_86.Thm_GroundTheory_LocalField_galTransport_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] [IsSepClosure K Ω]
  [IsSepClosure K' Ω']
  (e : K ≃+* K') (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y)
  (ε : Ω ≃+* Ω') (hε : ∀ x : K, ε (algebraMap K Ω x) = algebraMap K' Ω' (e x))
omit [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
namespace GroundTheory.LocalField
theorem _root_.solution (x' : K'ˣ) {y : Ω} (hy : y ∈ maximalAbelianExtension K Ω) :
    ((transportedArtinMap K Ω e ε hε x'
      ⟨ε y, (mem_maximalAbelianExtension_transport_iff e ε hε).2 hy⟩ :
        maximalAbelianExtension K' Ω') : Ω') =
      ε ((localArtinMap K Ω (Units.map e.symm.toRingHom.toMonoidHom x') ⟨y, hy⟩ :
        maximalAbelianExtension K Ω) : Ω) := by
  have h := galTransport_apply e (maximalAbelianExtensionTransport e ε hε)
    (maximalAbelianExtensionTransport_algebraMap e ε hε)
    (localArtinMap K Ω (Units.map e.symm.toRingHom.toMonoidHom x')) ⟨y, hy⟩
  exact congrArg Subtype.val h
end GroundTheory.LocalField
