-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.mem_basicOpen_of_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:50.177217+00:00
-- url     : https://prove2.me/submissions/35c44344-50cc-4d13-b3c3-670e3865f763

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution {T Z : Scheme.{0}} (γ : T ⟶ Z) (W : Z.Opens) (z : Z)
    (hz : z ∈ closure (Set.range γ)) (hW : z ∈ W) (u v : Γ(Z, W))
    (h : γ.app W v * γ.app W u = 1) : z ∈ Z.basicOpen v := by
  by_contra hv
  rw [Scheme.mem_basicOpen Z v z hW] at hv
  have h1 : z ∈ Z.basicOpen (1 - v * u) := by
    rw [Scheme.mem_basicOpen Z _ z hW, map_sub, map_one, map_mul]
    exact (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left
      fun h ↦ hv (isUnit_of_mul_isUnit_left h)
  obtain ⟨_, h2, t, rfl⟩ := mem_closure_iff.1 hz _ (Z.basicOpen (1 - v * u)).isOpen h1
  have h3 : t ∈ γ ⁻¹ᵁ Z.basicOpen (1 - v * u) := h2
  rw [Scheme.preimage_basicOpen, map_sub, map_one, map_mul, h, sub_self,
    Scheme.basicOpen_zero] at h3
  exact h3
end GlobalTheory.BasicOpenLocalExtension
