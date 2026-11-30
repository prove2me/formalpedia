-- Prove2me | solution 1 for GlobalTheory.Mass.nonempty_stabAt_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:16:22.191798+00:00
-- url     : https://prove2.me/submissions/fca79488-149a-4d4a-b481-32fbe398225c

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
variable {G : Type} [Group G]
variable {Γ K K' : Subgroup G}
variable {G' : Type} [Group G'] (π : G →* G') (Γ : Subgroup G) (L : Subgroup G')
namespace GlobalTheory.Mass
theorem _root_.solution (hΓ : Set.InjOn π Γ) (g : G) :
    Nonempty (stabAt Γ (L.comap π) g ≃ stabAt (Γ.map π) L (π g)) := by
  refine ⟨Equiv.ofBijective (fun x => ⟨⟨π x.1, x.1, x.1.2, rfl⟩, ?_⟩) ⟨fun x y e => ?_, ?_⟩⟩
  · have h : π (g⁻¹ * x.1 * g) ∈ L := x.2
    rwa [map_mul, map_mul, map_inv] at h
  · exact Subtype.ext (Subtype.ext (hΓ x.1.2 y.1.2 (congrArg (fun z => z.1.1) e)))
  · rintro ⟨⟨_, γ, hγ, rfl⟩, h⟩
    refine ⟨⟨⟨γ, hγ⟩, ?_⟩, rfl⟩
    change π (g⁻¹ * γ * g) ∈ L
    rw [map_mul, map_mul, map_inv]
    exact h
end GlobalTheory.Mass
