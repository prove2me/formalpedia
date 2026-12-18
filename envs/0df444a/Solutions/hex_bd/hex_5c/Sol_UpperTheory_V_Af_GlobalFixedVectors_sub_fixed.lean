-- Prove2me | solution 1 for UpperTheory.V.Af.GlobalFixedVectors.sub_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T11:03:43.185594+00:00
-- url     : https://prove2.me/submissions/59224794-99d2-4b32-b2e8-f6e1f8534cbd

import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_bc.hex_3c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SubgroupFixed
import Definitions.hex_ce.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GlobFixed
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_fd.hex_4d.Thm_UpperTheory_Reformulated_B_SubgroupFixed_sub_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Filter Topology Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.GlobalFixedVectors
namespace UpperTheory.V.Af.GlobalFixedVectors
theorem _root_.solution {Γ X V : Type} [Group Γ] [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ Γ X) (hσ : σ.IsIrreducible) (τ : Representation ℂ Γ V)
    (h : ⨆ f : {f : X →ₗ[ℂ] V // ∀ g v, f (σ g v) = τ g (f v)}, LinearMap.range f.1 = ⊤)
    (W : Submodule ℂ V) (hW : ∀ g, ∀ v ∈ W, τ g v ∈ W) (h0 : W ≠ ⊥) (K : Subgroup Γ) (hK : HasFixed σ K) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ u ∈ K, τ u v = v :=
  _root_.UpperTheory.Reformulated.B.SubgroupFixed.sub_fixed σ hσ τ h W hW h0 K hK
end UpperTheory.V.Af.GlobalFixedVectors
