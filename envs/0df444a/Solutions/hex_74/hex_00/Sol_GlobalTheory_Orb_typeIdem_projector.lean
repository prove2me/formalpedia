-- Prove2me | solution 1 for GlobalTheory.Orb.typeIdem_projector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:59:14.318484+00:00
-- url     : https://prove2.me/submissions/15536d7a-25de-4082-867f-d70cc9de9ef7

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Theorems.hex_69.hex_4e.Thm_GlobalTheory_Orb_conv_typeIdem
import Theorems.hex_4f.hex_08.Thm_GlobalTheory_Orb_smoothOp_typeIdem
import Theorems.hex_fa.hex_3e.Thm_GlobalTheory_Orb_repOp_typeIdem
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.LocGL
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
namespace GlobalTheory.Orb
theorem _root_.solution {G Q W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {K : Subgroup G} (ho : IsOpen (K : Set G))
    (hc : IsCompact (K : Set G)) [Group Q] [Finite Q] {r : K →* Q} (hr : Function.Surjective r)
    (hk : IsOpen (r.ker : Set K)) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {τ : Representation ℂ Q W}
    (hτ : τ.IsIrreducible) :
    conv μ (typeIdem μ r τ) (typeIdem μ r τ) = typeIdem μ r τ ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V), IsSmooth ρ →
      (∀ k : K, smoothOp ρ μ (typeIdem μ r τ) ∘ₗ ρ k = ρ k ∘ₗ smoothOp ρ μ (typeIdem μ r τ)) ∧
      smoothOp ρ μ (typeIdem μ r τ) ∘ₗ smoothOp ρ μ (typeIdem μ r τ) = smoothOp ρ μ (typeIdem μ r τ) ∧
      LinearMap.range (smoothOp ρ μ (typeIdem μ r τ)) =
        (isotypic (ρ.comp K.subtype) (τ.comp r)).toSubmodule ∧
      (smoothOp ρ μ (typeIdem μ r τ) ≠ 0 ↔
        ∃ f : Representation.IntertwiningMap (τ.comp r) (ρ.comp K.subtype), f ≠ 0)) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : G →* (H →L[ℂ] H)),
      IsUnitaryRep π →
      (∀ k : K, repOp π μ (typeIdem μ r τ) ∘L π k = π k ∘L repOp π μ (typeIdem μ r τ)) ∧
      repOp π μ (typeIdem μ r τ) ∘L repOp π μ (typeIdem μ r τ) = repOp π μ (typeIdem μ r τ) ∧
      IsSelfAdjoint (repOp π μ (typeIdem μ r τ)) ∧
      LinearMap.range (repOp π μ (typeIdem μ r τ)).toLinearMap =
        (isotypic ((linRep π).comp K.subtype) (τ.comp r)).toSubmodule ∧
      (repOp π μ (typeIdem μ r τ) ≠ 0 ↔
        ∃ f : Representation.IntertwiningMap (τ.comp r) ((linRep π).comp K.subtype), f ≠ 0) :=
  ⟨conv_typeIdem μ ho hc hr hk τ hτ, fun _ _ _ _ hρ => smoothOp_typeIdem μ ho hc hr hk τ hτ hρ,
    fun _ _ _ _ _ hπ => repOp_typeIdem μ ho hc hr hk τ hτ hπ⟩
end GlobalTheory.Orb
