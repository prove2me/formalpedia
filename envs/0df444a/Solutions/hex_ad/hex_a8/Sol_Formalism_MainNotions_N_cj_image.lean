-- Prove2me | solution 1 for Formalism.MainNotions.N.cj_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:03:25.873937+00:00
-- url     : https://prove2.me/submissions/d7c983a5-4b5f-4199-83f9-cb89ac3051e3

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_3a.hex_3f.Thm_Formalism_MainNotions_N_cj_of_exact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
variable {PD}
namespace Formalism.MainNotions.N
theorem _root_.solution (hF : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAt PD LL O) {S : (K →ₐ[Qp] LL) → Set ℤ} (A₁ A₂ : GRep G Qp LL O)
    (π : A₁.V →ₗ[LL] A₂.V) (h2 : ∀ g x, π (A₁.ρ g x) = A₂.ρ g (π x)) (h4 : Function.Surjective π)
    (hA : CJ PD A₁ S) : CJ PD A₂ S := by
  have hK : ∀ g, ∀ u ∈ LinearMap.ker π, A₁.ρ g u ∈ LinearMap.ker π := by
    intro g u hu
    rw [LinearMap.mem_ker] at hu ⊢
    rw [h2, hu, map_zero]
  exact (cj_of_exact hF (A₁.sub (LinearMap.ker π) hK) A₁ A₂ (LinearMap.ker π).subtype π
    (fun g x => rfl) h2 Subtype.coe_injective h4 (Submodule.range_subtype _) hA).2
end Formalism.MainNotions.N
