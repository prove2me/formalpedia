-- Prove2me | solution 1 for Formalism.MainNotions.N.cj_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:05:14.343771+00:00
-- url     : https://prove2.me/submissions/7428dc55-1774-48a0-8563-f88fac1cc342

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_99.hex_50.Thm_Formalism_MainNotions_N_isJumpV_iff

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
theorem _root_.solution (hF : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAt PD LL O) {S : (K →ₐ[Qp] LL) → Set ℤ}
    (A₀ A₁ A₂ : GRep G Qp LL O) (ι : A₀.V →ₗ[LL] A₁.V) (π : A₁.V →ₗ[LL] A₂.V)
    (h1 : ∀ g x, ι (A₀.ρ g x) = A₁.ρ g (ι x)) (h2 : ∀ g x, π (A₁.ρ g x) = A₂.ρ g (π x))
    (h3 : Function.Injective ι) (h4 : Function.Surjective π) (h5 : LinearMap.range ι = LinearMap.ker π)
    (hs : ∃ s : A₂.V →ₗ[LL] A₁.V, (∀ g x, s (A₂.ρ g x) = A₁.ρ g (s x)) ∧ ∀ x, π (s x) = x)
    (hA0 : CJ PD A₀ S) (hA2 : CJ PD A₂ S) : CJ PD A₁ S := by
  obtain ⟨hF1, -, -, hF4⟩ := hF
  unfold CJ JumpsInV at hA0 hA2 ⊢
  obtain ⟨c0, j0⟩ := hA0
  obtain ⟨c2, j2⟩ := hA2
  have c1 : IsCrys PD A₁.ρ := (hF1 A₀ A₁ A₂ ι π h1 h2 h3 h4 h5).2 hs c0 c2
  obtain ⟨-, -, hm⟩ := (hF1 A₀ A₁ A₂ ι π h1 h2 h3 h4 h5).1 c1
  refine ⟨c1, fun τ a ha => ?_⟩
  have e1 := (isJumpV_iff PD A₁.ρ (hF4 A₁ c1) τ a).1 ha
  rw [hm τ a] at e1
  by_cases hj : IsJumpV PD A₀.ρ τ a
  · exact j0 τ a hj
  · have hn : ¬ 0 < multV PD A₀.ρ τ a := fun hp => hj ((isJumpV_iff PD A₀.ρ (hF4 A₀ c0) τ a).2 hp)
    have hp2 : 0 < multV PD A₂.ρ τ a := by omega
    exact j2 τ a ((isJumpV_iff PD A₂.ρ (hF4 A₂ c2) τ a).2 hp2)
end Formalism.MainNotions.N
