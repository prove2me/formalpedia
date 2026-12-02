-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lker_crysT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:51:54.738816+00:00
-- url     : https://prove2.me/submissions/c5b6b29e-576f-49c1-8457-0672523cb869

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_f1.hex_93.Thm_Formalism_MainNotions_LiftingTheory_lker_crys

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (T₀ T₁ T₂ : LocLat G Qp LL O) (i : T₀.V →ₗ[LL] T₁.V) (f : T₁.V →ₗ[LL] T₂.V)
    (r : T₁.V →ₗ[LL] T₀.V) (s : T₂.V →ₗ[LL] T₁.V)
    (hri : r ∘ₗ i = LinearMap.id) (hsplit : i ∘ₗ r + s ∘ₗ f = LinearMap.id)
    (hfs : f ∘ₗ s = LinearMap.id) (hfi : f ∘ₗ i = 0)
    (hi : ∀ g x, i (T₀.ρ g x) = T₁.ρ g (i x)) (hf : ∀ g x, f (T₁.ρ g x) = T₂.ρ g (f x))
    (h1 : IsCrys PD T₁.ρ) (h2 : IsCrys PD T₂.ρ) (hFont : FontaineLe PD LL) : IsCrys PD T₀.ρ :=
  lker_crys T₀.ρ T₁.ρ T₂.ρ i f r s hri hsplit hfs hfi hi hf h1 h2 (hFont T₀.V T₀.ρ)
end Formalism.MainNotions.LiftingTheory
