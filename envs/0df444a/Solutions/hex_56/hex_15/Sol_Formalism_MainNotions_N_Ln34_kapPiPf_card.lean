-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.kapPiPf_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:43:36.337346+00:00
-- url     : https://prove2.me/submissions/4c5301d1-6fd8-4dd6-b4e4-16af92fa3b81

import Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Definitions.hex_a9.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_KapPiPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (W : LocWach PD LL O v n) [FiniteDimensional K₀ K] (c : ZMod n) :
    Nat.card {τ : K →ₐ[Qp] LL // Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ c} ≤ finrank K₀ K := by
  classical
  letI : Algebra K₀ LL := (W.emb c).toRingHom.toAlgebra
  let F : {τ : K →ₐ[Qp] LL // Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ c} → (K →ₐ[K₀] LL) := fun τ =>
    { (τ.1 : K →+* LL) with
      commutes' := fun x => by
        have hx := congrArg (fun f : K₀ →ₐ[Qp] LL => f x) τ.2
        exact hx }
  have hF : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    exact congrArg (fun f : K →ₐ[K₀] LL => f x) hab
  have hli := linearIndependent_toLinearMap K₀ K LL
  haveI : Finite (K →ₐ[K₀] LL) := hli.finite
  letI := Fintype.ofFinite (K →ₐ[K₀] LL)
  have h2 : Fintype.card (K →ₐ[K₀] LL) ≤ finrank K₀ K := by
    have h3 := hli.fintype_card_le_finrank
    rwa [Module.finrank_linearMap_self] at h3
  calc Nat.card {τ : K →ₐ[Qp] LL // Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ c}
      ≤ Nat.card (K →ₐ[K₀] LL) := Nat.card_le_card_of_injective F hF
    _ = Fintype.card (K →ₐ[K₀] LL) := Nat.card_eq_fintype_card
    _ ≤ finrank K₀ K := h2
end Formalism.MainNotions.N.Ln34
