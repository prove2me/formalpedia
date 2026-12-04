-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftLat.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:55:38.849198+00:00
-- url     : https://prove2.me/submissions/132d3326-78ea-4634-a082-61e466b7c0ab

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_inverse_limit_cohomology_comparison


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} R} {G : ℕ → C ⥤ ModuleCat.{0} R}
namespace GlobalTheory.CompanionTheory.LiftLat
theorem _root_.solution (c : R) (red : ∀ n, CH.Mor F (G n) (RingHom.id R)) (tr : ∀ n, CH.Mor (G (n + 1)) (G n) (RingHom.id R))
    (τ : ∀ n T, F.obj T →ₗ[R] (G n).obj T) (ρ : ∀ n T, (G (n + 1)).obj T →ₗ[R] (G n).obj T)
    (hred : ∀ n j (x : CH.Cn F j) s, (red n).hom.f j x s = τ n _ (x s))
    (htr : ∀ n j (x : CH.Cn (G (n + 1)) j) s, (tr n).hom.f j x s = ρ n _ (x s))
    (hcomp : ∀ n T x, ρ n T (τ (n + 1) T x) = τ n T x)
    (hsurj : ∀ n T, Function.Surjective (τ n T))
    (hker : ∀ n T x, τ n T x = 0 ↔ ∃ y, x = c ^ n • y)
    (htors : ∀ T (x : F.obj T), c • x = 0 → x = 0) (j k : ℕ)
    (h1 : ∀ (x : CH.H F (j + 1)) (n : ℕ), c ^ n • x = 0 → c ^ k • x = 0)
    (h2 : ∀ x : CH.H F j, (∀ n : ℕ, ∃ y, x = c ^ n • y) → c ^ k • x = 0)
    (h3 : ∀ x : ℕ → CH.H F j, (∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) → ∃ z : CH.H F j, ∀ n, ∃ y, z - c ^ k • x n = c ^ n • y) :
    (∀ x : ∀ n, CH.H (G n) j, (∀ n, (tr n).pull j (x (n + 1)) = x n) →
      ∃ z : CH.H F j, ∀ n, (red n).pull j z = c ^ (2 * k) • x n) ∧
    ∀ z : CH.H F j, (∀ n, (red n).pull j z = 0) → c ^ k • z = 0 := by
  refine GlobalTheory.T.inverse_limit_cohomology_comparison (K := CH.cx F) (fun n => CH.cx (G n)) c (fun n => (red n).hom) (fun n => (tr n).hom)
    ?_ ?_ ?_ ?_ j k h1 h2 h3
  · intro n j x
    funext s
    rw [htr, hred, hred, hcomp]
  · intro n j y
    choose g hg using fun T => hsurj n T
    exact ⟨fun s => g _ (y s), funext fun s => (hred n j _ s).trans (hg _ _)⟩
  · intro n j x
    constructor
    · intro hx
      have : ∀ s, ∃ y, x s = c ^ n • y := fun s => (hker n _ _).1 ((hred n j x s).symm.trans (congrFun hx s))
      choose y hy using this
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      funext s
      exact (hred n j _ s).trans ((hker n _ _).2 ⟨_, rfl⟩)
  · intro j x hx
    exact funext fun s => htors _ _ (congrFun hx s)
end GlobalTheory.CompanionTheory.LiftLat
