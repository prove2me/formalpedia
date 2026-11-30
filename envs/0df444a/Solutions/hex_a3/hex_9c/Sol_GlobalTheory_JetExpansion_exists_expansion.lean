-- Prove2me | solution 1 for GlobalTheory.JetExpansion.exists_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:07:34.110197+00:00
-- url     : https://prove2.me/submissions/33783e32-3de7-4b02-a967-50fe6cf9951f

import Mathlib
import Definitions.hex_8c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TopLeAlgOverHom
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
import Definitions.hex_3c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TjEqZeroIff
import Theorems.hex_6f.hex_6a.Thm_GlobalTheory_JetExpansion_tj_ext
import Theorems.hex_9c.hex_9e.Thm_GlobalTheory_JetExpansion_tj_eq_zero_iff
import Theorems.hex_88.hex_01.Thm_GlobalTheory_JetExpansion_exists_tj
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_55.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_psJet_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AddCurve
open ReciprocityTheory.ChartRestriction.G.Pdiv.TL
open GlobalTheory GlobalTheory.JetExpansion
variable {k : Type} [CommRing k] {κ : Type} [Finite κ]
namespace GlobalTheory.JetExpansion
theorem _root_.solution : ∀ (k : Type) [CommRing k] (g : ℕ), 0 < g → ∀ (A : Type) [CommRing A] [Algebra k A] (I : Ideal A) (τ : ∀ m : ℕ, A →ₐ[k] JetR k (Fin 1 × Fin g) m), (∀ m a, jetTruncR k _ m (τ (m + 1) a) = τ m a) → (∀ m, Function.Surjective (τ m)) → (∀ m a, τ m a = 0 ↔ a ∈ I ^ (m + 1)) → ∃ j : A →ₐ[k] PS k 1 g, (∀ (m : ℕ) (a : A), j a ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin 1 × Fin g → PS k 1 g)) ^ m ↔ a ∈ I ^ m) ∧ (∀ (m : ℕ) (s : PS k 1 g), ∃ a : A, j a - s ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin 1 × Fin g → PS k 1 g)) ^ m) ∧ ∀ (a : A) (s : PS k 1 g), (∀ m, τ m a = psJet m s) → j a = s := by
  intro k _ g hg A _ _ I τ hc hs hk
  choose F hF using fun a : A => exists_tj (fun m => τ m a) (fun m => hc m a)
  let j : A →ₐ[k] PS k 1 g :=
    { toFun := F
      map_one' := tj_ext fun m => by rw [hF, map_one, map_one]
      map_mul' := fun a b => tj_ext fun m => by rw [map_mul, hF, hF, hF, map_mul]
      map_zero' := tj_ext fun m => by rw [hF, map_zero, map_zero]
      map_add' := fun a b => tj_ext fun m => by rw [map_add, hF, hF, hF, map_add]
      commutes' := fun r => tj_ext fun m => by rw [hF, AlgHom.commutes, AlgHom.commutes] }
  have hj : ∀ m a, tj m (j a) = τ m a := fun m a => hF a m
  refine ⟨j, fun m a => ?_, fun m s => ?_, fun a s h => ?_⟩
  · rcases m with _ | m
    · simp
    · rw [← tj_eq_zero_iff, hj, hk]
  · obtain ⟨a, ha⟩ := hs m (tj m s)
    refine ⟨a, Ideal.pow_le_pow_right (Nat.le_succ m) ?_⟩
    rw [← tj_eq_zero_iff, map_sub, hj, ha, sub_self]
  · refine tj_ext fun m => ?_
    rw [hj, h, limJ_psJet_eq Nat.one_pos hg]
    rfl
end GlobalTheory.JetExpansion
