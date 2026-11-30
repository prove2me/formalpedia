-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.isInternal_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:14:17.3734+00:00
-- url     : https://prove2.me/submissions/3d2f5b43-18a1-4b0f-a475-674956bb2be4

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open DirectSum
variable {ι : Type} [DecidableEq ι] {B M P : Type} [CommRing B] [AddCommGroup M] [Module B M]
  [AddCommGroup P] [Module B P] (ℳ : ι → Submodule B M) [Decomposition ℳ]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (g : M →ₗ[B] P) (hg : Function.Surjective g)
    (hN : ∀ x : M, g x = 0 → ∀ m : ι, g (decompose ℳ x m : M) = 0) :
    IsInternal (fun m => (ℳ m).map g) := by
  classical
  let φ : ∀ m, ℳ m →+ ((ℳ m).map g) := fun m =>
    (g.restrict (p := ℳ m) (q := (ℳ m).map g)
      (fun x hx => Submodule.mem_map_of_mem hx)).toAddMonoidHom
  have hφ : ∀ m, Function.Surjective (φ m) := by
    rintro m ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have key : ∀ y : ⨁ m, ℳ m,
      DirectSum.coeAddMonoidHom (fun m => (ℳ m).map g) (DirectSum.map φ y)
        = g (DirectSum.coeAddMonoidHom ℳ y) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | of i x => simp [DirectSum.map_of, φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := (DirectSum.map_surjective φ).2 hφ y
    rw [key] at hy
    have h2 : decompose ℳ (DirectSum.coeAddMonoidHom ℳ x) = x := Decomposition.right_inv x
    have h3 := hN _ hy
    rw [h2] at h3
    refine DFinsupp.ext (fun m => ?_)
    rw [DirectSum.map_apply]
    apply Subtype.ext
    exact h3 m
  · intro p
    obtain ⟨x, rfl⟩ := hg p
    refine ⟨DirectSum.map φ (decompose ℳ x), ?_⟩
    rw [key]
    congr 1
    exact Decomposition.left_inv x
end Formalism.MainNotions.V.Pf.V2.Calc
