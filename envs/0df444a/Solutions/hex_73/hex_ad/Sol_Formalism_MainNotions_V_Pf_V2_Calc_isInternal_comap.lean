-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.isInternal_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:12:22.997635+00:00
-- url     : https://prove2.me/submissions/02287095-b6fe-43f8-8ed7-2e73b022ba6c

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
theorem _root_.solution (f : P →ₗ[B] M) (hf : Function.Injective f)
    (hN : ∀ (x : P) (m : ι), ∃ y : P, f y = (decompose ℳ (f x) m : M)) :
    IsInternal (fun m => (ℳ m).comap f) := by
  classical
  let φ : ∀ m, ((ℳ m).comap f) →+ ℳ m := fun m =>
    (f.restrict (p := (ℳ m).comap f) (q := ℳ m) (fun x hx => hx)).toAddMonoidHom
  have key : ∀ y : ⨁ m, ((ℳ m).comap f),
      DirectSum.coeAddMonoidHom ℳ (DirectSum.map φ y)
        = f (DirectSum.coeAddMonoidHom (fun m => (ℳ m).comap f) y) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | of i x => simp [DirectSum.map_of, φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro y y' h
    have h1 : DirectSum.map φ y = DirectSum.map φ y' :=
      (Decomposition.isInternal ℳ).injective (by rw [key, key, h])
    refine (DirectSum.map_injective φ).2 (fun m a b hab => ?_) h1
    apply Subtype.ext
    apply hf
    exact congrArg Subtype.val hab
  · intro x
    choose g hg using hN
    refine ⟨∑ m ∈ (decompose ℳ (f x)).support,
      DirectSum.of (fun m => ((ℳ m).comap f)) m ⟨g x m, ?_⟩, ?_⟩
    · show f (g x m) ∈ ℳ m
      rw [hg]; exact (decompose ℳ (f x) m).2
    · apply hf
      rw [map_sum, map_sum]
      conv_rhs => rw [← DirectSum.sum_support_decompose ℳ (f x)]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [DirectSum.coeAddMonoidHom_of]
      exact hg x m
end Formalism.MainNotions.V.Pf.V2.Calc
