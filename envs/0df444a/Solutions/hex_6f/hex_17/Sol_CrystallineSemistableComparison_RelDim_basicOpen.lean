-- Prove2me | solution 1 for CrystallineSemistableComparison.RelDim.basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:08.022739+00:00
-- url     : https://prove2.me/submissions/451f4c7b-0655-4552-9e69-df039d04be02

import Mathlib
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open CrystallineSemistableComparison
open CrystallineSemistableComparison.RelDim
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
namespace CrystallineSemistableComparison.RelDim
theorem _root_.solution {n : ℕ} {U : (Spec (CommRingCat.of K)).Opens} {V : X.Opens} (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (h : RingHom.IsStandardSmoothOfRelativeDimension n (f.appLE U V e).hom) (a : Γ(X, V))
    (W : X.Opens) (hW : X.basicOpen a = W) (e' : W ≤ f ⁻¹ᵁ U) :
    RingHom.IsStandardSmoothOfRelativeDimension n (f.appLE U W e').hom := by
  subst hW
  have := hV.isLocalization_basicOpen a
  have h2 := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).2
    Γ(X, X.basicOpen a) a (f.appLE U V e).hom h
  convert h2 using 1
  rw [← Scheme.Hom.appLE_map f e (homOfLE (X.basicOpen_le a)).op]
  rfl
end CrystallineSemistableComparison.RelDim
