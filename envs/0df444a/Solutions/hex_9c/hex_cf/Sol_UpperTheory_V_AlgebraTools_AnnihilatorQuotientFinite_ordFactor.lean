-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:10.09515+00:00
-- url     : https://prove2.me/submissions/d22da264-a493-445f-9e0c-da5371bc4ff8

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {U : Module.End R M}, Set.BijOn U (ordPart U) (ordPart U) → ∀ (V W : Module.End R M) (_ : Commute V W) (_ : U = V * W) (h : Commute V U), Function.Bijective (ordEnd V h) := by
  intro R _ M _ _ U hb V W hVW hU h
  have hW : Commute W U := by rw [hU]; exact (hVW.symm.mul_right (Commute.refl W))
  have hWm : ∀ x ∈ ordPart U, W x ∈ ordPart U := fun x hx =>
    map_mem_ordPart (A' := R) (f := W) (fun y => LinearMap.congr_fun hW.eq y) hx
  constructor
  · intro x y hxy
    have h1 : V x = V y := congrArg Subtype.val hxy
    refine Subtype.ext (hb.injOn x.2 y.2 ?_)
    have : ∀ z, U z = W (V z) := fun z => by rw [hU, hVW.eq]; rfl
    rw [this, this, h1]
  · intro y
    obtain ⟨x, hx, hxy⟩ := hb.surjOn y.2
    exact ⟨⟨W x, hWm x hx⟩, Subtype.ext (by
      rw [coe_ordEnd, ← hxy]
      exact (LinearMap.congr_fun hU x).symm)⟩
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
