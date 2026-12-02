-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.stage_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:17.28715+00:00
-- url     : https://prove2.me/submissions/ba1eb982-f5eb-4fd3-b6e9-51e64b13dcb4

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {S : Type} [CommRing S] [Algebra R S] [Algebra.Etale R S]
namespace PositivityTheory.HtPt.Htat.Hens
theorem _root_.solution (x : S ⊗[R] FractionRing R) : ∃ z, x * x * z = x := by
  let F := FractionRing R
  have : Module.Finite F (F ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free F _
  have : IsReduced (F ⊗[R] S) := Algebra.FormallyUnramified.isReduced_of_field F _
  have : IsArtinianRing (F ⊗[R] S) := IsArtinianRing.of_finite F _
  let e := (Algebra.TensorProduct.comm R S F).toRingEquiv.trans (IsArtinianRing.equivPi (F ⊗[R] S)).toRingEquiv
  have key : ∀ y : (∀ m : MaximalSpectrum (F ⊗[R] S), (F ⊗[R] S) ⧸ m.asIdeal), ∃ w, y * y * w = y := fun y => by
    have : ∀ m, ∃ w, y m * y m * w = y m := fun m => by
      let _ := Ideal.Quotient.field m.asIdeal
      by_cases h : y m = 0
      · exact ⟨0, by simp [h]⟩
      · exact ⟨(y m)⁻¹, by rw [mul_assoc, mul_inv_cancel₀ h, mul_one]⟩
    choose w hw using this
    exact ⟨w, funext hw⟩
  obtain ⟨w, hw⟩ := key (e x)
  exact ⟨e.symm w, e.injective (by rw [map_mul, map_mul, e.apply_symm_apply, hw])⟩
end PositivityTheory.HtPt.Htat.Hens
