-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EtaleLift.tensor_existsUnique_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:33:36.107153+00:00
-- url     : https://prove2.me/submissions/f32eb00a-2178-43cb-a4d1-7c46894dbb52

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleLift
open TensorProduct
namespace GlobalTheory.CompanionTheory.EtaleLift
theorem _root_.solution {P Qb R B : Type} [CommRing P] [CommRing Qb] [CommRing R] [CommRing B]
    [Algebra P Qb] [Algebra P R] (u : Qb →+* B) (g : R →+* B)
    (h : ∀ p, g (algebraMap P R p) = u (algebraMap P Qb p)) :
    ∃! w : Qb ⊗[P] R →+* B, (∀ b, w (b ⊗ₜ[P] 1) = u b) ∧ ∀ r, w ((1 : Qb) ⊗ₜ[P] r) = g r := by
  letI : Algebra P B := (u.comp (algebraMap P Qb)).toAlgebra
  let ua : Qb →ₐ[P] B := { u with commutes' := fun _ => rfl }
  let ga : R →ₐ[P] B := { g with commutes' := h }
  refine ⟨(Algebra.TensorProduct.productMap ua ga).toRingHom, ⟨fun b => ?_, fun r => ?_⟩, ?_⟩
  · simp [ua]
  · simp [ga]
  · rintro w ⟨h1, h2⟩
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b r =>
      have : b ⊗ₜ[P] r = (b ⊗ₜ[P] (1 : R)) * ((1 : Qb) ⊗ₜ[P] r) := by simp
      rw [this, map_mul, h1, h2]
      simp [ua, ga]
end GlobalTheory.CompanionTheory.EtaleLift
