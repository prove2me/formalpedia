-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SnakeCov.prodLeft_eq_rTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:52:50.427402+00:00
-- url     : https://prove2.me/submissions/ea601f9f-f20a-4a34-ab86-6d47ce8e9307

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_c2.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulSmulMemRange
import Definitions.hex_82.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdLeftEqRTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SnakeCov
namespace GlobalTheory.CompanionTheory.SnakeCov
theorem _root_.solution {A B₁ B₂ K : Type} [CommRing A] [AddCommGroup B₁] [Module A B₁]
    [AddCommGroup B₂] [Module A B₂] [AddCommGroup K] [Module A K] (w : (B₁ × B₂) ⊗[A] K) :
    TensorProduct.prodLeft A A B₁ B₂ K w =
      ((LinearMap.fst A B₁ B₂).rTensor K w, (LinearMap.snd A B₁ B₂).rTensor K w) := by
  induction w with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul b k =>
    obtain ⟨b₁, b₂⟩ := b
    simp
  | add x y hx hy => simp only [map_add, hx, hy, Prod.mk_add_mk]
end GlobalTheory.CompanionTheory.SnakeCov
