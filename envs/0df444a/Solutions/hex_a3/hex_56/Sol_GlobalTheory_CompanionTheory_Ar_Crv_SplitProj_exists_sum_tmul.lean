-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.SplitProj.exists_sum_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:26:54.639918+00:00
-- url     : https://prove2.me/submissions/783e9675-11f7-4f2f-86da-859826f1f951

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
open GlobalTheory.CompanionTheory.Ar.Crv
namespace GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
theorem _root_.solution {O k : Type} [CommRing O] [Field k] (z : TensorProduct ℤ k O) :
    ∃ (m : ℕ) (c : Fin m → k) (a : Fin m → O), z = ∑ j, c j ⊗ₜ[ℤ] a j := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul c a => exact ⟨1, fun _ => c, fun _ => a, by simp⟩
  | add x y hx hy =>
    obtain ⟨m, c, a, rfl⟩ := hx
    obtain ⟨n, d, b, rfl⟩ := hy
    refine ⟨m + n, Fin.append c d, Fin.append a b, ?_⟩
    simp [Fin.sum_univ_add]
end GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
