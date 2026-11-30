-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.gU_comp_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:36:26.195318+00:00
-- url     : https://prove2.me/submissions/33e0fb20-4c92-435b-9fbf-1b5d448a42bb

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobal
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_LevNorm_PlaceSys_exists_bar
import Theorems.hex_09.hex_ec.Thm_GlobalTheory_LevNorm_PlaceSys_exists_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.LevNorm GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r) {σ : A →+* A}
namespace GlobalTheory.LevNorm.PlaceSys
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hS : ∀ a ∈ S, σ a ∈ S) (Q : P) :
    ∃ R, σ (Z.e R) = Z.e Q ∧ ∃ t : Z.K R →+* Z.K Q, ∀ a, t (Z.p R a) = Z.p Q (σ a) := by
  obtain ⟨R, hR⟩ := Z.exists_bar hσ Q
  have h : σ (Z.e R) = Z.e Q := by rw [← hR, hσ]
  obtain ⟨t, ht, -⟩ := Z.exists_conj hS h
  exact ⟨R, h, t, ht⟩
end GlobalTheory.LevNorm.PlaceSys
