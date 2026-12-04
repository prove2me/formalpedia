-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist.modOne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:18:12.867127+00:00
-- url     : https://prove2.me/submissions/4ed855f7-bdf6-4dad-84ef-e5fd952328b2

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
namespace GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist
theorem _root_.solution (k : K) : ModOne σ (σ k) ↔ ∀ φ : K →+* ℂ, ‖φ k‖ = 1 := by
  constructor
  · rintro ⟨n, k', hn, h1, h2⟩ φ
    have h3 : k' = k ^ n := σ.injective (by rw [h1, map_pow])
    have h4 := h2 φ
    rw [h3, map_pow, norm_pow] at h4
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h4
  · intro h
    exact ⟨1, k, one_pos, by rw [pow_one], h⟩
end GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist
