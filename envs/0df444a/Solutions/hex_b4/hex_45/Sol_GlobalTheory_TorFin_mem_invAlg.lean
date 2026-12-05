-- Prove2me | solution 1 for GlobalTheory.TorFin.mem_invAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:46:37.595906+00:00
-- url     : https://prove2.me/submissions/70fe3dbf-a9c6-4142-a997-36d293e65997

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin
variable {n : ℕ} {G : Type} [Group G]
namespace GlobalTheory.TorFin
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A} {T : A} :
    T ∈ invAlg ρ ↔ T ∈ Algebra.adjoin ℂ (Set.range ρ) ∧ ∀ r, ∀ g g' : Matrix (Fin n) (Fin n) ℂ, g * g' = 1 →
      (∀ Y, r * ρ Y = ρ (g * Y * g') * r) → r * T = T * r :=
  ⟨fun h => ⟨h.1, fun r g g' h1 h2 => h.2 r ⟨g, g', h1, h2⟩⟩, fun h => ⟨h.1, fun r ⟨g, g', h1, h2⟩ => h.2 r g g' h1 h2⟩⟩
end GlobalTheory.TorFin
