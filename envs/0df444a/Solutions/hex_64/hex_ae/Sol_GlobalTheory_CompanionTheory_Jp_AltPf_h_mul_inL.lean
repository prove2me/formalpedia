-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.h_mul_inL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:57:06.7168+00:00
-- url     : https://prove2.me/submissions/267b102d-5478-435f-9023-f25f0a88bee1

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution (hIw : JpIw) {nv : Lˣ →* ℝ≥0} {h : GL (Ix n) L → ℝ≥0} (hh : IsHgt (O := O) nv h)
    (x : GL (Ix n) L) (κ : GL (Ix n) O) : h (x * inL κ) = h x := by
  obtain ⟨a, d, b, κ₀, rfl⟩ := hIw O L n x
  rw [mul_assoc, ← map_mul, hh, hh]
end GlobalTheory.CompanionTheory.Jp.AltPf
