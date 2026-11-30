-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.sumG_den_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:04:26.915946+00:00
-- url     : https://prove2.me/submissions/a74831df-aed1-486b-af89-4cca9dc9c6da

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
variable {k : Type} [Field k] [Fintype k]
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution : sumG (fun g : GL (Ix n) k => (Fintype.card k : ℂ) ^ (2 * n * iD g)) ≠ 0 := by
  haveI : Fintype (GL (Ix n) k) := Fintype.ofFinite _
  unfold sumG
  rw [finsum_eq_sum_of_fintype]
  have e : ∑ g : GL (Ix n) k, (Fintype.card k : ℂ) ^ (2 * n * iD g) =
      ((∑ g : GL (Ix n) k, (Fintype.card k : ℝ) ^ (2 * n * iD g) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e]
  have hq : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have : 0 < ∑ g : GL (Ix n) k, (Fintype.card k : ℝ) ^ (2 * n * iD g) :=
    Finset.sum_pos (fun g _ => pow_pos hq _) Finset.univ_nonempty
  exact_mod_cast this.ne'
end GlobalTheory.CompanionTheory.Jp.AltPf
