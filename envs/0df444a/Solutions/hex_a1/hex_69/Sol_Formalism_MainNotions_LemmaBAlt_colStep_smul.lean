-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.colStep_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:12:17.323143+00:00
-- url     : https://prove2.me/submissions/28218684-969e-4fec-8e3f-03ef834c9488

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R R' : Type*} [CommRing R] [CommRing R'] {N k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (a : R) (c : ℤ) (hP hN : ℕ) (x : Fin k → R) (Kv : Finset (Fin k) → R) (J : Finset (Fin k)) :
    colStep c hP hN x (fun J => a * Kv J) J = a * colStep c hP hN x Kv J := by
  unfold colStep wedgeR contrR
  split_ifs
  all_goals first
    | rfl
    | (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring)
end Formalism.MainNotions.LemmaBAlt
