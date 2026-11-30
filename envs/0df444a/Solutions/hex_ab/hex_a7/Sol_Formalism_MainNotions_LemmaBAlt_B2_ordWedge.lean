-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.ordWedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:55:01.13105+00:00
-- url     : https://prove2.me/submissions/c03f1cd1-d8af-4d51-a93c-c7e0f4daa632

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_9d.hex_cc.Thm_Formalism_MainNotions_LemmaBAlt_B2_sum_split
import Theorems.hex_d1.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_sum
import Theorems.hex_5d.hex_c3.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_add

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
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution {Kj : Finset (Fin (r + K)) → MvPolynomial σ R} {y : Fin (r + K) → MvPolynomial σ R}
    {J : Finset (Fin (r + K))} {b : ℕ}
    (hp : ∀ a ∈ Jp J, ∀ e, Ord wv b ((-1) ^ e * y (Fin.castAdd K a) * Kj (J.erase (Fin.castAdd K a))))
    (ht : ∀ a ∈ Jt J, ∀ e, Ord wv b ((-1) ^ e * y (Fin.natAdd r a) * Kj (J.erase (Fin.natAdd r a)))) :
    Ord wv b (wedgeR y Kj J) := by
  unfold wedgeR
  rw [sum_split]
  exact (Ord.sum fun a ha => hp a ha _).add (Ord.sum fun a ha => ht a ha _)
end Formalism.MainNotions.LemmaBAlt.B2
