-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.Ord.X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:07:27.396453+00:00
-- url     : https://prove2.me/submissions/474f33d5-6e87-4ee2-a960-895640addf80

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_85.hex_84.Thm_Formalism_MainNotions_LemmaBAlt_B2_weight_single_add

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
variable {σ : Type*} {R : Type*} [CommRing R] (wv : σ → ℕ)
variable {wv}
namespace Formalism.MainNotions.LemmaBAlt.B2
namespace Ord
theorem _root_.solution {b : ℕ} {f : MvPolynomial σ R} (h : Ord wv b f) (v : σ) : Ord wv (wv v + b) (X v * f) := by
  classical
  intro m hm
  rw [coeff_X_mul']
  split_ifs with hv
  · obtain ⟨m', rfl⟩ : ∃ m', m = Finsupp.single v 1 + m' :=
      ⟨m - Finsupp.single v 1, (add_tsub_cancel_of_le (by
        rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))).symm⟩
    rw [weight_single_add] at hm
    rw [add_tsub_cancel_left]
    exact h m' (by omega)
  · rfl
end Ord
end Formalism.MainNotions.LemmaBAlt.B2
