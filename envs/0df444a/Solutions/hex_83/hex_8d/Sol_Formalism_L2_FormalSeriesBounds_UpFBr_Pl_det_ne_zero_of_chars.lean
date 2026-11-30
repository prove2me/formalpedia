-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.Pl.det_ne_zero_of_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T00:39:08.714445+00:00
-- url     : https://prove2.me/submissions/50c9e50a-353a-4968-b7f8-74bee157461e

import Definitions.hex_b2.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrPl
import Definitions.hex_39.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_DetNeZeroOfChars
import Theorems.hex_57.hex_c5.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_Pl_char_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.UpFBr Formalism.L2.FormalSeriesBounds.UpFBr.Pl
variable {F A L : Type} [CommRing F] [CommRing A] [Algebra F A] [Field L] {ι' ι : Type} [Fintype ι'] [Fintype ι]
namespace Formalism.L2.FormalSeriesBounds.UpFBr.Pl
theorem _root_.solution [DecidableEq ι] (χ : ι → A →+* L) (hχ : Function.Injective χ) (φ : F →+* L)
    (hφ : ∀ j r, χ j (algebraMap F A r) = φ r) (e : A) (he : ∀ j, χ j e = 1) (b : ι → A)
    (hb : ∀ x : A, ∃ r : ι → F, e * x = ∑ i, r i • b i) : (Matrix.of fun i j => χ j (b i)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv0
  apply char_indep χ hχ φ hφ e he b hb v
  intro i
  have h := congrFun hv i
  calc ∑ j, v j * χ j (b i) = ∑ j, χ j (b i) * v j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = 0 := by
        first
        | exact h
        | simpa [Matrix.mulVec, dotProduct] using h
end Formalism.L2.FormalSeriesBounds.UpFBr.Pl
