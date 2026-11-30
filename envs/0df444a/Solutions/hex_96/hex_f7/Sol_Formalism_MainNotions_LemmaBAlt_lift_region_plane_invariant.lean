-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.lift_region_plane_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:19.666174+00:00
-- url     : https://prove2.me/submissions/5fb7a2c3-ee70-4893-8962-8e6736321efb

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_20.hex_a3.Thm_Formalism_MainNotions_LemmaBAlt_exists_A
import Theorems.hex_3f.hex_8d.Thm_Formalism_MainNotions_LemmaBAlt_Theta_comp
import Theorems.hex_ba.hex_73.Thm_Formalism_MainNotions_LemmaBAlt_InWj_zero_iff
import Theorems.hex_96.hex_2e.Thm_Formalism_MainNotions_LemmaBAlt_Theta_int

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
variable (p f : ℕ) [Fact p.Prime] {k : ℕ}
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p f) O]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {ι : Type} (S : UniformizedDVR p O) (LL : LiftLetters ι) (r : ℕ)
    (g g' : Matrix (Fin k) (Fin k) (WF p f)) (hg : IsGLW g) (hg' : IsGLW g')
    (h : ratPlane p f r g = ratPlane p f r g') (F : MvPolynomial (ι × Fin k) (KK O))
    (hF : InWjRg p f O S.w r LL g F 0) : InWjRg p f O S.w r LL g' F 0 := by
  unfold InWjRg at hF ⊢
  rw [InWj_zero_iff] at hF ⊢
  choose A hA using exists_A p f O S LL r g g' hg hg' h
  rw [← Theta_comp p f O S.w LL r g g' hg hg' A hA, AlgHom.comp_apply]
  exact Theta_int O A _ hF
end Formalism.MainNotions.LemmaBAlt
