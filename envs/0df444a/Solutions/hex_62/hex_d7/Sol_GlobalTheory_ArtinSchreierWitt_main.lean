-- Prove2me | solution 1 for GlobalTheory.ArtinSchreierWitt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:35:37.22743+00:00
-- url     : https://prove2.me/submissions/b602c473-95ca-4550-a78b-9e69ccd375b9

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_85.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRingStatement
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Theorems.hex_cb.hex_cf.Thm_GlobalTheory_ArtinSchreierWitt_frob_sub_mul_surjective
import Theorems.hex_64.hex_c9.Thm_GlobalTheory_ArtinSchreierWitt_exists_root_field
import Theorems.hex_2f.hex_6f.Thm_GlobalTheory_ArtinSchreierWitt_exists_root_ring
import Theorems.hex_ad.hex_e0.Thm_GlobalTheory_ArtinSchreierWitt_fixed_frob
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_69.Thm_GlobalTheory_T_isAlgClosed_tiltField_and_valuationRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GlobalTheory GlobalTheory.ArtinSchreierWitt
open Polynomial
namespace GlobalTheory.ArtinSchreierWitt
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], (∀ y : WCb l, ∃ b, frobW l b - b = y) ∧ (∀ b : WCb l, frobW l b = b → ∃ z : ℤ_[l], b = algebraMap ℤ_[l] (WCb l) z) ∧ ∀ (c p : Ainf l), ∃ β : Ainf l, WittVector.frobenius β - c * β = p := by
  intro l _
  obtain ⟨hK, hV⟩ := GlobalTheory.T.isAlgClosed_tiltField_and_valuationRing l
  refine ⟨fun y => ?_, fun b hb => fixed_frob l (Cb l) b hb, fun c p => ?_⟩
  · obtain ⟨β, hβ⟩ := frob_sub_mul_surjective l (Cb l) (exists_root_field l) 1 y
    refine ⟨β, ?_⟩
    rw [one_mul, WittVector.frobenius_eq_map_frobenius] at hβ
    exact hβ
  · exact frob_sub_mul_surjective l (OCb l) (exists_root_ring l (K := Cb l)) c p
end GlobalTheory.ArtinSchreierWitt
