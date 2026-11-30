-- Prove2me | solution 1 for GlobalTheory.exact_ranks_along_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:35:58.283684+00:00
-- url     : https://prove2.me/submissions/5b21dcb8-5a24-465d-b9d9-d45fe2b8fcaf

import Mathlib
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_a0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExactRanksOfRecord
import Definitions.hex_10.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstTypePrimeLargeOfRecord
import Theorems.hex_b3.hex_d7.Thm_GlobalTheory_first_type_prime_large_of_record
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_9e.hex_df.Thm_Formalism_MainNotions_StandardLattice_factDstar_fam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4b.hex_9c.Thm_GlobalTheory_exact_ranks_of_record


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (eps : ℝ) (Fm : FamP eps), (∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.Conclusion4f (Fm.D x i) (Fm.ex x hx i).lev) → (∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (∀ j, StandardLattice.SplitsF (Fm.D x i) ((Fm.D x i).host.g j)) ∧ ∀ u : (Fm.D x i).what₂.Word, StandardLattice.SplitsF (Fm.D x i) ((Fm.D x i).mem u).A.T ∧ StandardLattice.Mu0Tie (Fm.D x i) u) → (∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, StandardLattice.volY0 (Fm.D x i) = StandardLattice.massI (Fm.D x i) (Fm.D x i).R.r) → ∀ C0 Cg cb Cu cT CT : ℝ, PX.RanksF Fm C0 Cg cb Cu cT CT := by
  intro eps Fm h4 ⟨a, ha⟩ ⟨b, hb⟩ C0 Cg cb Cu cT CT
  have key : ∀ x ≥ max (max a b) (Fm.x1 + 1), ∀ i : Fm.Ix x, LocalBesselAndTopKernel.FamilyMidVolume (Fm.D x i) := by
    intro x hx i
    have hxa : a ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hxb : b ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hx1 : Fm.x1 < x := lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hx)
    obtain ⟨hS, hu⟩ := ha x hxa i
    exact exact_ranks_of_record (Fm.D x i) hS (hb x hxb i) (StandardLattice.factDstar_fam Fm x hx1 i)
      (fun u => h4 x hx1 i (first_type_prime_large_of_record _) hS u (hu u).1 (hu u).2)
  exact ⟨max (max a b) (Fm.x1 + 1), fun x hx i _ => key x hx i⟩
end GlobalTheory
