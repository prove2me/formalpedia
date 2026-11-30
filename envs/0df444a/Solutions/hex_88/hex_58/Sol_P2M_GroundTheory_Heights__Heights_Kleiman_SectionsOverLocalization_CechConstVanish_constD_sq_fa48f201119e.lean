-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_constD_sq_fa48f201119e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:40:39.401105+00:00
-- url     : https://prove2.me/submissions/197a1940-9362-4fc7-a1c0-7d3a1c3430ff

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
import Theorems.hex_27.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_face_3a289bdf1967
import Theorems.hex_ff.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_single_4159c6c535dd
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
theorem _root_.solution (z : Cell K ι 1 → V) (a : ∀ k, ι k) (k k' : K) (hk : k < k') (u v : ι k) (u' v' : ι k')
    (h : u < v) (h' : u' < v') :
    constD K ι V 1 z (sq a k k' hk.ne u v u' v' h.ne h'.ne) =
      z (edge (Function.update a k v) k' u' v' h'.ne) - z (edge (Function.update a k u) k' u' v' h'.ne)
        - z (edge (Function.update a k' v') k u v h.ne) + z (edge (Function.update a k' u') k u v h.ne) := by
  have hE : ∀ l, l ≠ k → l ≠ k' → (sq a k k' hk.ne u v u' v' h.ne h'.ne).1 l = {a l} := fun l h1 h2 => by
    simp [sq, Function.update_of_ne h1, Function.update_of_ne h2]
  have hEk : (sq a k k' hk.ne u v u' v' h.ne h'.ne).1 k = {u, v} := by
    simp [sq, Function.update_of_ne hk.ne]
  have hEk' : (sq a k k' hk.ne u v u' v' h.ne h'.ne).1 k' = {u', v'} := by simp [sq]
  have hpre : ∑ l ∈ Finset.univ.filter (· < k), (((sq a k k' hk.ne u v u' v' h.ne h'.ne).1 l).card - 1) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      have hl' := (Finset.mem_filter.mp hl).2
      rw [hE l (ne_of_lt hl') (ne_of_lt (hl'.trans hk))]; simp
  have hpre' : ∑ l ∈ Finset.univ.filter (· < k'), (((sq a k k' hk.ne u v u' v' h.ne h'.ne).1 l).card - 1) = 1 := by
    rw [Finset.sum_eq_single k]
    · rw [hEk, Finset.card_pair h.ne]
    · intro l hl h1
      rw [hE l h1 (ne_of_lt (Finset.mem_filter.mp hl).2)]; simp
    · simp [hk]
  simp only [constD]
  rw [Finset.sum_eq_add_of_mem k k' (Finset.mem_univ _) (Finset.mem_univ _) hk.ne]
  · rw [Finset.sum_congr hEk (fun _ _ => rfl), Finset.sum_pair h.ne, Finset.sum_congr hEk' (fun _ _ => rfl),
      Finset.sum_pair h'.ne,
      term_face _ _ _ _ (edge (Function.update a k v) k' u' v' h'.ne),
      term_face _ _ _ _ (edge (Function.update a k u) k' u' v' h'.ne),
      term_face _ _ _ _ (edge (Function.update a k' v') k u v h.ne),
      term_face _ _ _ _ (edge (Function.update a k' u') k u v h.ne)]
    · simp [faceSign, hpre, hpre', hEk, hEk', Finset.filter_insert, Finset.filter_singleton, h, h',
        not_lt_of_gt h, not_lt_of_gt h']
      abel
    all_goals
      funext l
      rcases eq_or_ne l k with rfl | h1
      · simp only [sq, edge, Function.update_self, Function.update_of_ne hk.ne]
        try (ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind)
      rcases eq_or_ne l k' with rfl | h2
      · simp only [sq, edge, Function.update_self, Function.update_of_ne h1]
        try (ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind)
      · simp [sq, edge, Function.update_of_ne h1, Function.update_of_ne h2]
  · intro l _ hl
    exact Finset.sum_eq_zero fun i hi => by
      rw [hE l hl.1 hl.2, Finset.mem_singleton] at hi
      subst hi
      exact term_single _ _ _ _ (hE l hl.1 hl.2)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
