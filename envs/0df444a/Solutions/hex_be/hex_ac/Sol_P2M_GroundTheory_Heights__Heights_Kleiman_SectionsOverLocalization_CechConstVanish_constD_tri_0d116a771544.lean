-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_constD_tri_0d116a771544
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:40:40.876231+00:00
-- url     : https://prove2.me/submissions/e8322ed4-189a-40f5-a7ae-65ae8f0d0193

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
theorem _root_.solution (z : Cell K ι 1 → V) (a : ∀ k, ι k) (k : K) (u v w : ι k) (huv : u < v) (hvw : v < w) :
    constD K ι V 1 z (tri a k u v w huv hvw) =
      z (edge a k v w hvw.ne) - z (edge a k u w (huv.trans hvw).ne) + z (edge a k u v huv.ne) := by
  have huw := huv.trans hvw
  have hE : ∀ l, l ≠ k → (tri a k u v w huv hvw).1 l = {a l} := fun l hl => by
    simp [tri, Function.update_of_ne hl]
  have hEk : (tri a k u v w huv hvw).1 k = {u, v, w} := by simp [tri]
  have hpre : ∑ l ∈ Finset.univ.filter (· < k), (((tri a k u v w huv hvw).1 l).card - 1) = 0 :=
    Finset.sum_eq_zero fun l hl => by rw [hE l (ne_of_lt (Finset.mem_filter.mp hl).2)]; simp
  simp only [constD]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_congr hEk (fun _ _ => rfl), Finset.sum_insert (by simp [huv.ne, huw.ne]), Finset.sum_pair hvw.ne,
      term_face _ _ _ _ (edge a k v w hvw.ne), term_face _ _ _ _ (edge a k u w huw.ne),
      term_face _ _ _ _ (edge a k u v huv.ne)]
    · have h1 : ({u, v, w} : Finset (ι k)).filter (· < u) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; grind
      have h2 : ({u, v, w} : Finset (ι k)).filter (· < v) = {u} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; grind
      have h3 : ({u, v, w} : Finset (ι k)).filter (· < w) = {u, v} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; grind
      simp only [faceSign, hpre, hEk, h1, h2, h3, Finset.card_empty, Finset.card_singleton,
        Finset.card_pair huv.ne]
      simp
      abel
    all_goals
      rw [hEk]
      simp only [edge, tri, Function.update_idem]
      congr 1
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      grind
  · intro l _ hl
    exact Finset.sum_eq_zero fun i hi => by
      rw [hE l hl, Finset.mem_singleton] at hi
      subst hi
      exact term_single _ _ _ _ (hE l hl)
  · simp
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
