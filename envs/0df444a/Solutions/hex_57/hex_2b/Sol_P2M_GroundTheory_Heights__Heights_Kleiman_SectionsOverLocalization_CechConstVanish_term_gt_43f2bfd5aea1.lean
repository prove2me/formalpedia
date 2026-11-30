-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_gt_43f2bfd5aea1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:17:01.7746+00:00
-- url     : https://prove2.me/submissions/01852606-c96c-45d3-b21c-356c4f3fe74b

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
import Theorems.hex_85.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_sq_565242d78d83
import Theorems.hex_c5.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_mix_mem_327088ce4668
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
variable (z : Cell K ι 1 → V) {G : ∀ k, Finset (ι k)}
  (hz : ∀ I : Cell K ι 2, (∀ k, I.1 k ⊆ G k) → constD K ι V 1 z I = 0)
  {e a : ∀ k, ι k} (he : ∀ l, e l ∈ G l) (ha : ∀ l, a l ∈ G l) {k : K} {u v : ι k} (hu : u ∈ G k) (hv : v ∈ G k)
include hz he ha hu hv
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
theorem _root_.solution {m : K} (hkm : k < m) :
    oz z (mix e (Function.update a k v) (Finset.univ.filter (· < m))) m (e m) (Function.update a k v m) -
      oz z (mix e (Function.update a k u) (Finset.univ.filter (· < m))) m (e m) (Function.update a k u m) =
      gpath z e a k u v (Finset.univ.filter (· ≤ m)) - gpath z e a k u v (Finset.univ.filter (· < m)) := by
  have hU : ∀ x : ι k, mix e (Function.update a k x) (Finset.univ.filter (· < m)) =
      Function.update (mix e a (Finset.univ.filter (· < m))) k x := by
    intro x
    funext l
    rcases eq_or_ne l k with rfl | hl
    · simp [mix, hkm]
    · simp [mix, Function.update_of_ne hl]
  have hA : Function.update (mix e a (Finset.univ.filter (· < m))) m (a m) =
      mix e a (Finset.univ.filter (· ≤ m)) := by
    funext l
    rcases eq_or_ne l m with rfl | hl
    · simp [mix]
    · simp [mix, le_iff_lt_or_eq, hl]
  have hE : Function.update (mix e a (Finset.univ.filter (· < m))) m (e m) =
      mix e a (Finset.univ.filter (· < m)) := by
    funext l
    rcases eq_or_ne l m with rfl | hl
    · simp [mix]
    · simp [Function.update_of_ne hl]
  rw [hU, hU, Function.update_of_ne (ne_of_gt hkm), Function.update_of_ne (ne_of_gt hkm),
    oz_sq z hz (mix_mem he ha _) (ne_of_lt hkm) hu hv (he m) (ha m), hA, hE]
  simp [gpath, hkm.le, hkm]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
