-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_eq_75bff3e4a49e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:08:59.921726+00:00
-- url     : https://prove2.me/submissions/9e07cde8-5ef4-4ea1-92d4-705174d31365

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
import Theorems.hex_95.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_congr_7297a50f3371
import Theorems.hex_34.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_tri_f6a6ac5a6de7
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
theorem _root_.solution :
    oz z (mix e (Function.update a k v) (Finset.univ.filter (· < k))) k (e k) (Function.update a k v k) -
      oz z (mix e (Function.update a k u) (Finset.univ.filter (· < k))) k (e k) (Function.update a k u k) =
      gpath z e a k u v (Finset.univ.filter (· ≤ k)) - gpath z e a k u v (Finset.univ.filter (· < k)) := by
  have hB : ∀ x : ι k, ∀ l, l ≠ k → mix e (Function.update a k x) (Finset.univ.filter (· < k)) l =
      mix e a (Finset.univ.filter (· < k)) l := by
    intro x l hl
    simp [mix, Function.update_of_ne hl]
  have hC : ∀ l, l ≠ k → mix e a (Finset.univ.filter (· ≤ k)) l = mix e a (Finset.univ.filter (· < k)) l := by
    intro l hl
    simp [mix, le_iff_lt_or_eq, hl]
  rw [Function.update_self, Function.update_self, oz_congr z _ _ (hB v), oz_congr z _ _ (hB u),
    oz_tri z hz (mix_mem he ha _) (he k) hu hv]
  simp only [gpath, Finset.mem_filter, Finset.mem_univ, true_and, le_refl, if_true, lt_irrefl, if_false,
    sub_zero]
  exact (oz_congr z u v hC).symm
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
