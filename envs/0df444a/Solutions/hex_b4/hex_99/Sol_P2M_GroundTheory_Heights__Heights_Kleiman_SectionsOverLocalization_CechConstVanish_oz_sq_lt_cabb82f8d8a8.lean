-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_sq_lt_cabb82f8d8a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:59:13.580733+00:00
-- url     : https://prove2.me/submissions/374605ca-d943-44a3-b25a-4031b4bfb28b

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
import Theorems.hex_22.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_self_3f0c9d754217
import Theorems.hex_a5.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_swap_167d3169c2c0
import Theorems.hex_b7.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_sq_core_9cc028833e66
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
include hz
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
theorem _root_.solution {a : ∀ k, ι k} (ha : ∀ l, a l ∈ G l) {k k' : K} (hk : k < k') {u v : ι k} {u' v' : ι k'}
    (hu : u ∈ G k) (hv : v ∈ G k) (hu' : u' ∈ G k') (hv' : v' ∈ G k') :
    oz z (Function.update a k v) k' u' v' - oz z (Function.update a k u) k' u' v' =
      oz z (Function.update a k' v') k u v - oz z (Function.update a k' u') k u v := by
  have step : ∀ p q : ι k, p ∈ G k → q ∈ G k → p < q →
      oz z (Function.update a k q) k' u' v' - oz z (Function.update a k p) k' u' v' =
        oz z (Function.update a k' v') k p q - oz z (Function.update a k' u') k p q := by
    intro p q hp hq hpq
    rcases lt_trichotomy u' v' with h' | rfl | h'
    · exact oz_sq_core z hz ha hk hpq h' hp hq hu' hv'
    · simp [oz_self]
    · have c := oz_sq_core z hz ha hk hpq h' hp hq hv' hu'
      rw [oz_swap z (Function.update a k q) k' v' u', oz_swap z (Function.update a k p) k' v' u']
      rw [← sub_eq_zero] at c ⊢
      rw [← neg_eq_zero, ← c]
      abel
  rcases lt_trichotomy u v with h | rfl | h
  · exact step u v hu hv h
  · simp [oz_self]
  · have c := step v u hv hu h
    rw [oz_swap z (Function.update a k' v') k v u, oz_swap z (Function.update a k' u') k v u]
    rw [← sub_eq_zero] at c ⊢
    rw [← neg_eq_zero, ← c]
    abel
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
