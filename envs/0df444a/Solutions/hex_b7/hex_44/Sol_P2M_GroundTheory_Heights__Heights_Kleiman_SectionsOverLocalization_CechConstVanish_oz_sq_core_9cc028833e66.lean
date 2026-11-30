-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_sq_core_9cc028833e66
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:51:25.00753+00:00
-- url     : https://prove2.me/submissions/fd5847f2-ab4a-4ce7-a3eb-90aa7d83fa2b

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
import Theorems.hex_88.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_constD_sq_fa48f201119e
import Theorems.hex_54.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_sq_sub_cc3ac2b5a890
import Theorems.hex_ee.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_of_lt_d71e2301e72a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
    (h : u < v) (h' : u' < v') (hu : u ∈ G k) (hv : v ∈ G k) (hu' : u' ∈ G k') (hv' : v' ∈ G k') :
    oz z (Function.update a k v) k' u' v' - oz z (Function.update a k u) k' u' v' =
      oz z (Function.update a k' v') k u v - oz z (Function.update a k' u') k u v := by
  have e := hz _ (sq_sub ha hk.ne h.ne h'.ne hu hv hu' hv')
  rw [constD_sq z a k k' hk u v u' v' h h'] at e
  rw [oz_of_lt z h', oz_of_lt z h', oz_of_lt z h, oz_of_lt z h, ← sub_eq_zero, ← e]
  abel
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
