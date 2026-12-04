-- Prove2me | solution 1 for GroundTheory.PAdicHodge.awaySMulHom_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:14:29.760361+00:00
-- url     : https://prove2.me/submissions/79c8e20d-9c68-4636-b8e3-1e78d487e9eb

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {G R : Type*} [Monoid G] [CommRing R] [MulSemiringAction G R] (t : R)
variable {t} (h : ∀ σ : G, IsUnit (algebraMap R (Localization.Away t) (σ • t)))
namespace GroundTheory.PAdicHodge
theorem _root_.solution (f : Localization.Away t →+* Localization.Away t) (F : R →+* R)
    (hf : ∀ x, f (algebraMap R (Localization.Away t) x) = algebraMap R (Localization.Away t) (F x))
    (hF : ∀ (σ : G) x, F (σ • x) = σ • F x) (σ : G) (x : Localization.Away t) :
    f (awaySMulHom t h σ x) = awaySMulHom t h σ (f x) := by
  have e : f.comp (awaySMulHom t h σ) = (awaySMulHom t h σ).comp f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    refine RingHom.ext fun y => ?_
    simp only [RingHom.comp_apply]
    rw [awaySMulHom_algebraMap, hf, hf, awaySMulHom_algebraMap, hF]
  exact congrArg (fun g => g x) e
end GroundTheory.PAdicHodge
