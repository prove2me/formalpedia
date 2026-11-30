-- Prove2me | solution 1 for CrystallineSemistableComparison.PostcompositionHomotopy.post_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:12:05.68713+00:00
-- url     : https://prove2.me/submissions/4e82ac9f-1ce9-4e6b-89a7-1642080abcbd

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Theorems.hex_9c.hex_14.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_cpost_comp
import Theorems.hex_94.hex_30.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.PostcompositionHomotopy
open GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.PostcompositionHomotopy
theorem _root_.solution (K : Cx R) {F G L : Shv R} (φ : F ⟶ G) (ψ : G ⟶ L) (n : ℤ) (x : HK R K F n) :
    HK.post R K (φ ≫ ψ) n x = HK.post R K ψ n (HK.post R K φ n x) := by
  rw [post_eq K (φ ≫ ψ) (InjectiveResolution.desc φ (injectiveResolution G) (injectiveResolution F) ≫
    InjectiveResolution.desc ψ (injectiveResolution L) (injectiveResolution G))
    (by rw [← Category.assoc, InjectiveResolution.desc_commutes, Category.assoc, InjectiveResolution.desc_commutes,
      Functor.map_comp, Category.assoc]),
    HomologicalComplex.extendMap_comp, cpost_comp]
  rfl
end CrystallineSemistableComparison.PostcompositionHomotopy
