-- Prove2me | solution 1 for GlobalTheory.CxCoh.single_algebra_restriction_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:22.388433+00:00
-- url     : https://prove2.me/submissions/6c3b53de-9b86-4c39-bb80-00ea71e4e1ab

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_70.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraCoefficientsRestrictionBijective
import Theorems.hex_aa.hex_ed.Thm_GlobalTheory_CxCoh_AlgDict_h1_injective
import Theorems.hex_0a.hex_f0.Thm_GlobalTheory_CxCoh_AlgDict_h1_surjective
import Theorems.hex_12.hex_9e.Thm_GlobalTheory_CxCoh_AlgDict_h2_injective
import Theorems.hex_8d.hex_37.Thm_GlobalTheory_CxCoh_AlgDict_h2_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh GlobalTheory.CatCoh
set_option autoImplicit false
namespace GlobalTheory.CxCoh
theorem _root_.solution : ∀ (R : Type) [CommRing R] (C C' : Type 1) [Category.{0} C]
    [Category.{0} C'] (F : C ⥤ CommAlgCat.{0} R) (G : C' ⥤ C),
    Function.Bijective (CoefMap.restrict F G).pull1 → Function.Bijective (CoefMap.restrict F G).pull2 →
    ((Cx.single (Coef.ofAlg F)).resMap G).PullbackBijectiveDegreesOneTwo :=
  fun _ _ _ _ _ _ F G h1 h2 ↦
    ⟨⟨AlgDict.h1_injective F G h1.1, AlgDict.h1_surjective F G h1.2⟩,
      AlgDict.h2_injective F G h2.1, AlgDict.h2_surjective F G h2.2⟩
end GlobalTheory.CxCoh
