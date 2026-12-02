-- Prove2me | solution 1 for GlobalTheory.TorsorColim.finitePresentation_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:26:44.505035+00:00
-- url     : https://prove2.me/submissions/c9ecf86f-9603-4f56-b6a7-f4070419c5ed

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsColimitPushoutUnder
import Definitions.hex_7b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodActionModelOfIsColimitFiltered

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.TorsorColim
namespace GlobalTheory.TorsorColim
theorem _root_.solution {R S R' S' : CommRingCat.{0}} {φ : R ⟶ S} {β : R ⟶ R'}
    {v : S ⟶ S'} {u : R' ⟶ S'} (h : IsPushout φ β v u) (hφ : φ.hom.FinitePresentation) :
    u.hom.FinitePresentation := by
  algebraize [φ.hom, β.hom, v.hom, u.hom, v.hom.comp φ.hom]
  have : IsScalarTower R R' S' := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have : Algebra.IsPushout R S R' S' := CommRingCat.isPushout_iff_isPushout.1 h
  exact RingHom.finitePresentation_isStableUnderBaseChange R S R' S' hφ
end GlobalTheory.TorsorColim
