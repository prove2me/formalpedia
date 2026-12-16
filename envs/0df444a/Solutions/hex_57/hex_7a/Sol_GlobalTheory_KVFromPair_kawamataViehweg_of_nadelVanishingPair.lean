-- Prove2me | solution 1 for GlobalTheory.KVFromPair.kawamataViehweg_of_nadelVanishingPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:59:46.128672+00:00
-- url     : https://prove2.me/submissions/b2ced998-c3dd-4f07-83cc-936c448fdfaf

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_40.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLineBundleDescendsToCountableSubfieldStatement
import Definitions.hex_0a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelDimGeomConnectedDescendFieldExtensionStatement
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNefLineBundleOfBaseChangeFieldStatement
import Definitions.hex_d1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBigLineBundlePullbackFieldExtensionIffStatement
import Definitions.hex_e0.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonLineBundleCohomologyProjBaseChangeIfStatement
import Definitions.hex_22.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingComplexEmbeddedFieldStatement
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_4d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleExistsOfAlgebraicInvariants
import Definitions.hex_ed.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingNumberFieldTwist
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegOfNadelVanishingPair
import Theorems.hex_72.hex_5d.Thm_GlobalTheory_KVFromPair_subsingleton_coh_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh
open GlobalTheory GlobalTheory.KVFromPair
namespace GlobalTheory.KVFromPair
theorem _root_.solution :
    GlobalTheory.Published.NefNumerics → GlobalTheory.Published.NadelVanishingPair → GlobalTheory.Published.KawamataViehweg := by
  intro hN hV k _ _ _ X a _ D hs hp K N h₁ h₂ q hq
  have ha : a = algebraΓOfHom (strHom k X) := Algebra.algebra_ext _ _ (algebraMap_eq_strHom k X)
  have v := subsingleton_coh_twist hN hV k X (strHom k X) D hp K N (ha ▸ h₁) (ha ▸ h₂) q hq
  exact (cohOn.mapIso Γ(X, ⊤) ⊤ q (Twist.unitTwistIso _)).toEquiv.subsingleton_congr.1 v
end GlobalTheory.KVFromPair
