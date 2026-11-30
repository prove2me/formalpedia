-- Prove2me | solution 1 for GlobalTheory.KeyPow.exists_keyIn_elliptic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:11.550017+00:00
-- url     : https://prove2.me/submissions/37b9c60c-9a5b-4f9b-a6ea-d3c39703492a

import Mathlib
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_68.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCommGrpObjWeierstrassSchemeStatement
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveFst
import Definitions.hex_ba.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OriginLineBundlePolarisation
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInIsoElliptic
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_KeyPow_exists_keyIn_iso_elliptic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyPow
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve
namespace GlobalTheory.KeyPow
theorem _root_.solution (R : Type) [CommRing R] [IsLocalRing R] (W : WeierstrassCurve R) [W.IsElliptic] :
    ∃ x : KeyIn R, x.P.g = 1 :=
  let ⟨x, _, h, _⟩ := exists_keyIn_iso_elliptic R W
  ⟨x, h⟩
end GlobalTheory.KeyPow
