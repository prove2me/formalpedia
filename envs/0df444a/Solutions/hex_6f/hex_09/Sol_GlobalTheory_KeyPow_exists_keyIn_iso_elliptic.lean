-- Prove2me | solution 1 for GlobalTheory.KeyPow.exists_keyIn_iso_elliptic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:14:38.334377+00:00
-- url     : https://prove2.me/submissions/d09a152d-6698-458e-9c4b-5bd6ec59a4c1

import Mathlib
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_68.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCommGrpObjWeierstrassSchemeStatement
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveFst
import Definitions.hex_ba.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OriginLineBundlePolarisation
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInIsoElliptic
import Theorems.hex_14.hex_26.Thm_GlobalTheory_KeyPow_exists_mem_coordOpen_two
import Theorems.hex_ac.hex_9f.Thm_GlobalTheory_T_exists_commGrpObj_weierstrassScheme
import Theorems.hex_77.hex_2e.Thm_GlobalTheory_WeierstrassCurve_isAbelianScheme_schemeOver
import Theorems.hex_cd.hex_9a.Thm_GlobalTheory_WeierstrassCurve_nonzeroLocus_originSec
import Theorems.hex_bd.hex_51.Thm_GlobalTheory_WeierstrassCurve_originLB_polarisation
import Theorems.hex_de.hex_0c.Thm_GlobalTheory_WeierstrassLie_isLieBasis_eps
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (R : Type) [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic] :
    ∃ (x : KeyIn R) (e : x.P.A ≅ schemeOver W), x.P.g = 1 ∧ eSec x.P.A ≫ e.hom.left = zero W ∧
      Out.nonzeroLocus x.th = e.hom.left ⁻¹ᵁ coordOpen W 2 := by
  obtain ⟨G, hc, h0, -⟩ := GlobalTheory.T.exists_commGrpObj_weierstrassScheme R W W.isUnit_Δ
  obtain ⟨hr, hs, ha, hk⟩ := originLB_polarisation R W hc h0
  let P : Out.PolAV (Sp R) :=
    { A := schemeOver W
      isAb := isAbelianScheme_schemeOver R W W.isUnit_Δ hc
      g := 1
      smoothDim := smoothOfRelativeDimension_toSpec W
      L := originLB W
      isLB := originLB_isLB W
      rigid := hr
      sym := hs
      ample := ha
      ktriv := hk }
  obtain ⟨rig, hrig⟩ := P.rigid
  obtain ⟨v, -, hv⟩ := WeierstrassLie.isLieBasis_eps R W h0
  refine ⟨⟨P, le_rfl, rig, hrig, originSec W, fun s => ?_, ![v], hv⟩, Iso.refl _, rfl,
    (Category.comp_id _).trans h0, nonzeroLocus_originSec W⟩
  obtain ⟨x, hx, hx'⟩ := exists_mem_coordOpen_two W s
  exact ⟨x, hx, (nonzeroLocus_originSec W).ge hx'⟩
end GlobalTheory.KeyPow
