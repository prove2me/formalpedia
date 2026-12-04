-- Prove2me | solution 1 for Formalism.IndefR.Cx.prims_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:15:35.557581+00:00
-- url     : https://prove2.me/submissions/b4a393e8-3429-4af8-bc80-5dc84884c1c1

import Mathlib
import Definitions.hex_d1.hex_82.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPart
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_EigSumLeComapSemi
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_bb.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCore
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_a6.hex_96.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_ratLev
import Theorems.hex_d0.hex_9e.Thm_Formalism_IndefR_CxPass_dnLevL_of
import Theorems.hex_5f.hex_ea.Thm_Formalism_IndefR_CxPass_dnLev_of
import Theorems.hex_39.hex_cc.Thm_Formalism_IndefR_CxPass_kerStabL_of
import Theorems.hex_3b.hex_4f.Thm_Formalism_IndefR_CxPass_kerStabR_of
import Theorems.hex_99.hex_33.Thm_Formalism_IndefR_CxPass_ratLevL_of
import Theorems.hex_88.hex_2e.Thm_Formalism_IndefR_CxPass_ratLev_of
import Theorems.hex_68.hex_24.Thm_Formalism_IndefR_CxPass_upLevL_of
import Theorems.hex_32.hex_33.Thm_Formalism_IndefR_CxPass_upLev_of
import Theorems.hex_5d.hex_ed.Thm_Formalism_IndefR_Cx_CxData_cutStable
import Theorems.hex_d3.hex_54.Thm_Formalism_IndefR_Cx_adjClosedL_of
import Theorems.hex_58.hex_b4.Thm_Formalism_IndefR_Cx_adjClosedR_of
import Theorems.hex_8f.hex_4d.Thm_Formalism_IndefR_Cx_coordinates_in_good_part_of_definite
import Theorems.hex_97.hex_2f.Thm_Formalism_IndefR_Cx_crdZL_of
import Theorems.hex_c8.hex_9e.Thm_Formalism_IndefR_Cx_crdZ_of
import Theorems.hex_f3.hex_d6.Thm_Formalism_IndefR_Cx_equivLifts_of
import Theorems.hex_62.hex_4c.Thm_Formalism_IndefR_Cx_equivRows_of
import Theorems.hex_12.hex_40.Thm_Formalism_IndefR_Cx_isoL_of
import Theorems.hex_cf.hex_5d.Thm_Formalism_IndefR_Cx_isoR_of
import Theorems.hex_d4.hex_78.Thm_Formalism_IndefR_Cx_kerStabL_hecke
import Theorems.hex_e7.hex_60.Thm_Formalism_IndefR_Cx_kerStabL_of
import Theorems.hex_d3.hex_a3.Thm_Formalism_IndefR_Cx_kerStabR_hecke
import Theorems.hex_d9.hex_55.Thm_Formalism_IndefR_Cx_kerStabR_of
import Theorems.hex_d8.hex_7a.Thm_Formalism_IndefR_Cx_lift_coordinates_in_good_part_of_definite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable {A : FamIn K G Pl0 T m} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ} {P1 : Subgroup G} {ψ1 : P1 →* Kˣ}
  {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)} {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)}
  {Zsc : DefSub A.fam.amb → IndefScale A.fam.base} {X : CxData A.fam.amb} {s : ℕ}
  {C0 C1 : ∀ j : Fin m, ((A.fam.L j A.fam.μ0).Pl × ℕ → K) → Prop}
  {ζ : (faceOf A P0 ψ0 P1 ψ1 Dc Sp Zsc X.zs).Dc.Mem → A.fam.base.Tup → K}
  {sEE : X.EE →ₗ⋆[ℂ] (faceOf A P0 ψ0 P1 ψ1 Dc Sp Zsc X.zs).Sp.HH}
  {C CH : ℝ}
  {hE : ∀ t, (A.fam.R t).Pl × ℕ → Module.End ℂ X.EE} {hW : ∀ j t, (A.fam.L j t).Pl × ℕ → Module.End ℂ (X.W j)}
  {gE : Representation ℂ G X.EE} {gW : ∀ j, Representation ℂ G (X.W j)}
namespace Formalism.IndefR.Cx
theorem _root_.solution (hC : CxCore A P0 ψ0 P1 ψ1 Dc Sp Zsc X s C0 C1 ζ sEE C CH hE hW gE gW)
    (hPass : Passage ((faceOf A P0 ψ0 P1 ψ1 Dc Sp Zsc X.zs).Z.num C CH)
      (X.data (crdOf A P0 ψ0 P1 ψ1 Dc Sp Zsc) false) (X.data (crdOf A P0 ψ0 P1 ψ1 Dc Sp Zsc) true)) :
    CxPrims A P0 ψ0 P1 ψ1 Dc Sp Zsc X (cvOf A P0 ψ0 P1 ψ1) s C0 C1 ζ sEE C CH := by
  have kR : X.KerStabR := Formalism.IndefR.CxPass.kerStabR_of hC.kFormR hC.gEquiv (kerStabR_hecke hC.thetaR)
  have kL : X.KerStabL := Formalism.IndefR.CxPass.kerStabL_of hC.kFormL hC.gEquivL (kerStabL_hecke hC.thetaL)
  have aR : X.AdjClosedR := adjClosedR_of hC.ok hC.heckeR hC.kFormR hC.jIsoR
  have aL : X.AdjClosedL := adjClosedL_of hC.ok hC.heckeL hC.kFormL hC.jIsoL
  have hst : X.zs.Stable := CxData.cutStable X hC.kFormR hC.kFormL kR kL aR aL
  exact
    { kFormR := hC.kFormR, kFormL := hC.kFormL, kerStabR := kR, kerStabL := kL, adjClosedR := aR, adjClosedL := aL
      inBlock := hC.inBlock, ratZ := hC.ratZ, jIsoR := hC.jIsoR, jIsoL := hC.jIsoL, ok := hC.ok, sep := hC.sep
      heckeR := hC.heckeR A.fam.μ0, heckeL := fun j => hC.heckeL j A.fam.μ0
      eig0 := hC.eig0, eig1 := hC.eig1, typ0 := hC.typ0, typ1 := hC.typ1, pos := hC.pos, h0 := hC.h0, w1 := hC.w1
      h4pos := hC.h4pos, isoR := isoR_of hC.ok hC.jIsoR hC.npTie, crdZ := crdZ_of X, coordinates_in_good_part := coordinates_in_good_part_of_definite X
      ratLev := Formalism.IndefR.CxPass.ratLev_of hC.ok hC.kFormR hC.jIsoR hC.ratZ hC.gUnit hC.gEquiv
      dnLev := Formalism.IndefR.CxPass.dnLev_of hC.ok hC.kFormR hC.jIsoR hC.ratZ hC.gUnit hC.gEquiv hC.h2P hC.lev0 hC.lev1
      upLev := Formalism.IndefR.CxPass.upLev_of hC.ok hC.kFormR hC.jIsoR hC.gUnit hC.gEquiv hC.lev0 hC.lev1
      thmBop := hC.thmBop, partsE := hC.partsE
      ratMu := hC.ratMu, h3 := equivRows_of P0 ψ0 P1 ψ1 Dc Sp Zsc hC.kFormR hst hC.ok hC.thetaR
      kForm := hC.kForm, mLat := hC.mLat, ewNorm := hC.ewNorm, isoL := isoL_of hC.ok hC.jIsoL hC.npTie
      crdZL := crdZL_of X, lift_coordinates_in_good_part := lift_coordinates_in_good_part_of_definite X
      ratLevL := Formalism.IndefR.CxPass.ratLevL_of hC.ok hC.kFormL hC.jIsoL hC.ratZ hC.gUnitL hC.gEquivL
      dnLevL := Formalism.IndefR.CxPass.dnLevL_of hC.ok hC.kFormL hC.jIsoL hC.ratZ hC.gUnitL hC.gEquivL hC.lower_level_lift_type hC.upper_level_lift_type
      upLevL := Formalism.IndefR.CxPass.upLevL_of hC.ok hC.kFormL hC.jIsoL hC.gUnitL hC.gEquivL hC.lower_level_lift_type hC.upper_level_lift_type
      thmAop := hC.thmAop, partsW := hC.partsW, ratTh := hC.ratTh
      h3W := equivLifts_of P0 ψ0 P1 ψ1 Dc Sp Zsc hC.kFormL hst hC.ok hC.thetaL
      galD := hC.galD, dimParts := hC.dimParts, l3 := hC.l3, on := hC.on, l6 := hC.l6, btVanish := hC.btVanish
      mi0 := hC.mi0, zetaOK := hC.zetaOK, l1e := hC.l1e, passage := hPass, fun0 := hC.fun0 }
end Formalism.IndefR.Cx
