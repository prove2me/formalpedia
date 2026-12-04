-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxCore.h2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:41:42.909158+00:00
-- url     : https://prove2.me/submissions/f5366865-d7df-4def-8029-33f19a404f86

import Mathlib
import Definitions.hex_d1.hex_82.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPart
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_EigSumLeComapSemi
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_bb.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCore
import Theorems.hex_ed.hex_01.Thm_Formalism_IndefR_Cx_CxCore_wf
import Theorems.hex_5f.hex_ea.Thm_Formalism_IndefR_CxPass_dnLev_of
import Theorems.hex_88.hex_2e.Thm_Formalism_IndefR_CxPass_ratLev_of
import Theorems.hex_32.hex_33.Thm_Formalism_IndefR_CxPass_upLev_of
import Theorems.hex_8f.hex_4d.Thm_Formalism_IndefR_Cx_coordinates_in_good_part_of_definite
import Theorems.hex_c8.hex_9e.Thm_Formalism_IndefR_Cx_crdZ_of
import Theorems.hex_6e.hex_54.Thm_Formalism_IndefR_Cx_cutRows
import Theorems.hex_cf.hex_5d.Thm_Formalism_IndefR_Cx_isoR_of
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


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
namespace CxCore
theorem _root_.solution (hC : CxCore A P0 ψ0 P1 ψ1 Dc Sp Zsc X s C0 C1 ζ sEE C CH hE hW gE gW) (b : Bool) :
    X.H2 (crdOf A P0 ψ0 P1 ψ1 Dc Sp Zsc) b :=
  (cutRows (crdOf A P0 ψ0 P1 ψ1 Dc Sp Zsc) (cvOf A P0 ψ0 P1 ψ1) b (hC.wf b) hC.h4pos
    (isoR_of hC.ok hC.jIsoR hC.npTie b) (crdZ_of X b) (coordinates_in_good_part_of_definite X b)
    (Formalism.IndefR.CxPass.ratLev_of hC.ok hC.kFormR hC.jIsoR hC.ratZ hC.gUnit hC.gEquiv b)
    (Formalism.IndefR.CxPass.dnLev_of hC.ok hC.kFormR hC.jIsoR hC.ratZ hC.gUnit hC.gEquiv hC.h2P hC.lev0 hC.lev1 b)
    (Formalism.IndefR.CxPass.upLev_of hC.ok hC.kFormR hC.jIsoR hC.gUnit hC.gEquiv hC.lev0 hC.lev1 b)
    (hC.thmBop b) (hC.partsE b)).1
end CxCore
end Formalism.IndefR.Cx
