-- Prove2me | solution 1 for GlobalTheory.ChartCompare.isChartOf_iff_framed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:20:24.204057+00:00
-- url     : https://prove2.me/submissions/f254e231-0444-4037-b8ad-24f8409013dd

import Mathlib
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_c8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCoord
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Theorems.hex_11.hex_60.Thm_GlobalTheory_ChartCompare_isChartOf_iff
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_FrameTangent_frame_tangent_basis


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
open GlobalTheory GlobalTheory.ChartCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.FrameTangent
open MvPolynomial (X C)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) {d : ℕ}
namespace GlobalTheory.ChartCompare
theorem _root_.solution (j : JetPts Xo.univ.t.G y.x d) (GG : Germ.FGLaw S d) (A : Germ.OAct (𝓞 E) GG)
    (uvec : Lt1 Dw → Fin d → S) :
    IsChartOf Xo.univ.t y.x j GG A (fun ℓ : Lt1 Dw => y.u ℓ.1 ℓ.2) uvec ↔
      IsChartG Xo.univ.t y.x d GG.F A.act (fun ℓ => y.u ℓ.1 ℓ.2) uvec (famEquiv y.x _ d j) :=
  isChartOf_iff Xo.univ.t y.x j GG A (fun ℓ : Lt1 Dw => y.u ℓ.1 ℓ.2)
    ⟨fun ℓ => y.tan ℓ.1 ℓ.2, fun w hw => frame_tangent_basis E H Dw l Xo c S y w hw⟩ uvec
end GlobalTheory.ChartCompare
