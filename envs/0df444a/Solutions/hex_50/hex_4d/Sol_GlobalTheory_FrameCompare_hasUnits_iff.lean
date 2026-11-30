-- Prove2me | solution 1 for GlobalTheory.FrameCompare.hasUnits_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:30:36.307967+00:00
-- url     : https://prove2.me/submissions/7db78704-42bc-42d1-83e8-0743478773a1

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_75.hex_00.Thm_GlobalTheory_FrameCompare_hasUnits_iff_clauses
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_FrameCompare_rigid_iff
import Theorems.hex_94.hex_fc.Thm_GlobalTheory_FrameCompare_zero_ptsOf
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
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
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ}

variable {t x0} {j : JetPts t.G x0 d} (e : FrameFam t.G x0 t.PP.L j)
namespace GlobalTheory.FrameCompare
theorem _root_.solution (hz : ∀ m, algMap x0 (jetAug : Jet S (Fin d) m →ₐ[S] S) ≫ j m = 1)
    (G : FGLaw S d) (A : Germ.OAct (𝓞 E) G) (ph1 ph2 : PS S 3 d) (sy : PS S 2 d) (ad : 𝓞 E → PS S 2 d) :
    HasUnits t x0 e G.F A.act ph1 ph2 sy ad ↔
      IsFrameG t x0 d (ptsOf t x0 j) G.F A.act ph1 ph2 sy ad (frEquiv t x0 j e) ∧
      FrTrunc t x0 d (ptsOf t x0 j) (frEquiv t x0 j e) ∧ FrAxes t x0 d (ptsOf t x0 j) (frEquiv t x0 j e) ∧
      ∀ a, ev (n := 1) ![0, pt S d 0] (ad a) = 1 ∧ ev (n := 1) ![pt S d 0, 0] (ad a) = 1 := by
  refine (hasUnits_iff_clauses e _ _ _ _ _ _).trans
    (and_congr_right fun hf => and_congr_right fun _ => and_congr_right fun hax => forall_congr' fun a => ?_)
  exact (rigid_iff (zero_ptsOf hz) hax a (ad a)).trans (and_iff_right (hf.ad a))
end GlobalTheory.FrameCompare
