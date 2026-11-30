-- Prove2me | solution 1 for GlobalTheory.FrameCompare.val_frEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:22:42.645065+00:00
-- url     : https://prove2.me/submissions/285cdab1-ee90-422a-b768-d712ed5f3d31

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_77.hex_da.Thm_GlobalTheory_FrameCompare_val_castGen
import Theorems.hex_d4.hex_44.Thm_GlobalTheory_FrameCompare_frEquiv_apply
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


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
theorem _root_.solution (m : ℕ) {Z : Scheme.{0}} (r : Z ⟶ (jOG x0 d m 2).left) (z : Z) (J : (Z ⟶ t.G.left) → t.PP.L.ι) :
    val (L := t.PP.L) (φ := cφG t ![jptG t x0 d (ptsOf t x0 j) m (0 : Fin 2), jptG t x0 d (ptsOf t x0 j) m (1 : Fin 2)])
      (ε := cε 2) (frEquiv t x0 j e m) r z J =
      val (L := t.PP.L) (φ := lamφ t.G (jPt t.G x0 j 2 m)) (ε := lamε) (e m) r z J := by
  rw [frEquiv_apply]
  exact val_castGen t (pair_eq t x0 j m) (e m) r z J
end GlobalTheory.FrameCompare
