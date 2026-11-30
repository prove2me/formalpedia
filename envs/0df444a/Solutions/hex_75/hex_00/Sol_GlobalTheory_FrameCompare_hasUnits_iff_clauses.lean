-- Prove2me | solution 1 for GlobalTheory.FrameCompare.hasUnits_iff_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:20:42.583873+00:00
-- url     : https://prove2.me/submissions/6eb3f6cb-ffc6-41d9-9cda-4a0b56558a51

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_b0.hex_84.Thm_GlobalTheory_FrameCompare_isFrame_iff
import Theorems.hex_39.hex_af.Thm_GlobalTheory_FrameCompare_isFrameG_iff
import Theorems.hex_ca.hex_b3.Thm_GlobalTheory_FrameCompare_first_cubical_law_iff_clause
import Theorems.hex_ff.hex_47.Thm_GlobalTheory_FrameCompare_second_cubical_law_iff_clause
import Theorems.hex_5a.hex_d5.Thm_GlobalTheory_FrameCompare_sym_iff
import Theorems.hex_a9.hex_24.Thm_GlobalTheory_FrameCompare_adj_iff
import Theorems.hex_95.hex_7d.Thm_Formalism_L2_Pj_isFrame_iff
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen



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
theorem _root_.solution (F : Fin d → PS S 2 d) (A : 𝓞 E → Pt S 1 d) (ph1 ph2 : PS S 3 d) (sy : PS S 2 d)
    (ad : 𝓞 E → PS S 2 d) : HasUnits t x0 e F A ph1 ph2 sy ad ↔
      IsFrameG t x0 d (ptsOf t x0 j) F A ph1 ph2 sy ad (frEquiv t x0 j e) ∧
      FrTrunc t x0 d (ptsOf t x0 j) (frEquiv t x0 j e) ∧ FrAxes t x0 d (ptsOf t x0 j) (frEquiv t x0 j e) ∧
      ∀ a, ∃ wL : AdTy t a, (wL.IsGen ∧ AdRigid t a wL) ∧
        AdClause t x0 d (ptsOf t x0 j) (frEquiv t x0 j e) A a wL (ad a) := by
  rw [HasUnits, isFrame_iff, first_cubical_law_iff_clause, second_cubical_law_iff_clause, sym_iff, isFrameG_iff]
  simp only [adj_iff]
  exact ⟨fun ⟨⟨g, tr, ax⟩, p1, p2, s, a⟩ => ⟨⟨g, p1, p2, s, fun b => (a b).imp fun _ h => ⟨h.1.1, h.2⟩⟩, tr, ax, a⟩,
    fun ⟨⟨g, p1, p2, s, _⟩, tr, ax, a⟩ => ⟨⟨g, tr, ax⟩, p1, p2, s, a⟩⟩
end GlobalTheory.FrameCompare
