-- Prove2me | solution 1 for GlobalTheory.PlaceFormPt.coord_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:20.682609+00:00
-- url     : https://prove2.me/submissions/daeda25d-1f1e-4b10-b9d9-c7e4b95c84f4

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Theorems.hex_8a.hex_2a.Thm_GlobalTheory_PlaceFormPt_jet_mono
import Theorems.hex_f5.hex_74.Thm_GlobalTheory_eq_of_forall_sub_mem_ideal_pow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceFormPt
variable {V : Type} [CommRing V] [IsLocalRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
variable [IsAdicComplete (maximalIdeal V) V]
namespace GlobalTheory.PlaceFormPt
theorem _root_.solution {z : GlobalTheory.PowGerm.JetPts G κ} (hz : GlobalTheory.PowGerm.IsUnivJ G κ z) {a : Sp V ⟶ G.left} {α α' : κ → V}
    (h : Coord z a α) (h' : Coord z a α') : α = α' := by
  funext p
  refine GlobalTheory.eq_of_forall_sub_mem_ideal_pow (maximalIdeal V) fun n => ?_
  obtain ⟨ψ, h1, h2⟩ := h n
  obtain ⟨ψ', h1', h2'⟩ := h' n
  have := RingHom.congr_fun (jet_mono hz n _ _ (h2.symm.trans h2')) (Ideal.Quotient.mk _ (MvPolynomial.X p))
  exact Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq.1 ((h1 p).symm.trans (this.trans (h1' p))))
end GlobalTheory.PlaceFormPt
