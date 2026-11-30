-- Prove2me | solution 1 for GlobalTheory.PlaceFormPt.coord_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:13:21.872741+00:00
-- url     : https://prove2.me/submissions/c13576f3-9a95-484e-8571-48880d89b163

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Theorems.hex_c5.hex_69.Thm_GlobalTheory_PlaceFormPt_coord_iff
import Theorems.hex_be.hex_1d.Thm_GlobalTheory_PlaceFormPt_spMap_homAt
import Theorems.hex_12.hex_41.Thm_GlobalTheory_PlaceFormPt_evJ_comp_subst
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
variable {V : Type} [CommRing V] [IsLocalRing V] {G : Over (Sp V)} [GrpObj G] {d : ℕ}
omit [GrpObj G]
namespace GlobalTheory.PlaceFormPt
theorem _root_.solution {z : GlobalTheory.PowGerm.JetPts G (Fin 1 × Fin d)} (g : G ⟶ G) (F : Fin d → PS V 1 d)
    (hF : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (law : ∀ m, z m ≫ g =
      Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) ≫ z m)
    (χ : PS V 1 d →ₐ[V] V) (hχ : ∀ i, χ (MvPowerSeries.X i) ∈ maximalIdeal V) {α δ : Fin d → V}
    (h0 : ∀ p : Fin 1 × Fin d, α p.2 = χ (MvPowerSeries.X p))
    (hδ : Small δ) (e : ∀ j, δ j = χ (F j)) (a : Sp V ⟶ G.left) (h : Coord z a fun p => α p.2) :
    Coord z (a ≫ g.left) fun p => δ p.2 := by
  rw [show (fun p : Fin 1 × Fin d => α p.2) = fun p => χ (MvPowerSeries.X p) from funext h0] at h
  refine (coord_iff fun p : Fin 1 × Fin d => hδ p.2).2 fun m => ?_
  have k1 := evJ_comp_subst χ hχ (fun p : Fin 1 × Fin d => F p.2) (fun p => hF p.2) (fun p => δ p.2)
    (fun p => hδ p.2) (fun p => e p.2) m
  have k2 := spMap_homAt (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) (evJ _ hχ m) (z m).left
  rw [k1] at k2
  have k3 := congrArg (fun q : overAt (𝟙 (Sp V)) (Jet V (Fin 1 × Fin d) m) ⟶ G =>
    spMap (evJ _ hχ m : Jet V (Fin 1 × Fin d) m →+* V ⧸ maximalIdeal V ^ (m + 1)) ≫ q.left) (law m)
  refine Eq.trans ?_ (k3.trans k2)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.left) ((coord_iff hχ).1 h m)).trans (Category.assoc _ _ _))
end GlobalTheory.PlaceFormPt
