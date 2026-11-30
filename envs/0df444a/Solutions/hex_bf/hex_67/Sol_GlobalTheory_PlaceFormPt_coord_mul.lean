-- Prove2me | solution 1 for GlobalTheory.PlaceFormPt.coord_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:13:24.383047+00:00
-- url     : https://prove2.me/submissions/eb7bc91c-18c0-4ff2-b4e4-cd751fdad7d0

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Theorems.hex_e5.hex_97.Thm_GlobalTheory_PlaceFormPt_comp_mul_left
import Theorems.hex_6a.hex_09.Thm_GlobalTheory_PlaceFormPt_evJ_X
import Theorems.hex_c5.hex_69.Thm_GlobalTheory_PlaceFormPt_coord_iff
import Theorems.hex_be.hex_1d.Thm_GlobalTheory_PlaceFormPt_spMap_homAt
import Theorems.hex_12.hex_41.Thm_GlobalTheory_PlaceFormPt_evJ_comp_subst
import Theorems.hex_ca.hex_d5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_jetMap_zR
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
namespace GlobalTheory.PlaceFormPt
theorem _root_.solution {z : GlobalTheory.PowGerm.JetPts G (Fin 1 × Fin d)} (F : Fin d → PS V 2 d)
    (hF : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (law : ∀ m, Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) ≫ z m =
      (Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetCopy d m (0 : Fin 2)) ≫ z m) *
        (Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetCopy d m (1 : Fin 2)) ≫ z m))
    (χ : PS V 2 d →ₐ[V] V) (hχ : ∀ i, χ (MvPowerSeries.X i) ∈ maximalIdeal V) {α α' δ : Fin d → V}
    (h0 : ∀ j, α j = χ (MvPowerSeries.X (0, j))) (h1 : ∀ j, α' j = χ (MvPowerSeries.X (1, j)))
    (hδ : Small δ) (e : ∀ j, δ j = χ (F j)) (s s' : Over.mk (𝟙 (Sp V)) ⟶ G)
    (h : Coord z s.left fun p => α p.2) (h' : Coord z s'.left fun p => α' p.2) :
    Coord z (s * s').left fun p => δ p.2 := by
  have hα : ∀ p : Fin 1 × Fin d, α p.2 ∈ maximalIdeal V := fun p => h0 p.2 ▸ hχ _
  have hα' : ∀ p : Fin 1 × Fin d, α' p.2 ∈ maximalIdeal V := fun p => h1 p.2 ▸ hχ _
  refine (coord_iff fun p : Fin 1 × Fin d => hδ p.2).2 fun m => ?_
  have k1 := evJ_comp_subst χ hχ (fun p : Fin 1 × Fin d => F p.2) (fun p => hF p.2) (fun p => δ p.2)
    (fun p => hδ p.2) (fun p => e p.2) m
  have k2 := spMap_homAt (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) (evJ _ hχ m) (z m).left
  rw [k1] at k2
  have k3 := congrArg (fun q : overAt (𝟙 (Sp V)) (Jet V (Fin 2 × Fin d) m) ⟶ G =>
    spMap (evJ _ hχ m : Jet V (Fin 2 × Fin d) m →+* V ⧸ maximalIdeal V ^ (m + 1)) ≫ q.left) (law m)
  refine Eq.trans ?_ (k3.symm.trans k2)
  have cp : ∀ (i : Fin 2) (β : Fin d → V) (hβ : ∀ p : Fin 1 × Fin d, β p.2 ∈ maximalIdeal V),
      (∀ j, β j = χ (MvPowerSeries.X (i, j))) → (evJ _ hχ m).comp (jetCopy d m i) = evJ (fun p => β p.2) hβ m :=
    fun i β hβ hb => Chart.jet_ext fun p => (congrArg (evJ _ hχ m) (jetMap_zR m _ (fun _ => X_mem_orig _) p)).trans
      ((evJ_X _ hχ m _).trans ((congrArg _ (hb p.2).symm).trans (evJ_X _ hβ m p).symm))
  refine comp_mul_left s s' _ _ _ _ ?_ ?_
  · have k4 := spMap_homAt (jetCopy d m (0 : Fin 2)) (evJ _ hχ m) (z m).left
    rw [cp 0 α hα h0] at k4
    exact ((coord_iff hα).1 h m).trans k4.symm
  · have k4 := spMap_homAt (jetCopy d m (1 : Fin 2)) (evJ _ hχ m) (z m).left
    rw [cp 1 α' hα' h1] at k4
    exact ((coord_iff hα').1 h' m).trans k4.symm
end GlobalTheory.PlaceFormPt
