-- Prove2me | solution 1 for GlobalTheory.PlaceFormPt.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:56:00.027047+00:00
-- url     : https://prove2.me/submissions/c5e59953-dd80-4197-91e2-3ab3eb3f85c6

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Theorems.hex_6a.hex_09.Thm_GlobalTheory_PlaceFormPt_evJ_X
import Theorems.hex_c5.hex_69.Thm_GlobalTheory_PlaceFormPt_coord_iff
import Theorems.hex_be.hex_1d.Thm_GlobalTheory_PlaceFormPt_spMap_homAt
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_existsUnique_over_of_isAdicFamily
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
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
variable {V : Type} [CommRing V] [IsLocalRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
variable [IsAdicComplete (maximalIdeal V) V]
namespace GlobalTheory.PlaceFormPt
theorem _root_.solution {z : GlobalTheory.PowGerm.JetPts G κ} (hz : GlobalTheory.PowGerm.IsUnivJ G κ z) (α : κ → V)
    (hα : ∀ i, α i ∈ maximalIdeal V) : ∃ a : Sp V ⟶ G.left, a ≫ G.hom = 𝟙 _ ∧ Coord z a α := by
  obtain ⟨g, ⟨h1, h2⟩, -⟩ := GlobalTheory.existsUnique_over_of_isAdicFamily (I := maximalIdeal V) (𝟙 (Sp V)) G.hom
    (f := fun m => spMap (evJ α hα m : Jet V κ m →+* V ⧸ maximalIdeal V ^ (m + 1)) ≫ (z m).left) (fun m => by
      have e : (evJ α hα m).comp jetTrunc =
          (Ideal.Quotient.factorₐ V (Ideal.pow_le_pow_right (Nat.le_succ (m + 1)))).comp (evJ α hα (m + 1)) :=
        Chart.jet_ext fun p => (evJ_X α hα m p).trans (congrArg
          (Ideal.Quotient.factorₐ V (Ideal.pow_le_pow_right (Nat.le_succ (m + 1)))) (evJ_X α hα (m + 1) p)).symm
      show _ = _ ≫ (z m).left
      rw [← hz.1 m, Over.comp_left, spMap_homAt, e, ← Category.assoc]
      exact congrArg (· ≫ (z (m + 1)).left) (Spec.map_comp _ _).symm) (fun m => by
      rw [Category.assoc, Over.w (z m)]
      show _ ≫ spMap _ ≫ 𝟙 _ = _
      rw [← Category.assoc, spMap_comp_alg])
  exact ⟨g, h1, (coord_iff hα).2 h2⟩
end GlobalTheory.PlaceFormPt
