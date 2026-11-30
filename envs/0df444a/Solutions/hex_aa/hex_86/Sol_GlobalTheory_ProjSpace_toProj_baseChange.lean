-- Prove2me | solution 1 for GlobalTheory.ProjSpace.toProj_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:57:23.018632+00:00
-- url     : https://prove2.me/submissions/498b2526-2660-491c-b1e9-e9826c22215f

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_ProjSpace_eq_toProj_of_pullRatio
import Theorems.hex_98.hex_8e.Thm_GlobalTheory_ProjSpace_pullRatio_comp_baseChange
import Theorems.hex_c0.hex_9a.Thm_GlobalTheory_ProjSpace_baseChange_str
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus PolAV RelAmple VeryAmpleAt powOver)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG LBIso IsProjOver)
open ReciprocityTheory.ChartRestriction.G.DVR.SecOps (secScale)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {M : ℕ} {Y Z : Scheme.{0}} {L L' : LB Y}
namespace GlobalTheory.ProjSpace
theorem _root_.solution {R' : Type} [CommRing R'] (c : R →+* R') (f : Y ⟶ Sp R')
    (s : Fin (M + 1) → L.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤) :
    toProj f s hs ≫ baseChange M c = toProj (f ≫ spMap c) s hs := by
  have h : ∀ i, nonzeroLocus (s i) ≤ (toProj f s hs ≫ baseChange M c) ⁻¹ᵁ chart R M i := fun i => by
    rw [Scheme.Hom.comp_preimage, baseChange_preimage_chart, toProj_preimage_chart]
  refine eq_toProj_of_pullRatio hs ?_ h fun i j => ?_
  · rw [Category.assoc, baseChange_str, toProj_str_assoc]
  · exact (pullRatio_comp_baseChange c _ _ _ j).trans (pullRatio_toProj f s hs i j)
end GlobalTheory.ProjSpace
