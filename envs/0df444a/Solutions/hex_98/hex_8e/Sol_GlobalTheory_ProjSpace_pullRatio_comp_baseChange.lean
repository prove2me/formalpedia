-- Prove2me | solution 1 for GlobalTheory.ProjSpace.pullRatio_comp_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:34:24.227275+00:00
-- url     : https://prove2.me/submissions/92d95ddf-7820-47b3-8b86-c796f792865b

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_00.hex_eb.Thm_GlobalTheory_ProjSpace_baseChange_app_ratioOn
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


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
theorem _root_.solution {R' : Type} [CommRing R'] (c : R →+* R') (φ : Y ⟶ PSpace R' M)
    {W : Y.Opens} {i : Fin (M + 1)} (h : W ≤ (φ ≫ baseChange M c) ⁻¹ᵁ chart R M i)
    (h' : W ≤ φ ⁻¹ᵁ chart R' M i) (j : Fin (M + 1)) :
    pullRatio (φ ≫ baseChange M c) W i h j = pullRatio φ W i h' j := by
  have e : pullRatio (baseChange M c) (chart R' M i) i (baseChange_preimage_chart M c i).ge j =
      ratio R' M i j :=
    congrArg (resG _ (baseChange_preimage_chart M c i).ge) (baseChange_app_ratioOn c le_rfl j)
  rw [← appLE_pullRatio (hi := (baseChange_preimage_chart M c i).ge) φ h', e]
  rfl
end GlobalTheory.ProjSpace
