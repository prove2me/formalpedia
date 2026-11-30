-- Prove2me | solution 1 for GlobalTheory.ProjSpace.isProjOver_of_relAmple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:18:59.685654+00:00
-- url     : https://prove2.me/submissions/ea14cf45-b74a-4939-867d-750d841c13b0

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_39.hex_9b.Thm_GlobalTheory_ProjSpace_isProjOver_of_veryAmpleBy
import Theorems.hex_9e.hex_d1.Thm_GlobalTheory_ProjSpace_veryAmpleBy_comp_iff
import Theorems.hex_42.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_of_isIso_comp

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
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ProjSpace
theorem _root_.solution {A : Over (Sp R)} [GrpObj A] {B : LB A.left} (h : RelAmple A B) :
    IsProjOver A.hom := by
  obtain ⟨N, -, M, s, H⟩ := h ⊤ (isAffineOpen_top _)
  have : IsIso (⊤ : (Sp R).Opens).ι := inferInstanceAs (IsIso (Sp R).topIso.hom)
  have : IsIso (A.hom ⁻¹ᵁ ⊤).ι := inferInstanceAs (IsIso A.left.topIso.hom)
  have h' := isProjOver_of_veryAmpleBy ((veryAmpleBy_comp_iff (A.hom ∣_ ⊤) (⊤ : (Sp R).Opens).ι s).2 H)
  rw [morphismRestrict_ι] at h'
  exact isProjOver_of_isIso_comp _ h'
end GlobalTheory.ProjSpace
