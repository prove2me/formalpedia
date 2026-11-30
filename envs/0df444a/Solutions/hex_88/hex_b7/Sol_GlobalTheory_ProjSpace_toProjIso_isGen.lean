-- Prove2me | solution 1 for GlobalTheory.ProjSpace.toProjIso_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:55:53.667563+00:00
-- url     : https://prove2.me/submissions/5f21b32c-d218-48ae-b29f-635455aa5b32

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_89.hex_06.Thm_GlobalTheory_ProjSpace_restrict_pullback_O1_transition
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
variable (f : Y ⟶ Sp R) (s : Fin (M + 1) → L.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
namespace GlobalTheory.ProjSpace
theorem _root_.solution : (toProjIso f s hs).IsGen := by
  rintro ⟨p, q⟩ ⟨p', q'⟩
  let A := (O1 R M).pull (toProj f s hs)
  have hp : L.U p ⊓ A.U q ⊓ (L.U p' ⊓ A.U q') ≤ L.U p := inf_le_left.trans inf_le_left
  have hq : L.U p ⊓ A.U q ⊓ (L.U p' ⊓ A.U q') ≤ A.U q := inf_le_left.trans inf_le_right
  have hp' : L.U p ⊓ A.U q ⊓ (L.U p' ⊓ A.U q') ≤ L.U p' := inf_le_right.trans inf_le_left
  have hq' : L.U p ⊓ A.U q ⊓ (L.U p' ⊓ A.U q') ≤ A.U q' := inf_le_right.trans inf_le_right
  have key : res (le_inf hp hq) (@id (Γ(Y, L.U p ⊓ A.U q)ˣ) ((toProjIso f s hs).s (p, q))) *
      res (le_inf hq hq') (A.g q q') = res (le_inf hp hp') (L.g p p') *
        res (le_inf hp' hq') (@id (Γ(Y, L.U p' ⊓ A.U q')ˣ) ((toProjIso f s hs).s (p', q'))) := by
    refine Units.ext ?_
    change resG Y (le_inf hp hq) (resG Y inf_le_left ((s (q ⟨⟩)).f p)) * resG Y (le_inf hq hq') (A.g q q').val =
      resG Y (le_inf hp hp') (L.g p p').val * resG Y (le_inf hp' hq') (resG Y inf_le_left ((s (q' ⟨⟩)).f p'))
    rw [resG_resG, resG_resG, ← sec_compat _ p p' hp hp']
    exact (congrArg (_ * ·) (restrict_pullback_O1_transition (toProj f s hs) q q' hq hq')).trans ((mul_comm _ _).trans
      (sec_eq_pullRatio_toProj_mul f s hs (q ⟨⟩) (q' ⟨⟩) p _ hp).symm)
  change res (le_inf hp hq) (@id (Γ(Y, L.U p ⊓ A.U q)ˣ) ((toProjIso f s hs).s (p, q))) =
    res (le_inf hp hp') (L.g p p') * (res (le_inf hq hq') (A.g q q'))⁻¹ *
      res (le_inf hp' hq') (@id (Γ(Y, L.U p' ⊓ A.U q')ˣ) ((toProjIso f s hs).s (p', q')))
  rw [mul_right_comm, ← key, mul_inv_cancel_right]
end GlobalTheory.ProjSpace
