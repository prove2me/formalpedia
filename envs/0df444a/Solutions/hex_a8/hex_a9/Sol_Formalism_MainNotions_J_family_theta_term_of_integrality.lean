-- Prove2me | solution 1 for Formalism.MainNotions.J.family_theta_term_of_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:38:54.981746+00:00
-- url     : https://prove2.me/submissions/ba534065-06a5-4b33-bb97-dbc8a62f8ee2

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_1f.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLs
import Theorems.hex_2a.hex_10.Thm_Formalism_MainNotions_J_theta_term_of_integrality
import Theorems.hex_35.hex_53.Thm_Formalism_MainNotions_J_numsL_wtsL_fam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C : ℝ) (hT : TuSize Fm) (hDl : DlSize Fm)
    (hfree : ∀ x (i : Fm.Ix x), Formalism.MainNotions.GlobalTheoryTheory.ThFree (Fm.D x i))
    (h22 : ∀ x (i : Fm.Ix x), Formalism.MainNotions.GlobalTheoryTheory.ExistsTwelfthRootCharacterThetaFamily (Fm.D x i) C) : Formalism.MainNotions.placeRankTwoOne.ThetaNormFamily Fm := by
  unfold Formalism.MainNotions.placeRankTwoOne.ThetaNormFamily
  obtain ⟨Cn₀, hN⟩ := numsL_wtsL_fam Fm hT hDl
  obtain ⟨x0, hx0⟩ := hN Cn₀ le_rfl 3 le_rfl
  refine ⟨C * (1 + Cn₀) * 3, x0, fun x hx i => ?_⟩
  obtain ⟨δ, -, χ, -, e, hcl, hl⟩ := h22 x i
  exact theta_term_of_integrality (Fm.D x i) (Fm.L x i) Cn₀ C 3 _ e (by unfold GlobalTheoryTheory.Cl22 at hcl; exact hcl.2.1) (hfree x i) hl (hx0 x hx i).1
end Formalism.MainNotions.J
