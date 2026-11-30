-- Prove2me | solution 1 for Formalism.MainNotions.J.family_gammaDiscriminant_budget
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:38:50.65913+00:00
-- url     : https://prove2.me/submissions/8d4f386f-06aa-4916-a092-8dfb53110b3c

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Theorems.hex_98.hex_bf.Thm_Formalism_MainNotions_J_gammaDiscriminant_budget_of_sizes
import Theorems.hex_ec.hex_35.Thm_Formalism_MainNotions_J_factDGam_mono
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
open Formalism.BasicNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hT : TuSize Fm) (hDl : DlSize Fm) (hG : DGamSize Fm) :
    ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, WeightDegreeSizes.StabiliserLogBound (Fm.D x i) (Fm.L x i) C := by
  obtain ⟨CG, x0, hG⟩ := hG
  obtain ⟨Cn₀, hCn⟩ := numsL_wtsL_fam Fm hT hDl
  obtain ⟨x2, hx2⟩ := hCn Cn₀ le_rfl 3 le_rfl
  refine ⟨4 * max CG 0, max x0 x2, fun x hx i => ?_⟩
  exact gammaDiscriminant_budget_of_sizes (by norm_num) (le_max_right _ _) (hx2 x (le_trans (le_max_right _ _) hx) i).1
    (factDGam_mono (hG x (le_trans (le_max_left _ _) hx) i) (le_max_left _ _))
end Formalism.MainNotions.J
