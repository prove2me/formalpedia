-- Prove2me | solution 1 for Formalism.MainNotions.J.family_theta_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:46:08.723056+00:00
-- url     : https://prove2.me/submissions/80bf7f74-77fb-4b12-aa8e-d43d54fcd427

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Theorems.hex_24.hex_30.Thm_Formalism_MainNotions_J_genusOne_theta_norm_bound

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
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cn cL : ℝ) (h : flipTwoThree.admF2 Fm)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, NumsL (Fm.D x i) (Fm.L x i) Cn cL) :
    placeRankTwoOne.ThetaNormFamily Fm := by
  obtain ⟨C, xa, hC⟩ := h Cn
  obtain ⟨x0, hx0⟩ := hE
  unfold placeRankTwoOne.ThetaNormFamily
  refine ⟨C * cL, max (max x0 xa) (Fm.x1 + 1), ?_⟩
  intro x hx i
  have hxa : xa ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx0' : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : Fm.x1 < x := by
    have : Fm.x1 + 1 ≤ x := le_trans (le_max_right _ _) hx
    linarith
  have p2 : flipTwoThree.adm2 (Fm.D x i) Cn C (Fm.L x i).sc.x := by rw [Fm.L_x x i hx1]; exact hC x hxa hx1 i
  exact genusOne_theta_norm_bound (Fm.D x i) (Fm.L x i) Cn C cL p2 (hx0 x hx0' i)
end Formalism.MainNotions.J
