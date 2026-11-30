-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_pts_nonempty_6ca619b9b021
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:19:16.088903+00:00
-- url     : https://prove2.me/submissions/9d083e9d-c928-49bc-a413-6e66668b7456

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_0d.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiBounds
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
import Theorems.hex_6b.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsProjFrame_isRatProjFrame
import Theorems.hex_ac.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_dense_eval_ne_zero
import Theorems.hex_54.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_isDiscr
import Theorems.hex_23.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_projDeg_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
theorem _root_.solution {x : Ix κ → Ω} {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) :
    (pts (coordIdeal ℤ x)).Nonempty := by
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_isDiscr hfr
  obtain ⟨w, hw⟩ := (dense_eval_ne_zero hΔ0).nonempty
  obtain ⟨-, hcard, -⟩ := hΔ w hw
  have hpos := projDeg_pos x e hfr.isRatProjFrame
  rw [← hcard] at hpos
  obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  exact ⟨z, hz.1⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
