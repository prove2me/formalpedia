-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_x__inr_ne_zero_10ccc3f478fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:30.219749+00:00
-- url     : https://prove2.me/submissions/7e647e0a-77b8-4b35-8009-fe9323b10bd9

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
import Theorems.hex_9e.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_graphMap_inr_0635726e7f7d
import Theorems.hex_64.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_frame_ne_zero_70c72ecfdcd8
import Theorems.hex_39.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_linForm_projMat_451b8a586017
import Theorems.hex_11.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_X_mem_coordIdeal_iff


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ] {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {x : Ix κ → Ω}
  {e : Fin (D + 1) → Ix κ}
variable (G : GenFibre (inrV (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))) (graphP x e))
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
theorem _root_.solution (hF : IsProjFrame x e) (k : Fin (D + 1)) : G.x' (bV κ k) ≠ 0 := by
  intro h
  have h1 : (X (bV κ k) : MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))))) ∈ graphP x e := by
    rw [← G.genericFibre_ker_target, RingHom.mem_ker, aeval_X]; exact h
  rw [graphP, graphIdeal, RingHom.mem_ker, graphMap_inr, ProjFrameGraph.linForm_projMat, C_mul_X_eq_monomial,
    monomial_eq_zero, Ideal.Quotient.eq_zero_iff_mem, X_mem_coordIdeal_iff] at h1
  exact ProjFrameGraph.frame_ne_zero hF k h1
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
