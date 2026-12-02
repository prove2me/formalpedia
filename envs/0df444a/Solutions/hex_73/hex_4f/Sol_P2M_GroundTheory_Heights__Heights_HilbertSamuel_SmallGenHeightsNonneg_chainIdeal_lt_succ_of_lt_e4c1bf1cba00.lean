-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_chainIdeal_lt_succ_of_lt_e4c1bf1cba00
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T16:42:36.158315+00:00
-- url     : https://prove2.me/submissions/3ba187ff-e0ef-4d86-b741-26566cc9ddbf

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Theorems.hex_f7.hex_89.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_comap_killBlocksBelow_le_succ_f3c4fbd11a4d
import Theorems.hex_8c.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_X_mem_comap_killBlocksBelow_succ_563c9fc7e992
import Theorems.hex_ed.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_X_mem_comap_killBlocksBelow_iff_a7510e6abe4d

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
theorem _root_.solution {V : Ideal (MRing ι)} (hV : IsMultiProjPrime V) {j : ℕ}
    (hj : j < Fintype.card K) : chainIdeal V j < chainIdeal V (j + 1) := by
  obtain ⟨-, hVm, hVr⟩ := hV
  rw [chainIdeal, chainIdeal, if_pos hj.le, if_pos (Nat.succ_le_of_lt hj)]
  refine lt_of_le_of_ne (comap_killBlocksBelow_le_succ hVm j) fun h ↦ ?_
  obtain ⟨i, hi⟩ := hVr ((Fintype.equivFin K).symm ⟨j, hj⟩)
  have h1 := X_mem_comap_killBlocksBelow_succ (V := V) hj i
  rw [← h, X_mem_comap_killBlocksBelow_iff hj i] at h1
  exact hi h1
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
