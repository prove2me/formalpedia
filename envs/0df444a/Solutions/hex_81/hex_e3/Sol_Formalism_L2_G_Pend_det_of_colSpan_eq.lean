-- Prove2me | solution 1 for Formalism.L2.G.Pend.det_of_colSpan_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:44.90175+00:00
-- url     : https://prove2.me/submissions/f9725c45-670e-42b0-8b5e-7c52a0bbf366

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Theorems.hex_92.hex_c0.Thm_Formalism_L2_G_Pend_exists_mul_of_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
variable {W}
namespace Formalism.L2.G.Pend
theorem _root_.solution [IsDomain W] [IsFractionRing W Qq] {k : ℕ} (g g' : Matrix (Fin k) (Fin k) Qq)
    (hg : IsUnit g.det) (h : colSpan W g = colSpan W g') : ∃ u : Wˣ, g'.det = g.det * algebraMap W Qq u := by
  have hmd : ∀ M : Matrix (Fin k) (Fin k) W, (M.map (algebraMap W Qq)).det = algebraMap W Qq M.det := by
    intro M
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  obtain ⟨A, hA⟩ := exists_mul_of_le g g' h.symm.le
  obtain ⟨B, hB⟩ := exists_mul_of_le g' g h.le
  have hAB : A.map (algebraMap W Qq) * B.map (algebraMap W Qq) = 1 := by
    have hg' : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).mpr hg
    have h2 : g * (A.map (algebraMap W Qq) * B.map (algebraMap W Qq)) = g * 1 := by
      rw [mul_one, ← mul_assoc, ← hA, ← hB]
    exact hg'.mul_left_cancel h2
  have hdet : IsUnit A.det := by
    have h3 := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one, hmd, hmd, ← map_mul] at h3
    have h4 : A.det * B.det = 1 := IsFractionRing.injective W Qq (by rw [h3, map_one])
    exact isUnit_iff_exists_inv.mpr ⟨_, h4⟩
  refine ⟨hdet.unit, ?_⟩
  rw [hA, Matrix.det_mul, IsUnit.unit_spec, hmd]
end Formalism.L2.G.Pend
