-- Prove2me | solution 2 for Formalism.L2.G.Model.dual_edgeBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:06:11.900989+00:00
-- url     : https://prove2.me/submissions/c83f1abf-47ed-4e62-85c0-79090561a4aa

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Theorems.hex_22.hex_4f.Thm_Formalism_L2_G_Model_latDual_colSpan
import Theorems.hex_24.hex_e6.Thm_Formalism_L2_G_Model_det_invT
import Theorems.hex_6b.hex_ab.Thm_Formalism_L2_G_Model_dE_lb_D
import Theorems.hex_75.hex_40.Thm_Formalism_L2_G_Model_invT_mul_D
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.MainNotions.Pf14
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (p r : ℕ) (hp : (p : Qq) ≠ 0) (e : Edge W Qq k) (g : Matrix (Fin k) (Fin k) Qq)
    (h : IsEdgeBasis p r e g) : IsEdgeBasis p r e.dual ((g⁻¹).transpose * dE k r (p : Qq)) := by
  obtain ⟨hg, hsrc, htgt⟩ := h
  have htgt' : e.tgt = colSpan W (g * lb_D k r (p : Qq)) := htgt
  have hgD : IsUnit (g * lb_D k r (p : Qq)).det := by
    rw [Matrix.det_mul]; exact hg.mul (lb_D_det _ _ _ hp)
  refine ⟨?_, ?_, ?_⟩
  · rw [← invT_mul_D g hg r _ hp]
    exact det_invT _ hgD
  · show latDual e.tgt = _
    rw [htgt', latDual_colSpan _ hgD, invT_mul_D g hg r _ hp]
  · show latDual e.src = colSpan W ((g⁻¹).transpose * dE k r (p : Qq) * lb_D k r (p : Qq))
    rw [hsrc, latDual_colSpan g hg, Matrix.mul_assoc, dE_lb_D r _ hp, Matrix.mul_one]
end Formalism.L2.G.Model
