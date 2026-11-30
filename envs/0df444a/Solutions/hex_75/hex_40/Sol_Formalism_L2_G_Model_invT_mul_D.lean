-- Prove2me | solution 1 for Formalism.L2.G.Model.invT_mul_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:25:41.559048+00:00
-- url     : https://prove2.me/submissions/69b4364b-b963-46cf-9481-3b1e6c93d1b9

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Theorems.hex_68.hex_fc.Thm_Formalism_L2_G_Model_lb_D_dE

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
theorem _root_.solution (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) (r : ℕ) (c : Qq) (hc : c ≠ 0) :
    ((g * lb_D k r c)⁻¹).transpose = (g⁻¹).transpose * dE k r c := by
  have h1 : (g * lb_D k r c)⁻¹ = dE k r c * g⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (lb_D k r c), lb_D_dE r c hc, Matrix.one_mul,
      Matrix.mul_nonsing_inv g hg]
  rw [h1, Matrix.transpose_mul]
  congr 1
  exact Matrix.diagonal_transpose _
end Formalism.L2.G.Model
