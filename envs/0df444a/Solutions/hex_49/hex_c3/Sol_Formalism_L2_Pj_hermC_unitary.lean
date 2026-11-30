-- Prove2me | solution 1 for Formalism.L2.Pj.hermC_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:31:48.122954+00:00
-- url     : https://prove2.me/submissions/29add4c8-70e6-4361-be60-1ac3d06b14f2

import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Theorems.hex_7b.hex_a2.Thm_Formalism_L2_Pj_hermC_dot
import Theorems.hex_0c.hex_d3.Thm_Formalism_L2_Pj_star_mulVec_fx
import Theorems.hex_d7.hex_02.Thm_Formalism_L2_Pj_mulVec_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace Formalism.L2.Pj
theorem _root_.solution (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (Γ : Matrix (Fin r) (Fin r) ℂ)
    (hu : Γᵀ * G.map τ * Γ.map (starRingEnd ℂ) = G.map τ) (u w : Fin r → ℂ) :
    hermC τ G (Γ *ᵥ u) (Γ *ᵥ w) = hermC τ G u w := by
  rw [hermC_dot, hermC_dot, star_mulVec_fx, mulVec_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hu]
end Formalism.L2.Pj
