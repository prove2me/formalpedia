-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__generic_theta_family_of_83c64512f9e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:39:47.695457+00:00
-- url     : https://prove2.me/submissions/d53f8313-ff69-4730-a956-8c4cb85f8b59

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
import Theorems.hex_07.hex_9e.Thm_P2M_Formalism_MainNotions_BridgeLemma__generic_theta_of_weak_d3459f72a0b2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (Cg cb Cu cT CT C0 A : ℝ) (h : GenericThetaWeakFamily Fm Cg cb Cu cT CT C0 A) :
    GenericThetaFamily Fm Cg cb Cu cT CT C0 A := by
  obtain ⟨C₀, hC⟩ := h
  refine ⟨C₀, fun C hCC => ?_⟩
  obtain ⟨x0, hx⟩ := hC C hCC
  exact ⟨x0, fun x hx' i u u' => generic_theta_of_weak (Fm.D x i) (Fm.L x i) u u' (hx x hx' i u u')⟩
end Formalism.MainNotions.BridgeLemma₂
