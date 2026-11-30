-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_family_of_b559bc9c792c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:40:40.082584+00:00
-- url     : https://prove2.me/submissions/9afb07ef-1566-4cfb-ba1a-4c8c7b8914dd

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
import Theorems.hex_f6.hex_04.Thm_P2M_Formalism_MainNotions_BridgeLemma__generic_admissible_all_constants_0d10790402f4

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
theorem _root_.solution (hCl : 1 ≤ sCl Fm) (Cg cb Cu cT CT C0 A : ℝ)
    (hE : ∀ x (i : Fm.Ix x) u u', SameTermEquivalence (Fm.D x i) u u')
    (h23 : PositionCountFamilyGeneric Fm Cg cb Cu cT CT C0 A) (hS : SublatticeMeanFamily Fm Cg cb Cu cT CT C0 A)
    (hG : GenericThetaWeakFamily Fm Cg cb Cu cT CT C0 A) : VanishingOnXAndXPlusMass.adm7F Fm Cg cb Cu cT CT C0 A := by
  obtain ⟨C₀, hC⟩ := generic_admissible_all_constants Fm hCl Cg cb Cu cT CT C0 A hE h23 hS hG
  exact ⟨C₀, hC C₀ le_rfl⟩
end Formalism.MainNotions.BridgeLemma₂
