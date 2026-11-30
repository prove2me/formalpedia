-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_proof_8ea11aabc00c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:48.788403+00:00
-- url     : https://prove2.me/submissions/e7164c1f-99b8-4570-bdef-3d73bed974f0

import Mathlib
import Definitions.hex_5a.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StCentreOverW
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PCentreOverW
import Theorems.hex_6a.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_imageZ_le_164589188eab
import Theorems.hex_67.hex_74.Thm_P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_or_eq_of_mem_minimalPrimes_ba6b7c52d98d
import Theorems.hex_2d.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_of_imageZ_eq_402c4fc63c28

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 PullbackElimination
namespace GroundTheory.Heights₂.Heights.Inter
namespace CentreOverW
theorem _root_.solution : CentreOverW.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' n s α W hv hP' hQ _ _ hW
  have := hP'.2.1.1
  intro R hR y hy
  have hQW : imageZ v P' ≤ W := le_sup_left.trans hW.1.1.2
  have hYW := CentreOverW.imageZ_le hv hQW R hR hy
  have := hy.1.1
  have := imageZ_isPrime_of_prime v P'
  have := imageZ_isPrime_of_prime v y
  rcases CentreOverW.eq_or_eq_of_mem_minimalPrimes hW.1 (Ideal.comap_mono hy.2.1) hYW with h | h
  · exact Or.inl (CentreOverW.eq_of_imageZ_eq hv hP' hQ hy.1 hy.2.1 h)
  · exact Or.inr ⟨hy.1, hy.2.1, h⟩
end CentreOverW
end GroundTheory.Heights₂.Heights.Inter
