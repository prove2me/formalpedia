-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelMoveDegree.difference_polynomial_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:26:19.685739+00:00
-- url     : https://prove2.me/submissions/8b757a78-175d-49f1-82fd-36182cc22de0

import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_1a.hex_3d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K2Hermitian
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_01.hex_9d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelMoveDegree
import Theorems.hex_8c.hex_18.Thm_Formalism_L2_KerInert_SecondKernelMoveDegree_polDY_wh
import Theorems.hex_a8.hex_be.Thm_Formalism_L2_KerInert_SecondKernelMoveDegree_weight_wI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelMoveDegree
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
  Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelHermitian
open MvPolynomial
namespace Formalism.L2.KerInert.SecondKernelMoveDegree
theorem _root_.solution : PolDYDeg := by
  intro D N N' s ν Q hQ α hα τ
  rw [← weight_wI τ α]
  exact polDY_wh (N' := N') s ν Q hQ τ (mem_support_iff.1 hα)
end Formalism.L2.KerInert.SecondKernelMoveDegree
