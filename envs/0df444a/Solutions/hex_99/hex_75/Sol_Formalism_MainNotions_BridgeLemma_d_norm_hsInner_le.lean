-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.d_norm_hsInner_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:31:43.67553+00:00
-- url     : https://prove2.me/submissions/f2a00ff5-6387-4fee-81ab-e250f12a6f74

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_c0.hex_48.Thm_Formalism_MainNotions_BridgeLemma_d_hsNormSq_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (A B : V →L[ℂ] W) :
    ‖hsInner A B‖ ≤ Real.sqrt (hsNormSq A) * Real.sqrt (hsNormSq B) := by
  rw [d_hsNormSq_eq, d_hsNormSq_eq]
  unfold hsInner
  calc ‖∑ i, ⟪B (stdOrthonormalBasis ℂ V i), A (stdOrthonormalBasis ℂ V i)⟫_ℂ‖
      ≤ ∑ i, ‖⟪B (stdOrthonormalBasis ℂ V i), A (stdOrthonormalBasis ℂ V i)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖A (stdOrthonormalBasis ℂ V i)‖ * ‖B (stdOrthonormalBasis ℂ V i)‖ :=
        Finset.sum_le_sum fun i _ => by rw [mul_comm]; exact norm_inner_le_norm _ _
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
end Formalism.MainNotions.BridgeLemma
