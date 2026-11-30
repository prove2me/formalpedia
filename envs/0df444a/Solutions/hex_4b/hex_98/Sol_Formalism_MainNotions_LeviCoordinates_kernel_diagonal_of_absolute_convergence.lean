-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.kernel_diagonal_of_absolute_convergence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:20.961278+00:00
-- url     : https://prove2.me/submissions/37ac0437-c515-48a1-afcb-362389c5bc7a

import Definitions.hex_bf.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfL2UnfoldIdempotent
import Definitions.hex_3e.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkaMeasKabRight
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkbLeOneAddSq
import Definitions.hex_18.hex_ad.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkpCoefCont
import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Theorems.hex_43.hex_56.Thm_Formalism_MainNotions_LeviCoordinates_rrk_steps_of_abs
import Theorems.hex_43.hex_a1.Thm_Formalism_MainNotions_LeviCoordinates_kernel_diagonal_of_L2_unfold_idempotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hd : RegData X) (hu : UnimodA X) (hφ : PhiIdem X) (hK : AbsKernelSquareIntegrable X) :
    X.KernelDiag := by
  obtain ⟨a, b, c⟩ := rrk_steps_of_abs X hd hu hφ hK
  exact kernel_diagonal_of_L2_unfold_idempotent X hd.1 a b c
end Formalism.MainNotions.LeviCoordinates
