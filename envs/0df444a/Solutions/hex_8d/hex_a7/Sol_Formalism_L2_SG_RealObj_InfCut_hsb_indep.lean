-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.hsb_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:28:48.894105+00:00
-- url     : https://prove2.me/submissions/5c74186b-4626-411a-b079-75f50edc098b

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Theorems.hex_5a.hex_6e.Thm_Formalism_L2_SG_RealObj_InfCut_hsb_eq_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
namespace Formalism.L2.SG.RealObj.InfCut
theorem _root_.solution [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ V') (c : OrthonormalBasis κ ℂ V') (A : V' →L[ℂ] V) :
    ∑ i, ‖A (b i)‖ ^ 2 = ∑ j, ‖A (c j)‖ ^ 2 := by

  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  haveI : CompleteSpace V' := FiniteDimensional.complete ℂ V'
  rw [hsb_eq_adj b A, hsb_eq_adj c A]
end Formalism.L2.SG.RealObj.InfCut
