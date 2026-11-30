-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.continuous_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:02:01.435657+00:00
-- url     : https://prove2.me/submissions/5cf24fb5-c910-40ff-96ee-a61cc4f258b2

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) : Continuous (fun g : Mx k r => psi k r z c g) := by
  unfold psi ell
  have h : Continuous (fun g : Mx k r => ∑ a : Fin r, if h : a.val + 1 < r then g (eI k r a) (eI k r ⟨a.val + 1, h⟩)
      else (g *ᵥ z) (eI k r a)) := by
    refine continuous_finsetSum _ fun a _ => ?_
    split_ifs with h
    · exact continuous_id.matrix_elem _ _
    · have h0 : Continuous (fun g : Mx k r => g *ᵥ z) := continuous_id.matrix_mulVec continuous_const
      exact (continuous_apply (eI k r a)).comp h0
  fun_prop
end Formalism.MainNotions.LowestKTypeMultiplicity
