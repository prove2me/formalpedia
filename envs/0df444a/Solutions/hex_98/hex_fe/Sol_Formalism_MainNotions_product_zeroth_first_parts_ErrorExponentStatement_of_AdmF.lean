-- Prove2me | solution 1 for Formalism.MainNotions.product_zeroth_first_parts.ErrorExponentStatement.of_AdmF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:45:23.050055+00:00
-- url     : https://prove2.me/submissions/55d24f7d-94b8-4dfe-b3ef-3517d54e65d5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm)
namespace Formalism.MainNotions.product_zeroth_first_parts
namespace ErrorExponentStatement
theorem _root_.solution {Fm : Formalism.MainNotions.FamP eps} {XF : ProvF Fm} {C : ℝ} (h : ErrorExponentStatement Fm XF C) (hadm : AdmF Fm XF) :
    Conclusion1Family Fm XF C ∧ Conclusion2Family Fm XF C ∧ Conclusion3Family Fm XF C ∧ Conclusion4 := by
  unfold ErrorExponentStatement at h
  unfold AdmF at hadm
  unfold Conclusion1Family Conclusion2Family Conclusion3Family
  obtain ⟨h2, hall⟩ := hadm
  obtain ⟨hrec, h4⟩ := h h2
  exact ⟨fun x hx i => (hrec x hx i (hall x hx i)).1, fun x hx i => (hrec x hx i (hall x hx i)).2.1,
    fun x hx i => (hrec x hx i (hall x hx i)).2.2, h4⟩
end ErrorExponentStatement
end Formalism.MainNotions.product_zeroth_first_parts
