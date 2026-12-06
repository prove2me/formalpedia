-- Prove2me | solution 1 for GlobalTheory.ColClassNumber.classNumber_closed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:33.615499+00:00
-- url     : https://prove2.me/submissions/cfb31eb4-10f3-454a-b403-c3a48211a37d

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_26.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassNumberAll
import Definitions.hex_48.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberClosed
import Theorems.hex_ad.hex_d3.Thm_GlobalTheory_ColClassNumber_classNumber_all
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ColClassNumber
open Formalism.MainNotions
theorem solution (𝒞 : FamClass) :
    Closed 𝒞 fun Fm _ => ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.ClassNumberFormula₂ (Fm.D x i) (Fm.ex x hx i).lev := by
  exact ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
    fun Fm _ _ _ x hx i => classNumber_all (Fm.D x i) (Fm.ex x hx i).lev⟩⟩
