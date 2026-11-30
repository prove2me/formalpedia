-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.Sys.lift_apply
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T15:06:31.876303+00:00
-- url     : https://prove2.me/submissions/13579316-f1db-430b-8a25-f7f64d34f0ca

import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_c5.hex_3c.Def_Formalism_LocalToGlobal_CharacterGerms_ScaledSecondIntegral
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves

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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
variable {C : Type} [Field C] {V : VF C} {d : ℕ} {I J : Type} [Fintype I] [Fintype J]
open Formalism.L2.FormalSeriesBounds.Sys
variable {X : Cart V d I J} (S : Sys X)
namespace Formalism.L2.FormalSeriesBounds.Sys
theorem _root_.solution (h : I ⊕ J → C) (i : ℕ) (n : I ⊕ J) : S.lift h i n =
    (∑ b, S.co h b ^ (V.l ^ i) * S.cur b i n) +
      const0 (Sum.elim (0 : I → C) (fun j => h (Sum.inr j))) i n := by
  simp only [lift, Pi.add_apply, Finset.sum_apply, teich]
end Formalism.L2.FormalSeriesBounds.Sys
