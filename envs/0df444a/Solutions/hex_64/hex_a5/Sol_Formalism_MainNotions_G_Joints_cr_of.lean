-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.cr_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:58.185578+00:00
-- url     : https://prove2.me/submissions/c6b1f3c5-7842-476b-ac06-53d5209ff21c

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_9d.hex_47.Thm_Formalism_MainNotions_G_Joints_stab_wt_decomp
import Theorems.hex_0d.hex_34.Thm_Formalism_MainNotions_G_Joints_cr_in

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) (hE : IsGLRep E) (P : Submodule K V) [FiniteDimensional K P]
    (hP : Stab E P) (W : Submodule K V) (hWP : W ≤ P) (hW : Stab E W) :
    ∃ W' : Submodule K V, W' ≤ P ∧ Stab E W' ∧ W ⊓ W' = ⊥ ∧ W ⊔ W' = P :=
  cr_in D h2 E hE.1 P hP (fun x hx => stab_wt_decomp E hE.2.2 P (fun a y hy => hP a a y hy) x hx) W hWP hW
end Formalism.MainNotions.G.Joints
