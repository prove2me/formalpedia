-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.abs_le_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:37:16.039311+00:00
-- url     : https://prove2.me/submissions/cc6edf03-850e-43f4-879d-f9e2df2351a0

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (i : Fin (N + 1)) (m : Fin n) :
    |mu i m| ≤ ∑ i, ∑ m, |mu i m| :=
  calc |mu i m| ≤ ∑ m, |mu i m| :=
        Finset.single_le_sum (f := fun m => |mu i m|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ m, |mu i m|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
end Formalism.MainNotions.G.Joints
