-- Prove2me | solution 1 for Formalism.L2.G.Pend.full_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:24:59.946723+00:00
-- url     : https://prove2.me/submissions/26f67f33-0edb-4789-afa4-8d15162addee

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_f4.hex_74.Thm_Formalism_L2_G_Pend_pair_dy
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) :
    (Matrix.of fun i t : Fin (NN X.G.P.m X.t j) =>
      ∑ b, xd X Kc j v s x b i.val * yMat X Kc j v s b (Fin.castLE (NN_le X j) t)).det =
      algebraMap X.G.Kf (DA X Kc j) (Matrix.of fun a i : Fin (NN X.G.P.m X.t j) => x a i.val).det *
        (dyMat X Kc j v s).det := by
  have : (Matrix.of fun i t : Fin (NN X.G.P.m X.t j) =>
      ∑ b, xd X Kc j v s x b i.val * yMat X Kc j v s b (Fin.castLE (NN_le X j) t)) =
      ((Matrix.of fun a i : Fin (NN X.G.P.m X.t j) => x a i.val).map (algebraMap X.G.Kf (DA X Kc j))).transpose *
        dyMat X Kc j v s := by
    refine Matrix.ext fun i t => ?_
    rw [Matrix.of_apply, ← pair_dy, Matrix.mul_apply]
    rfl
  rw [this, Matrix.det_mul, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
end Formalism.L2.G.Pend
