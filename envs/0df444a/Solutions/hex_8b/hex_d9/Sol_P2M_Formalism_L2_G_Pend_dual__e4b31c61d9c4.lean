-- Prove2me | solution 1 for P2M_Formalism_L2_G_Pend_dual__e4b31c61d9c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:04:14.237595+00:00
-- url     : https://prove2.me/submissions/646cd29d-edeb-40af-9a00-7f171e8dd60c

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
variable {n' : ℕ} (B : OmBasis p n')
namespace Formalism.L2.G.Pend
theorem _root_.solution (i i' : Fin (n' / 2)) :
    ∑ r, (sigW p)^[2 * i.val] (B.omS r) * (sigW p)^[2 * i'.val] (B.om r) = if i = i' then 1 else 0 := by
  let A : Matrix (Fin (n' / 2)) (Fin (n' / 2)) (WW p) := fun r i => (sigW p)^[2 * i.val] (B.om r)
  let Bm : Matrix (Fin (n' / 2)) (Fin (n' / 2)) (WW p) := fun i r => (sigW p)^[2 * i.val] (B.omS r)
  have h1 : A * Bm = 1 := by
    refine Matrix.ext fun r r' => ?_
    rw [Matrix.mul_apply, Matrix.one_apply, ← B.dual r r']
    apply Finset.sum_congr rfl
    intro i _
    exact (iterate_map_mul (sigW p) _ _ _).symm
  have h2 : Bm * A = 1 := mul_eq_one_comm.1 h1
  have h3 := congrFun (congrFun h2 i) i'
  rw [Matrix.mul_apply, Matrix.one_apply] at h3
  exact h3
end Formalism.L2.G.Pend
