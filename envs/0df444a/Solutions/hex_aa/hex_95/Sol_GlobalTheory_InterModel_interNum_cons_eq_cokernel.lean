-- Prove2me | solution 1 for GlobalTheory.InterModel.interNum_cons_eq_cokernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:05:35.369152+00:00
-- url     : https://prove2.me/submissions/8bb3de62-290a-4026-9894-6036c6ab9345

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Theorems.hex_30.hex_8e.Thm_GlobalTheory_interNum_cokernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
namespace GlobalTheory.InterModel
theorem _root_.solution (F : X.Modules) {M : LB X} (hM : M.IsLB) (σ : LB.Sec M)
    [Mono (cut F hM σ)] (hF : FiniteCohTwists k F) {d : ℕ} {P : Fin d → LB X}
    (hP : ∀ i, (P i).IsLB) :
    interNum k F (Fin.cons M P : Fin (d + 1) → LB X) = interNum k (cokernel (cut F hM σ)) P := by
  rw [interNum_cons k F hM hP,
    interNum_cokernel _ hP (hF.twist (Twist.isLB_lbZPow hM (-1))) hF]
end GlobalTheory.InterModel
