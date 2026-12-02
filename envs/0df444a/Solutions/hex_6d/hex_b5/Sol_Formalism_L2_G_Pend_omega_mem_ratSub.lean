-- Prove2me | solution 1 for Formalism.L2.G.Pend.omega_mem_ratSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:15:09.175648+00:00
-- url     : https://prove2.me/submissions/5cfe4cb8-142e-4a60-9099-1d9d98a29970

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_9a.hex_6a.Thm_Formalism_L2_G_Pend_C_mem_ratSub
import Theorems.hex_3e.hex_b2.Thm_Formalism_L2_G_Pend_X_mem_ratSub
import Theorems.hex_70.hex_ef.Thm_Formalism_L2_G_Pend_two_mem_ratSub
import Theorems.hex_a4.hex_0f.Thm_Formalism_L2_G_Pend_inv_mem_ratSub
import Theorems.hex_71.hex_6c.Thm_Formalism_L2_G_Pend_dX_mem_ratSub
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution {W : WeierstrassCurve ℂ_[p]} {wq : PowerSeries ℂ_[p]} (hwq : wq ∈ ratSub p)
    (h1 : W.a₁ ∈ Wp p) (h3 : W.a₃ ∈ Wp p) : omegaW W wq ∈ ratSub p := by
  have hX := X_mem_ratSub (p := p)
  show (-(2 : PowerSeries ℂ_[p]) * wq - PowerSeries.X * dX wq) *
    (wq * (algebraMap ℂ_[p] (PowerSeries ℂ_[p]) W.a₁ * PowerSeries.X +
      algebraMap ℂ_[p] (PowerSeries ℂ_[p]) W.a₃ * PowerSeries.X ^ 3 * wq - 2))⁻¹ ∈ ratSub p
  exact Subring.mul_mem _
    (Subring.sub_mem _ (Subring.mul_mem _ (Subring.neg_mem _ two_mem_ratSub) hwq) (Subring.mul_mem _ hX (dX_mem_ratSub hwq)))
    (inv_mem_ratSub (Subring.mul_mem _ hwq (Subring.sub_mem _ (Subring.add_mem _ (Subring.mul_mem _ (C_mem_ratSub h1) hX)
      (Subring.mul_mem _ (Subring.mul_mem _ (C_mem_ratSub h3) (Subring.pow_mem _ hX 3)) hwq)) two_mem_ratSub)))
end Formalism.L2.G.Pend
