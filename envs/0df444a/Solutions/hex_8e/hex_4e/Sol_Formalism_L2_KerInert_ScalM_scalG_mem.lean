-- Prove2me | solution 1 for Formalism.L2.KerInert.ScalM.scalG_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:39.600604+00:00
-- url     : https://prove2.me/submissions/925d144c-cddc-44d3-8f44-111996d1c182

import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_fc.hex_09.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_SameChart
import Definitions.hex_dd.hex_c2.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MInvFdOfCharts
import Theorems.hex_e2.hex_25.Thm_Formalism_L2_KerInert_ScalM_qbar_zpow_mem
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ScalM
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F
variable {p : ℕ} [Fact p.Prime] {D : D7} (X : Sys p) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (fd : FData X D)
  (χ : TaylorLogMetric.IdE D → ℂ) (muT : ℕ → (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)ˣ → ℂ)
  (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
variable {X hfin fd χ muT lam}
namespace Formalism.L2.KerInert.ScalM
theorem _root_.solution (hmu : MuAlg muT) (hχ : ChiAlg χ) (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) :
    KG.scalG fd χ muT j La La' ∈ TaylorLogMetric.Qbar := by
  have hcf : Base.chiFac χ _ _ (fd.kerN j La) (fd.kerN (j + 1) La') ∈ TaylorLogMetric.Qbar := by
    unfold Base.chiFac
    exact TaylorLogMetric.Qbar.mul_mem (qbar_zpow_mem (hχ _) _) (qbar_zpow_mem (hχ _) _)
  unfold KG.scalG
  exact TaylorLogMetric.Qbar.mul_mem (TaylorLogMetric.Qbar.mul_mem (TaylorLogMetric.Qbar.mul_mem (TaylorLogMetric.Qbar.mul_mem (hmu _ _) (TaylorLogMetric.Qbar.inv_mem (hmu _ _)))
    (TaylorLogMetric.Qbar.inv_mem hcf)) (qbar_zpow_mem (hχ _) _)) (qbar_zpow_mem (hχ _) _)
end Formalism.L2.KerInert.ScalM
