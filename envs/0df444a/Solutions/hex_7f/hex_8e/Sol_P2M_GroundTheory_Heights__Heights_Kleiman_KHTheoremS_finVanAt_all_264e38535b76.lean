-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_all_264e38535b76
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:36:23.627466+00:00
-- url     : https://prove2.me/submissions/7a7fbd8f-1e53-4cad-abc8-d59ad8020e38

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS
import Theorems.hex_0a.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_top_d9526fc5f6df
import Theorems.hex_fc.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_step_0ee0dd65036a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
theorem _root_.solution (hFree : KH.TheoremSFreeStatement) (hSES : KH.CechSESStatement)
    (hPF : KH.PrimeFiltStatement) (hS : IsNoetherianRing S) (n : ℕ) : FinVanAt S K ι n := by
  have key : ∀ t n : ℕ, ∑ k, (Fintype.card (ι k) - 1) < n + t → FinVanAt S K ι n := by
    intro t
    induction t with
    | zero => exact fun n h => finVanAt_top n h
    | succ t ih => exact fun n h => finVanAt_step hFree hSES hPF hS n (ih (n + 1) (by omega))
  exact key (∑ k, (Fintype.card (ι k) - 1) + 1) n (by omega)
end GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
