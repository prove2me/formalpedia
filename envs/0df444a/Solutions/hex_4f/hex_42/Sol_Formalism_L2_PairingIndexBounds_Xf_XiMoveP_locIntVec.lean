-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.locIntVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:51:01.771565+00:00
-- url     : https://prove2.me/submissions/c1a47e47-3331-4bbe-9b28-72c205f56ce9

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_93.hex_c5.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_locInt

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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution {ι : Type*} [Fintype ι] (a : ι → D.host.K) (h : ∀ i, Ip D lam (a i)) :
    ∃ s : ℕ, Nat.Coprime s p ∧ ∃ u : ι → 𝓞 D.host.K, ∀ i, (s : D.host.K) * a i = (u i : D.host.K) := by
  classical
  choose s hs u hu using fun i => locInt D lam (a i) (h i)
  refine ⟨∏ i, s i, Nat.Coprime.prod_left (fun i _ => hs i),
    fun i => ((∏ j ∈ Finset.univ.erase i, s j : ℕ) : 𝓞 D.host.K) * u i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  push_cast
  rw [mul_assoc, hu i]
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
