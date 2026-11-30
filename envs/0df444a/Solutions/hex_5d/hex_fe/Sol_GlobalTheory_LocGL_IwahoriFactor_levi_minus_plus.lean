-- Prove2me | solution 1 for GlobalTheory.LocGL.IwahoriFactor.levi_minus_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:49:53.122533+00:00
-- url     : https://prove2.me/submissions/142de8a8-6fc2-405e-abac-c2061e6db8d1

import Mathlib
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJLeviMulJPlus
import Theorems.hex_6a.hex_12.Thm_GlobalTheory_LocGL_IwahoriFactor_conj_mem_jMinus
import Theorems.hex_db.hex_46.Thm_GlobalTheory_LocGL_IwahoriFactor_minus_levi_plus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.IwahoriFactor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n]
namespace GlobalTheory.LocGL.IwahoriFactor
theorem _root_.solution (e : (Σ a, m a) ≃ n) {g : GL n k} (hg : g ∈ proRad k e) :
    ∃ d ∈ jLevi k e, ∃ c ∈ jMinus k e, ∃ u ∈ jPlus k e, g = d * c * u := by
  obtain ⟨c, hc, d, hd, u, hu, rfl⟩ := minus_levi_plus e hg
  exact ⟨d, hd, _, conj_mem_jMinus e (inv_mem hd) hc, u, hu, by group⟩
end GlobalTheory.LocGL.IwahoriFactor
