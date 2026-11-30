-- Prove2me | solution 1 for GlobalTheory.Mem.Top.NodeGap.gapHyp_of_nodes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:28:24.016069+00:00
-- url     : https://prove2.me/submissions/f3988e1c-b2d1-49c7-8cd9-abd90af3f945

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_f2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNodeGapGeRankPow
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GapHypOfNodes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.Mem GlobalTheory.Mem.Top
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.NodeGap
namespace GlobalTheory.Mem.Top.NodeGap
theorem _root_.solution (D : D7) (hm : 1801 ≤ D.R.m) (h : ℕ) (hh : 16 * (D.R.r : ℝ) ^ 19 ≤ (h : ℝ))
    (hb : ∀ τ, ∃ b1 : ℤ, ∀ j : Fin D.R.m, (D.hc τ).b j = (b1 : ℚ) + (j.1 : ℚ) * (h : ℚ)) :
    Formalism.L2.SG.ConcreteSettingExists.GapHyp D := by
  refine ⟨?_, ?_⟩
  · have h1 := D.R.m_add_three_le_k
    show 1801 ≤ D.R.k + D.R.m - 1
    omega
  · intro τ j hj
    obtain ⟨b1, hb1⟩ := hb τ
    rw [hb1 ⟨j.1 + 1, hj⟩, hb1 j]
    have h2 : 16 * D.R.r ^ 19 ≤ h := by exact_mod_cast hh
    have h3 : (16 * (D.R.r : ℚ) ^ 19) ≤ (h : ℚ) := by exact_mod_cast h2
    push_cast
    linarith
end GlobalTheory.Mem.Top.NodeGap
