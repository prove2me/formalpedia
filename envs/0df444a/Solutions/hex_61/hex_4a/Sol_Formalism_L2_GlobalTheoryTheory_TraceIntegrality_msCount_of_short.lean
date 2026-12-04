-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_short
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:15:10.704339+00:00
-- url     : https://prove2.me/submissions/94e9fad5-fade-4b88-8383-1885563ec1ce

import Definitions.hex_f8.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsGram
import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Theorems.hex_e1.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_keyBound_of_shortAt
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_ac.hex_cb.Thm_Formalism_BasicNotions_factXm
import Theorems.hex_f7.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msCount_of_keys


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (C₀ : ℝ) (hC : 3 ≤ C₀)
    (h : ∀ u : D.what₂.Word,
      (∀ i ≤ D.R.m, ShortAt D u C₀ (D.sp.X i) (Tu D u ^ (2 * D.R.f)) (D.R.N i)) ∧
      ShortAt D u C₀ D.sp.X' 1 (D.R.N D.R.m - 1)) : MsCount D C₀ := by
  refine msCount_of_keys D C₀ (by linarith) fun u => ⟨fun i hi => ?_, ?_⟩
  · refine keyBound_of_shortAt D u C₀ hC _ _ _ ?_ (D.sp.X_rank i hi) ((h u).1 i hi)
    have := D.R.k_ge
    unfold Ranks.N
    omega
  · have hN : D.R.N D.R.m - 1 = D.R.rankX' := by
      have := Formalism.BasicNotions.factXm D.R
      omega
    refine keyBound_of_shortAt D u C₀ hC _ _ _ ?_ (by rw [D.sp.X'_rank, hN]) (h u).2
    rw [hN]
    unfold Ranks.rankX' Ranks.r
    have := D.R.k_ge
    omega
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
