-- Prove2me | solution 1 for Formalism.MainNotions.J.family_levelPrime_summary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:00:05.926446+00:00
-- url     : https://prove2.me/submissions/e8b2e80e-9a86-4ea0-ac2a-528bb62ae415

import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_f7.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLd
import Theorems.hex_d6.hex_c0.Thm_Formalism_MainNotions_J_levelPrime_summary_of_fifth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C C1 : ℝ) (hC1 : 0 ≤ C1)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      (∀ u, product_first_zeroth_parts.Conclusion2 (Fm.D x i) u) ∧ (∀ u, product_first_zeroth_parts.Conclusion5 (Fm.D x i) u C) ∧ LocSpan (Fm.D x i) ∧
      LenAtT (Fm.D x i) (Fm.L x i) ∧
      LevelPrimeSizeBounds (Fm.D x i) (Fm.L x i) C1 ∧ ∀ u, product_first_zeroth_parts.HidaSetting (Fm.D x i) u) :
    LocalQuadraticParts.LevelTFamily Fm := by
  obtain ⟨x0, hx0⟩ := hE
  refine ⟨4 * C1, max x0 (Fm.x1 + 1), fun x hx i => ?_⟩
  have hxx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_max_right x0 (Fm.x1 + 1)) hx
    linarith
  obtain ⟨h2, h5, hLoc, hLen, hS, hSet⟩ := hx0 x hxx0 i
  exact levelPrime_summary_of_fifth (Fm.D x i) (Fm.L x i) C C1 h2 h5 (Fm.nuDef x hx1 i) (Fm.ex x hx1 i).lat.atT hLoc hLen hS
    hSet hC1
end Formalism.MainNotions.J
