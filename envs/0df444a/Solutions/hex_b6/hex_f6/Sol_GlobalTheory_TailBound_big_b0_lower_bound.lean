-- Prove2me | solution 1 for GlobalTheory.TailBound.big_b0_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:32:03.940238+00:00
-- url     : https://prove2.me/submissions/0f8eb584-5a27-476f-8b85-8d3c9f72b68f

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBoundStatement
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.TailBound
open Classical
variable {D : D7} (Y : ShimX D.what₂.Tau)
namespace GlobalTheory.TailBound
theorem _root_.solution (u : D.what₂.Tau → Fin Y.N → ℝ) (g : ℝ) (hg : 0 < g) :
    0 ≤ supAbs Y u / g ∧ 8 * (Y.N : ℝ) * (1 + supAbs Y u / g) ≤ bigB0 Y u g := by
  have h0 : 0 ≤ supAbs Y u := Real.iSup_nonneg fun _ => abs_nonneg _
  have hH : 0 ≤ supAbs Y u / g := div_nonneg h0 hg.le
  have hf : (1 : ℝ) ≤ D.R.f := by
    have : 0 < D.R.f := by unfold Ranks.f Ranks.n; positivity
    exact_mod_cast this
  have hN : (2 : ℝ) ≤ Y.N := by
    have h1 := Y.j_pos
    have h2 := Y.j_lt
    exact_mod_cast (by omega : 2 ≤ Y.N)
  refine ⟨hH, ?_⟩
  unfold bigB0
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hf (sq_nonneg (Y.N : ℝ))]
end GlobalTheory.TailBound
