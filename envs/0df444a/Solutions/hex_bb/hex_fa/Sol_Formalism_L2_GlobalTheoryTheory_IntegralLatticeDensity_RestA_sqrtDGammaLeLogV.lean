-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA.sqrtDGammaLeLogV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:48:10.872317+00:00
-- url     : https://prove2.me/submissions/d5a3edc8-6718-4799-ae3f-3fdc98a3b288

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ConjugateTorsionPointExists
import Definitions.hex_c5.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_4a.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarUniq
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_c3.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ExistsTorsionPointOfLattice
import Theorems.hex_4a.hex_ec.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_v_ge
import Theorems.hex_87.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_q_ge
import Theorems.hex_54.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_d_ge
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_05.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_AR_sqrt_pos
import Theorems.hex_d3.hex_a7.Thm_Formalism_L2_Th1_D_Pair_log_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical Formalism.MainNotions
open Formalism.L2.Th1 (F2.IsLat F2.HasCM)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
theorem _root_.solution (D : D7) : SqrtDGammaLeLogV D := by
  unfold SqrtDGammaLeLogV
  have hq := q_ge D
  have hd := d_ge D
  have hv := v_ge D
  have hsd : 0 < Real.sqrt (D.host.d : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsq0 : 0 ≤ Real.sqrt (D.host.q : ℝ) := Real.sqrt_nonneg _
  have hsq2 := Real.sq_sqrt (show (0 : ℝ) ≤ D.host.q by linarith)
  have hsq : (4 : ℝ) / 3 ≤ Real.sqrt (D.host.q : ℝ) := by nlinarith
  have hpos : 0 < Real.sqrt (D.host.q : ℝ) / 2 := by linarith
  have hm : Real.sqrt ((D.host.q : ℝ) * D.host.d) = Real.sqrt (D.host.q : ℝ) * Real.sqrt (D.host.d : ℝ) :=
    Real.sqrt_mul (by linarith) _
  have hlog : Real.log (Real.sqrt (D.host.q : ℝ) / 2 * Real.sqrt (D.host.d : ℝ)) ≤ Real.log D.host.v := by
    apply Real.log_le_log (by positivity)
    rw [hm] at hv
    linarith
  rw [Real.log_mul hpos.ne' hsd.ne'] at hlog
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (Real.sqrt (D.host.q : ℝ) / 2)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  linarith
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
