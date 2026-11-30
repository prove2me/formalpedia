-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.abs_pointwise_mono_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:29.617339+00:00
-- url     : https://prove2.me/submissions/e7580a4f-4942-4872-af92-ebeee418c798

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Theorems.hex_92.hex_83.Thm_Formalism_MainNotions_BridgeLemma_one_le_lossP
import Theorems.hex_5e.hex_40.Thm_Formalism_MainNotions_BridgeLemma_lossP_mono
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT C0 A C1 C C₂ : ℝ} (hC : 0 ≤ C) (h : C ≤ C₂)
    (H : VanishingOnXAndXPlusBranching.Conclusion4 D large₂ C' Cl Cg cb Cu cT CT C0 A C1 C) : VanishingOnXAndXPlusBranching.Conclusion4 D large₂ C' Cl Cg cb Cu cT CT C0 A C1 C₂ := by
  intro τ w w' hTT θ hθ W hW S hS hdeg γ p hp θ' hθ' νR hν hH hD
  have h0 := H τ w w' hTT θ hθ W hW S hS hdeg γ p hp θ' hθ' νR hν hH hD
  refine le_trans h0 ?_
  have hv : 0 < D.host.v := lt_of_lt_of_le one_pos hH.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hP := lossP_mono large₂.sc.b D.R.m W.z W.z' γ p (one_le_b large₂) hC h
  have hP0 : 0 ≤ lossP large₂.sc.b C D.R.m W.z W.z' γ p :=
    le_trans zero_le_one (one_le_lossP large₂.sc.b D.R.m W.z W.z' γ p (one_le_b large₂) hC)
  have hq : C / (D.R.k * D.host.v) ≤ C₂ / (D.R.k * D.host.v) :=
    div_le_div_of_nonneg_right h (mul_nonneg hk hv.le)
  have hq0 : 0 ≤ C / (D.R.k * D.host.v) := div_nonneg hC (mul_nonneg hk hv.le)
  have hpw := pow_le_pow_left₀ hq0 hq (D.R.rS * (D.R.k - 2 - D.R.rS))
  exact mul_le_mul_of_nonneg_right (mul_le_mul hP hpw (pow_nonneg hq0 _) (le_trans hP0 hP))
    (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _))
end Formalism.MainNotions.BridgeLemma
