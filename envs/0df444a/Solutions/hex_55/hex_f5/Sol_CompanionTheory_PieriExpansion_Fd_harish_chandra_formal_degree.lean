-- Prove2me | solution 1 for CompanionTheory.PieriExpansion.Fd.harish_chandra_formal_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:09:44.972528+00:00
-- url     : https://prove2.me/submissions/8923fc58-0dbc-44a4-a6ed-2c722508b727

import Definitions.hex_41.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_FormalDegreeConstantDiscrete
import Definitions.hex_a7.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_FinalExists
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_27.hex_d9.Def_CompanionTheory_AutomorphicTheory_PieriRules_HarishChandraFormalDegree
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_33.hex_76.Thm_PIW_HCFdeg_formal_degree_abstract_form
import Theorems.hex_43.hex_dc.Thm_PI_UnitaryGroupMassFormula_FdegHpk_fdegOf_eq
import Theorems.hex_c1.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_G2_formal_degree_constant_measure
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_3d.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiExists
import Theorems.hex_61.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_exists_isPsiFor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open CompanionTheory CompanionTheory.PieriExpansion CompanionTheory.PieriExpansion.Fd
open PI.UpqRep ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace CompanionTheory.PieriExpansion.Fd
theorem _root_.solution : HCFdegG := by
  intro n ε hp hq
  obtain ⟨c, hc, hF⟩ := G2.formal_degree_constant_measure n ε
  refine ⟨c, hc, fun lam H _ _ _ σ hl hσ h hg hh => ?_⟩
  have := hσ.2.1
  obtain ⟨d, hd⟩ := PIW.HCFdeg.formal_degree_abstract_form n ε H σ hσ.2.2.1 hσ.2.2.2.1 hσ.2.2.2.2.1
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h8 : 8 * (n : ℝ) * (S7.q0 ε : ℝ) < h := by
    have h16 := (le_max_right _ _).trans_lt (lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hh)
    have hs : 0 ≤ Real.sqrt (2 * (S7.q0 ε : ℝ)) := Real.sqrt_nonneg _
    have hnq : 0 ≤ (n : ℝ) * (S7.q0 ε : ℝ) := by positivity
    nlinarith
  have h1 := hF lam H σ v hl hσ h hg hh hp hq (fun μ hμ hgμ => by
    obtain ⟨T⟩ := HW.kType_exists ε μ hμ
    obtain ⟨Ψ, hP, -⟩ := exists_isPsiFor S7.psiExists T hμ hgμ (le_min hp hq) h8
    exact ⟨T, Ψ, hP⟩) hv
  have h2 := PI.UnitaryGroupMassFormula.FdegHpk.fdegOf_eq (muG ε) σ d v hd hv
  have h3 : d = c * fdegHC lam := h2.symm.trans h1
  rwa [← h3]
end CompanionTheory.PieriExpansion.Fd
