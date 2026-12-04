-- Prove2me | solution 1 for CompanionTheory.PieriExpansion.Fd.dsExistsG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:09:45.5597+00:00
-- url     : https://prove2.me/submissions/d589ec4a-4d10-4fd9-ad9b-e3073c84908f

import Definitions.hex_41.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_FormalDegreeConstantDiscrete
import Definitions.hex_a7.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_FinalExists
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_27.hex_d9.Def_CompanionTheory_AutomorphicTheory_PieriRules_HarishChandraFormalDegree
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_35.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_G2_final_existsG_of
import Theorems.hex_3d.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiExists
import Theorems.hex_b0.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_final_existsG_of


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
theorem _root_.solution (ε : Fin n → Bool) (lam : Fin n → ℝ) (hl : IsHCParam lam) {h : ℝ}
    (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hh : G2.thrS ε < h) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε lam σ :=
  G2.final_existsG_of (fun _ => S7.psiExists) n ε lam hl h hg hh
end CompanionTheory.PieriExpansion.Fd
