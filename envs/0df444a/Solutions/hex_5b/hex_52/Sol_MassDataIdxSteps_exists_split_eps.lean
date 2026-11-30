-- Prove2me | solution 1 for MassDataIdxSteps.exists_split_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:43:55.751159+00:00
-- url     : https://prove2.me/submissions/bcdba20e-3121-43ec-b6a3-7e3a73771d7e

import Definitions.hex_be.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVHA
import Definitions.hex_7e.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TwoPrimes
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CharZeroAdicCompletion
import Definitions.hex_8e.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjWeightVectorZero
import Definitions.hex_51.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitLatticeBasisExists
import Theorems.hex_c7.hex_fa.Thm_MassDataIdxSteps_embP_holds
import Theorems.hex_d9.hex_dc.Thm_MassDataIdxSteps_splitTheta_of
import Theorems.hex_0e.hex_ca.Thm_PIW_MassDataColumns_theta_eps_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X)
namespace MassDataIdxSteps
theorem _root_.solution : ∃ θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p,
    IsSplitEquiv X p θ ∧ θ (epsP X p) = (1, 0) := by
  obtain ⟨θ₀, h₀⟩ := splitTheta_of X p (embP_holds X p)
  rcases PIW.MassDataColumns.theta_eps_cases X p θ₀ h₀ with h | h
  · exact ⟨θ₀, h₀, h⟩
  · refine ⟨θ₀.trans (swapA X p), ?_, ?_⟩
    · intro t
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h₀ t]
      rfl
    · rw [AlgEquiv.trans_apply, h]
      rfl
end MassDataIdxSteps
