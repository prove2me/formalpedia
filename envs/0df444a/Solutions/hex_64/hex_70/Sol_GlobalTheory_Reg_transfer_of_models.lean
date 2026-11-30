-- Prove2me | solution 1 for GlobalTheory.Reg.transfer_of_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:53:18.122419+00:00
-- url     : https://prove2.me/submissions/aaab5f42-b280-4f45-ac76-6ef3c6f988de

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_ef.hex_17.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsEveryFinitePlaceStatement
import Definitions.hex_3b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TransferLawOfNormalCharts
import Definitions.hex_8f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralityTrivialValuationsOfNormalAffineChartsStatement
import Definitions.hex_41.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NoCommonZeroOfFiniteValuesStatement
import Definitions.hex_0e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CombinedBoundAtTrivialValuationsOfCharts
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TransferBoundsAlgebraicToAllPointsOfModels
import Theorems.hex_e7.hex_41.Thm_GlobalTheory_Reg_Transfer_transferLaw_of_normalCharts
import Theorems.hex_85.hex_f3.Thm_GlobalTheory_Reg_combined_bound_at_trivial_valuations_of_charts
import Theorems.hex_9f.hex_f5.Thm_GlobalTheory_T_exists_normalCharts_everyFinitePlace
import Theorems.hex_bd.hex_c1.Thm_GlobalTheory_T_integrality_trivialValuations_of_normalAffineCharts
import Theorems.hex_e6.hex_08.Thm_GlobalTheory_T_noCommonZero_of_exists_finite_value


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg
namespace GlobalTheory.Reg
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), EvLaws Xo c → IntDiagUnit Xo c → (∀ la, ModelAt Xo c la) → (∀ (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Formalism.L2.PjFree.Unf Xo c σ r), Formalism.L2.PjFree.regular₂ Xo c U) ∧ ∀ C : ((E →+* ℂ) × ℕ → ℕ) → ℕ → Submodule c.F (Rul Xo c), (∀ a n, C a n ≤ sec Xo c a n) → Formalism.L2.PjFree.RegularityR1Quotient Xo c C ∧ Formalism.L2.PjFree.RegularityR2Quotient Xo c C := by
  intro hS E _ _ _ H Dw l Xo c hEv hInt hM
  have hN := fun la => GlobalTheory.T.exists_normalCharts_everyFinitePlace hS E H Dw l Xo c hEv hInt la (hM la)
  refine ⟨GlobalTheory.Reg.Transfer.transferLaw_of_normalCharts E H Dw l Xo c hN, fun C hC => ⟨?_, ?_⟩⟩
  · exact (GlobalTheory.T.integrality_trivialValuations_of_normalAffineCharts E H Dw l Xo c hN C hC).1
  · exact combined_bound_at_trivial_valuations_of_charts E H Dw l Xo c hN
      (fun la a n m ws hws hv => GlobalTheory.T.noCommonZero_of_exists_finite_value hS E H Dw l Xo c hEv la (hM la) a n m ws hws hv) C hC
end GlobalTheory.Reg
