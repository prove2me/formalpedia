-- Prove2me | solution 1 for GlobalTheory.RealisationValues.Proportional.evI_eq_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:08:59.068872+00:00
-- url     : https://prove2.me/submissions/2753143f-bc55-4e18-b7c7-6b2b39278fcf

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_be.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHoldStatement
import Definitions.hex_3d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGlobalModelGoodLevelAllPrimesStatement
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteIntegralChartCoverFlagSpace
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidPropertiesStatement
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_11.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemRangeOfValVLeOne
import Theorems.hex_7f.hex_32.Thm_GlobalTheory_RealisationValues_Proportional_frBor_map
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_cd.hex_62.Thm_Formalism_L2_Pj_valV_wchar_eq_one
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_60.hex_6e.Thm_GlobalTheory_Reg_evR_baseChange_of_isReduced
import Theorems.hex_40.hex_4f.Thm_GlobalTheory_T_frameBorel_groupoid_properties
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameNorm GlobalTheory.Reg
open GlobalTheory GlobalTheory.RealisationValues GlobalTheory.RealisationValues.Proportional
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.RealisationValues.Proportional
theorem _root_.solution (hL : EvLaws Xo c) (hU : IntDiagUnit Xo c) {L : Type} [Field L] [Algebra c.F L]
    {y₀ w : FrPt Xo c L} {t₀ : Ix Dw → Lˣ} (h₀ : FrBor t₀ y₀ w) (T : CDVR) (io : c.F →+* T.Fr)
    (y : IntFr Xo c T io) : letI := io.toAlgebra
    ∀ (ψ : L →ₐ[c.F] T.Fr), (∃ (z : FrPt Xo c T.Fr) (t : Ix Dw → T.Frˣ), FrMap ψ y₀ z ∧ FrBor t z y.1) →
      (∀ w' : FrPt Xo c T.Fr, FrMap ψ w w' → Integral T io w') →
      ∀ a n, ∀ f ∈ sec Xo c a n, ∃ u : T.Fr, valV T.V u = 1 ∧ evI y f = u * ψ (evR Xo c f w) := by
  letI := io.toAlgebra
  rintro ψ ⟨z, t, hz, ht⟩ hint a n f hf
  obtain ⟨w', hw'⟩ := hL.bc _ _ ψ w
  obtain ⟨-, hmul, hinv, -⟩ := GlobalTheory.T.frameBorel_groupoid_properties E H Dw l Xo c T.Fr
  have hb := hmul _ _ _ _ _ (hinv _ _ _ (frBor_map ψ h₀ hz hw')) ht
  refine ⟨_, valV_wchar_eq_one (ex Dw a n) _ (hU T io ⟨w', hL.test _ _, hint w' hw'⟩ y _ hb), ?_⟩
  rw [← GlobalTheory.Reg.evR_baseChange_of_isReduced E H Dw l Xo c hL a n f hf _ _ ψ _ _ hw']
  exact hL.wt a n f hf _ _ w' y.1 (hL.test _ _) y.2.1 hb
end GlobalTheory.RealisationValues.Proportional
