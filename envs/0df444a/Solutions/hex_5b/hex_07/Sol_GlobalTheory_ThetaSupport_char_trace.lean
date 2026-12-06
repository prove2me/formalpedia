-- Prove2me | solution 1 for GlobalTheory.ThetaSupport.char_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:43:52.597807+00:00
-- url     : https://prove2.me/submissions/fbf5542c-688e-4fc2-b313-65d91f78c481

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_6d.hex_84.Thm_GlobalTheory_SplitAnnihilator_trace_split
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.ThetaSupport
open GlobalTheory.IdemModTwo GlobalTheory.SplitHecke
variable {D : D7}
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
namespace GlobalTheory.ThetaSupport
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (he : SplitAt D v e) (a : AE D) :
    ψ (Algebra.trace (AF D.host.F) (AE D) (e * a)) = psiV D.host.F ψ v (GlobalTheory.SplitChart.comp he a) := by
  have h1 := GlobalTheory.SplitChart.sc_spec he 1
  rw [← GlobalTheory.SplitChart.comp_apply, map_one, mul_one] at h1
  have h2 := GlobalTheory.SplitAnnihilator.trace_split he (GlobalTheory.SplitChart.comp he a) 1
  rw [← h1, mul_assoc, he.1, mul_one, GlobalTheory.SplitChart.comp_apply, ← GlobalTheory.SplitChart.sc_spec he a] at h2
  rw [h2]
  rfl
end GlobalTheory.ThetaSupport
