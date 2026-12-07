-- Prove2me | solution 1 for GlobalTheory.LevTransl.levLam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:23:31.847842+00:00
-- url     : https://prove2.me/submissions/8947aa89-cd05-4b7f-94b7-75b8a28a00f4

import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_b9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatum
import Theorems.hex_aa.hex_af.Thm_GlobalTheory_LevTransl_finPt_symm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_4e.hex_f2.Thm_GlobalTheory_ExportSeries_Base_levLam_finPt
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.LevTransl
variable {D : D7} {S T : HSp D}
open GlobalTheory.ExportSeries.DualType Matrix
namespace GlobalTheory.LevTransl
theorem _root_.solution (B : Base S T) (ψ : Twist D Circle) (u : Bridge.Gf S) (h : u ∈ B.levJ ψ) :
    ((B.levLam ψ ⟨u, h⟩ : ℂˣ) : ℂ) = ((levFn B.F.βS (B.levS ψ) (fE u) : ℂˣ) : ℂ) := by
  have h' : finPt S (((GlobalTheory.ClassRegroup.finEquiv S).symm u : GfC S) : GA D S) ∈ B.levJ ψ := (finPt_symm u).symm ▸ h
  have e : (⟨u, h⟩ : B.levJ ψ) = ⟨_, h'⟩ := Subtype.ext (finPt_symm u).symm
  rw [e, B.levLam_finPt ψ h']
  rfl
end GlobalTheory.LevTransl
