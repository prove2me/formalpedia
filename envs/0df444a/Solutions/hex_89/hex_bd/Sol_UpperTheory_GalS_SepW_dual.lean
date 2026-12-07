-- Prove2me | solution 1 for UpperTheory.GalS.SepW.dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:28:45.528209+00:00
-- url     : https://prove2.me/submissions/5efbfd89-0c40-41a2-a091-d0263816fd26

import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolOfUnr
import Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateCompletionIso
import Definitions.hex_78.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjGenTransportExists
import Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyDualTamePart
import Definitions.hex_bc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixCharpolySmul
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneLocalComponentDet
import Definitions.hex_e0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfIsPlaceOver
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_18.hex_1d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DzcDegOneFwd
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LabLPIsLabelActK
import Definitions.hex_e5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnrAtOfMulLeft
import Definitions.hex_33.hex_67.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolCoeffZero
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_c2.hex_1f.Thm_Formalism_HermitianLattices_Ext_L3_QuadAdj_exists_rep
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_6b.hex_d7.Thm_GlobalTheory_WeilDeligne_LabDual_charpoly_dualMap
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_32.hex_ff.Thm_PI_Residue_exists_rep
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.L2.Host Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.CuspRep GlobalTheory.LocLanglands GlobalTheory.HeightCounting GlobalTheory.SmGL GlobalTheory.SatakeFlip GlobalTheory.LocGL
open GlobalTheory.Mem.Chr hiding HChar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalS
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {B : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver B w}
namespace UpperTheory.GalS
namespace SepW
theorem _root_.solution {y : WD h} (k : SepW y) : SepW y.lpDual := by
  obtain ⟨k1, s, hs, k2⟩ := k
  obtain ⟨n, a, rfl⟩ := y.exists_rep
  rw [WD.tame_mk] at k1
  refine ⟨?_, s⁻¹, inv_mem hs, ?_⟩
  · rw [WD.lpDual_mk, WD.tame_mk]
    intro σ hσ
    rw [WDRep.dual_ρ, k1 σ⁻¹ (inv_mem hσ)]
    rfl
  · rw [WD.inePol_of_mem_Ine _ hs, WD.charPol_mk] at k2
    rw [WD.lpDual_mk, WD.inePol_of_mem_Ine _ (inv_mem hs), WD.charPol_mk, WDRep.dual_ρ, LabDual.charpoly_dualMap]
    convert k2 using 3
    exact Subtype.ext (inv_inv s)
end SepW
end UpperTheory.GalS
