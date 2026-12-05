-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ArchPI.archPI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:41.235243+00:00
-- url     : https://prove2.me/submissions/ec2f87b9-f34d-4e6b-8830-4b7657fd5567

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIso
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_d6.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeries
import Theorems.hex_b2.hex_98.Thm_GlobalTheory_CompanionTheory_ArchPI_isPIProj_of_equiv
import Theorems.hex_1c.hex_e5.Thm_GlobalTheory_CompanionTheory_ArchPI_exists_isPIProj_UJ
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_49.hex_50.Thm_GlobalTheory_AdelicU_Frames_exists_arch_frame
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArchPI
open CompanionTheory.Rg.Fl CompanionTheory.D.gk.admitted
namespace GlobalTheory.CompanionTheory.ArchPI
theorem _root_.solution : StArchPI := by
  intro F E _ _ _ _ _ σ hCM n J hJ w H _ _ _ _ ρ hρ
  obtain ⟨c, ε, hb⟩ := GlobalTheory.AdelicU.Frames.exists_arch_frame hCM hJ w
  obtain ⟨τ⟩ : Nonempty (GlobalTheory.AdelicU.EmbOver E w) := inferInstance
  let φ : GlobalTheory.AdelicU.GArch σ J w ≃ₜ* PI.UpqRep.UJ ε := GlobalTheory.FrameIsoReal.frameEquiv σ J hCM τ c hb
  obtain ⟨P, hP⟩ := exists_isPIProj_UJ ε H (ρ.comp φ.symm.toMulEquiv.toMonoidHom)
    (fun g v => hρ.norm_apply _ v) (fun v => (hρ.continuous_apply v).comp φ.symm.continuous)
  exact ⟨P, isPIProj_of_equiv φ.toMulEquiv ρ hP⟩
end GlobalTheory.CompanionTheory.ArchPI
