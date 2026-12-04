-- Prove2me | solution 1 for CompanionTheory.Rg.Fl.flath_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:09.346774+00:00
-- url     : https://prove2.me/submissions/fed9ae9c-7d79-4509-991f-e67ef4390b79

import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_75.hex_25.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_AdmissibleOf
import Theorems.hex_71.hex_ef.Thm_CompanionTheory_Rg_Fl_admissible_of
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_25.hex_96.Thm_GlobalTheory_AdelicU_commute_embArch
import Theorems.hex_d0.hex_3b.Thm_GlobalTheory_AutMult_continuous_embPl
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_Doubling_nonarchimedeanGroup_GLoc
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.AutMult
open GlobalTheory.PRep (fixed)
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.Fl
namespace CompanionTheory.Rg.Fl
theorem _root_.solution (hL : LocPI) (hP : StProj) (hV : StFixVec) (hF : StFactor) (hA : StArchPI) (hI : StIso) (hO : StOp)
    (hT : StTensor) : GlobalTheory.Published.FlathTensorProduct := by
  intro F E _ _ _ _ _ σ hc n J hJ H _ _ π hπ
  haveI := hπ.complete
  haveI := hπ.irred.1
  have hcomm : ∀ v x g, projPl σ J v g = 1 → Commute (embPl σ J v x) g := by
    rintro (w | v) x g hg
    · exact commute_embArch σ J x hg
    · exact commute_emb σ J x hg
  have hu : ∀ v, IsUnitaryRep (π.comp (embPl σ J v)) := fun v => isUnitaryRep_comp hπ.unitary (continuous_embPl σ J v)
  have hproj : ∀ v, ∃ P, IsPIProj (π.comp (embPl σ J v)) P := by
    rintro (w | v)
    · exact hA F E σ hc n J hJ w H _ (hu (.inl w))
    · haveI := GlobalTheory.Doubling.nonarchimedeanGroup_GLoc σ J v
      have h1 : IsUnitaryRep (π.comp (emb σ J v)) := hu (.inr v)
      obtain ⟨U, x, ho, hx, hfix⟩ := hV _ H _ h1.norm_apply h1.continuous_apply
      obtain ⟨K, hKU, M, hM⟩ := hL F E σ hc n J hJ v U ho
      obtain ⟨P, hP1, hP2, hP3⟩ := hP _ H _ h1.norm_apply K
      refine ⟨P, fun h0 => hx ?_, ContinuousLinearMap.ext fun y => hP1.2.1 _ (hP1.1 y), hP2, hP3, M,
        hM H _ h1.norm_apply P hP1⟩
      rw [← hP1.2.1 x fun k hk => hfix k (hKU hk), h0]; rfl
  have hR : ∀ v, ∃ δ : IrrU (GPl σ J v), HasCompPl σ J v δ.π π := fun v => by
    obtain ⟨P, hP'⟩ := hproj v
    obtain ⟨W, hW⟩ := hF _ _ H π hπ.unitary.norm_apply hπ.irred _ _ (projPl_embPl_self σ J v) (hcomm v) P hP'
    exact hI _ _ H π hπ _ _ (continuous_embPl σ J v) (projPl_embPl_self σ J v) (hcomm v) W hW
  choose R hR using hR
  obtain ⟨ξ, B, h⟩ := hT hO hV (admissible_of hL hP) F E σ hc n J hJ H π hπ R hR
  exact ⟨R, ξ, B, h⟩
end CompanionTheory.Rg.Fl
