-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FmPowP.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:04.280401+00:00
-- url     : https://prove2.me/submissions/2ef2a76f-8f81-4c30-80cf-ccc39c259806

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Theorems.hex_d7.hex_b8.Thm_GlobalTheory_CompanionTheory_FmPowP_sel_ok
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_CompanionTheory_FmPowP_mconv_idem_idem
import Theorems.hex_30.hex_b4.Thm_GlobalTheory_CompanionTheory_FmPowP_sel_mul_ent
import Theorems.hex_7d.hex_bf.Thm_GlobalTheory_CompanionTheory_FmPowP_common_level
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_e2.hex_fc.Thm_GlobalTheory_WeylGL_IntM_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA
open scoped Classical
attribute [local instance] borelG borelF borelH
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FmPowP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {κ : Pl E → Type} [∀ w, Fintype (κ w)] {S : Set (Pl E)} {P : Finset (Pl E)} {B : Block E}
  {e : B.κ ≃ ∀ w : P, κ w} {U₁ U₂ : ∀ w : Pl E, Subgroup (GLw B.a w × GLw B.b w)} {L : LM κ B.a B.b}
variable (hAlg : FmAlg) (hAt : FmAtP) (hCM : Tail.ConvMul) (hAct : ActAlg) (hId : ActIdem) (hS : IsSection S)
  (hP : (↑P : Set (Pl E)) ⊆ S) (hU₁ : IsLev U₁) (hU₂ : IsLev U₂) (hok : L.Ok P) (hs : ∀ w, L.s w = idem (U₁ w))
  (ht : ∀ w, L.t w = idem (U₂ w))
  (hinv : ∀ w ∈ P, ∀ x y, ∀ u ∈ U₁ w, ∀ g, L.m w x y (u * g) = L.m w x y g ∧ L.m w x y (g * u) = L.m w x y g)
include hAlg hCM hok hS hP hU₁ hU₂ hs ht hinv
namespace GlobalTheory.CompanionTheory.FmPowP
theorem _root_.solution {Q₁ Q₂ : Finset (Pl E)} (hQ₁ : Q₁ ⊆ P) (hQ₂ : Q₂ ⊆ P) (hd : Disjoint Q₁ Q₂)
    (G : Unit × B.κ → H E B.a B.b → ℂ) (hG : ∀ i, OfLev S U₁ U₂ (G i)) :
    convF B.ν (fm S P B e (sel U₁ L (Q₁ ∪ Q₂))) G =
      convF B.ν (fm S P B e (sel U₁ L Q₁)) (convF B.ν (fm S P B e (sel U₁ L Q₂)) G) := by
  have o₁ := sel_ok hU₁ hok Q₁
  have o₂ := sel_ok hU₁ hok Q₂
  obtain ⟨f₁, -, hm, -, -⟩ := hAlg E κ S P B e hS hP (sel U₁ L Q₁) (sel U₁ L Q₂) o₁ o₂
  obtain ⟨f₂, -⟩ := hAlg E κ S P B e hS hP (sel U₁ L Q₂) (sel U₁ L Q₁) o₂ o₁
  have ht' : ((sel U₁ L Q₁).mul (sel U₁ L Q₂)).t = (sel U₁ L (Q₁ ∪ Q₂)).t := by
    funext w
    show PositivityTheory.Rg.BcN.F2.mconv (L.t w) (L.t w) = L.t w
    rw [ht w]
    exact mconv_idem_idem (hU₂.1 w).1 (hU₂.1 w).2
  have hf : fm S P B e ((sel U₁ L Q₁).mul (sel U₁ L Q₂)) = fm S P B e (sel U₁ L (Q₁ ∪ Q₂)) := by
    funext x y h
    unfold fm
    rw [sel_mul_ent hU₁ hs hinv hQ₁ hQ₂ hd, ht']
  obtain ⟨U, hUo, hUl⟩ := common_level fun i => (hG i).1
  rw [← hf, ← hm]
  exact (hCM E B Unit _ _ U G f₁ f₂ hUo hUl).1
end GlobalTheory.CompanionTheory.FmPowP
