-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.emb_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:59:18.493229+00:00
-- url     : https://prove2.me/submissions/8ad0bd14-d225-43de-a9c2-67986d58f16a

import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Definitions.hex_37.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TensOpMaps
import Theorems.hex_a7.hex_ab.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_tensOp_maps
import Theorems.hex_20.hex_63.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_tensOp_inj
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_aa.hex_b6.Thm_GlobalTheory_DiscSMO_ext_res
import Theorems.hex_8e.hex_59.Thm_GlobalTheory_LatVecPair_exists_extend
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_a0.hex_d9.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_isStable_indFin
import Theorems.hex_d5.hex_9c.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_lie_mem_indSub
import Theorems.hex_26.hex_52.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_Main_act_cpt_val
import Theorems.hex_3d.hex_ab.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_Main_act_fin_val
import Theorems.hex_8a.hex_07.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_Main_finVec_of_equiv
import Theorems.hex_26.hex_cd.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ext_res
import Theorems.hex_7a.hex_6b.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_left
import Theorems.hex_d1.hex_14.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_levi
import Theorems.hex_b2.hex_9c.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_lie
import Theorems.hex_f6.hex_19.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_mem_Sm
import Theorems.hex_e3.hex_94.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_rt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
open PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.Rs.InducedTensorMap.Main PositivityTheory.Rg.Rs.ParabolicProjection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
theorem _root_.solution {U₁ U₁' : Submodule ℂ (Sm E r)} {U₂ U₂' : Submodule ℂ (Sm E s)} {g₁ : Sm E r →ₗ[ℂ] Sm E r}
    {g₂ : Sm E s →ₗ[ℂ] Sm E s} (hU₁ : IsStable U₁) (hU₂ : IsStable U₂) (hm₁ : ∀ ψ ∈ U₁, g₁ ψ ∈ U₁')
    (hm₂ : ∀ ψ ∈ U₂, g₂ ψ ∈ U₂') (hn₁ : ∀ ψ ∈ U₁, g₁ ψ = 0 → ψ = 0) (hn₂ : ∀ ψ ∈ U₂, g₂ ψ = 0 → ψ = 0)
    (he₁ : ∀ o, ∀ ψ ∈ U₁, g₁ (act o ψ) = act o (g₁ ψ)) (he₂ : ∀ o, ∀ ψ ∈ U₂, g₂ (act o ψ) = act o (g₂ ψ)) :
    Emb (indSub U₁ U₂ ⊓ finVec (cptRep E (r + s))) (· ∈ indSub U₁' U₂' ⊓ finVec (cptRep E (r + s))) := by
  have H : Good U₁ U₂ g₁ g₂ := ⟨hU₁, hU₂, he₁, he₂⟩
  have hV : IsStable (indSub U₁ U₂ ⊓ finVec (cptRep E (r + s))) := by
    have h := isStable_indFin hU₁ hU₂
    rwa [show {φ : Sm E (r + s) | MemInd2 U₁ U₂ φ ∧ φ ∈ finVec (cptRep E (r + s))} =
      ((indSub U₁ U₂ ⊓ finVec (cptRep E (r + s)) : Submodule ℂ (Sm E (r + s))) : Set (Sm E (r + s))) from
      Set.ext fun _ => Iff.rfl, Submodule.span_eq] at h
  let L : (indSub U₁ U₂ ⊓ finVec (cptRep E (r + s)) : Submodule ℂ (Sm E (r + s))) →ₗ[ℂ] Sm E (r + s) :=
    { toFun := fun φ => ⟨ind g₁ g₂ φ.1.1, ind_mem_Sm H (Submodule.mem_inf.1 φ.2).1 (Submodule.mem_inf.1 φ.2).2⟩
      map_add' := fun φ ψ => Subtype.ext (map_add (ind g₁ g₂) φ.1.1 ψ.1.1)
      map_smul' := fun c φ => Subtype.ext (map_smul (ind g₁ g₂) c φ.1.1) }
  obtain ⟨T', hT'⟩ := LinearMap.exists_extend L
  have e : ∀ φ (hφ : φ ∈ indSub U₁ U₂ ⊓ finVec (cptRep E (r + s))), (T' φ).1 = ind g₁ g₂ φ.1 := fun φ hφ =>
    congrArg Subtype.val (LinearMap.congr_fun hT' ⟨φ, hφ⟩)
  have heq : ∀ o, ∀ φ ∈ indSub U₁ U₂ ⊓ finVec (cptRep E (r + s)), T' (act o φ) = act o (T' φ) := by
    intro o φ hφ
    have ho := hV o φ hφ
    obtain ⟨hI, hK⟩ := Submodule.mem_inf.1 hφ
    apply Subtype.ext
    rw [e _ ho]
    cases o with
    | fin g =>
      rw [act_fin_val, act_fin_val, e _ hφ]
      funext x
      exact ind_rt H hI 1 g x
    | cpt k =>
      rw [act_cpt_val, act_cpt_val, e _ hφ]
      funext x
      exact ind_rt H hI k 1 x
    | lie X =>
      change ind g₁ g₂ (lie E (r + s) X φ).1 = lieD X (T' φ).1
      rw [e _ hφ]
      exact ind_lie H hI hK X (lie_mem_indSub hU₁ hU₂ hI hK X)
  refine ⟨T', fun φ hφ => ?_, fun φ hφ h0 => ?_, heq⟩
  · obtain ⟨hI, hK⟩ := Submodule.mem_inf.1 hφ
    refine Submodule.mem_inf.2 ⟨⟨fun u x => ?_, fun k g => ?_⟩, finVec_of_equiv heq hφ hK⟩
    · change (T' φ).1 (unip u * x) = (T' φ).1 x
      rw [e φ hφ]
      exact ind_left H hI u x
    · change res (cf (r + s) k g) (T' φ).1 ∈ tens2 U₁' U₂'
      rw [e φ hφ, ind_levi H hI k g]
      exact tensOp_maps hm₁ hm₂ (hI.2 k g)
  · obtain ⟨hI, hK⟩ := Submodule.mem_inf.1 hφ
    have hz : ind g₁ g₂ φ.1 = 0 := by
      rw [← e φ hφ, h0]
      rfl
    apply Subtype.ext
    refine ext_res hI.1 (fun _ _ => rfl) fun k g => ?_
    have h2 := ind_levi H hI k g
    rw [hz] at h2
    have h1 := tensOp_inj hn₁ hn₂ (hI.2 k g) (h2.symm.trans (map_zero _))
    rw [h1]
    exact (map_zero _).symm
end PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
