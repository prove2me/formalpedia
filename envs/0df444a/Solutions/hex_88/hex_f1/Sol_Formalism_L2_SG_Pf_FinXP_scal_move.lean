-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.scal_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:11:57.20735+00:00
-- url     : https://prove2.me/submissions/33cfa50a-c9b0-4462-a227-892d2bac962b

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_42.hex_d1.Thm_Formalism_L2_SG_Pf_FinXP_orth_anti
import Theorems.hex_29.hex_ee.Thm_Formalism_L2_SG_Pf_FinXP_UUE_move
import Theorems.hex_c5.hex_4a.Thm_Formalism_L2_SG_Pf_FinXP_mem_map_iff
import Theorems.hex_4f.hex_c5.Thm_Formalism_L2_SG_Pf_FinXP_key_mod
import Theorems.hex_bc.hex_de.Thm_Formalism_L2_SG_Pf_FinXP_xplus_nlam
import Theorems.hex_e9.hex_a9.Thm_Formalism_L2_SG_Pf_FinXP_xplus_frame
import Theorems.hex_e3.hex_23.Thm_Formalism_L2_SG_Pf_FinXP_orth_pull
import Theorems.hex_d5.hex_c9.Thm_Formalism_L2_SG_Pf_FinXP_sg_move
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_15.hex_3c.Thm_Formalism_L2_SG_Pf_Xsp_DC
import Theorems.hex_68.hex_a2.Thm_Formalism_L2_SG_Pf_isotropicSpan_orthogonal_anisotropicVector
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_69.hex_9b.Thm_Formalism_YangianSpanCharacter_P_key_mod
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_4c.hex_7f.Thm_PI_UnitaryGroupMassFormula_BetaIndep_orth_anti
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_9e.hex_9c.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_sg_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {G₁ G₂ K₁ K₂ : LFlag S r T'}
    {n₁ n₂ m₁ m₂ β τ : S.V ≃ₗ[E] S.V}
    (hn₁ : n₁ ∈ NLam Λ F) (hn₂ : n₂ ∈ NLam Λ F) (hm₁ : m₁ ∈ NLam Λ G₁) (hm₂ : m₂ ∈ NLam Λ G₂)
    (hf₁ : ∀ a, frame K₁ a = n₁ (m₁ (frame G₁ a))) (hz₁ : K₁.zt = n₁ (m₁ G₁.zt))
    (hf₂ : ∀ a, frame K₂ a = n₂ (m₂ (frame G₂ a))) (hz₂ : K₂.zt = n₂ (m₂ G₂.zt))
    (hLF : IsLift Λ F) (hL₁ : IsLift Λ G₁) (hL₂ : IsLift Λ G₂)
    (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hβX : (Xsp G₁).map (β : S.V →ₗ[E] S.V) = Xsp G₂)
    (hτX : ∀ x ∈ Xsp G₁, τ x ∈ Xsp G₁) (hτ : ∀ x ∈ orth S (Xsp G₁), τ x - x ∈ Xsp G₁)
    (hS : IsScalar Λ F G₁ G₂ β) : IsScalar Λ F K₁ K₂ (n₂ * m₂ * β * τ * m₁⁻¹ * n₁⁻¹) := by
  have hU₁ := UUE_move hn₁ hm₁ hf₁ hz₁ hLF hL₁
  have hU₂ := UUE_move hn₂ hm₂ hf₂ hz₂ hLF hL₂
  have hX₁ : Xsp K₁ = (Xsp G₁).map (n₁ : S.V →ₗ[E] S.V) := Xsp_DC hm₁ hf₁
  have hX₂ : Xsp K₂ = (Xsp G₂).map (n₂ : S.V →ₗ[E] S.V) := Xsp_DC hm₂ hf₂
  have hzK : ∀ {G K : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}, m ∈ NLam Λ G → IsLift Λ G →
      Xsp K = (Xsp G).map (n : S.V →ₗ[E] S.V) → K.zt = n (m G.zt) → K.zt - n G.zt ∈ Xsp K := by
    intro G K n m hm hL hX hz
    rw [hz, ← map_sub, hX]
    refine Submodule.mem_map_of_mem ?_
    rw [hL.2]; exact hm.2.2 _ (isotropicSpan_orthogonal_anisotropicVector G)
  have hpF : ∀ {n : S.V ≃ₗ[E] S.V}, n ∈ NLam Λ F → ∀ {y : S.V}, y ∈ orth S (Xplus F) → n.symm y ∈ orth S (Xplus F) := by
    intro n hn y hy
    exact orth_pull hn.1.1 _ (fun w hw => xplus_nlam hn hw) hy
  have hpG : ∀ {G K : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}, n ∈ NLam Λ F → m ∈ NLam Λ G →
      (∀ a, frame K a = n (m (frame G a))) → ∀ {y : S.V}, y ∈ orth S (Xplus K) → n.symm y ∈ orth S (Xplus G) := by
    intro G K n m hn hm hf y hy
    refine orth_pull hn.1.1 _ (fun w hw => ?_) hy
    have h1 : m.symm w ∈ Xplus G := xplus_nlam (nlam_inv hm) hw
    have h2 := xplus_frame (φ := n * m) (fun a => hf a) h1
    have : (n * m) (m.symm w) = n w := by show n (m (m.symm w)) = n w; rw [LinearEquiv.apply_symm_apply]
    rwa [this] at h2
  have hoX : orth S (Xplus F) ≤ orth S (Xsp F) := orth_anti le_sup_left
  have hoX' : ∀ (G : LFlag S r T'), orth S (Xplus G) ≤ orth S (Xsp G) := fun G => orth_anti le_sup_left
  intro y1 hy1 y2 hy2 y1' hy1' y2'' hy2'' h12 h2'' al al'
  have hY1 : n₁.symm y1 ∈ Ylift Λ F G₁ :=
    ⟨(mem_map_iff n₁ _ _).1 (hU₁ ▸ hy1.1), hpF hn₁ hy1.2⟩
  have hY2 : n₂.symm y2 ∈ Ylift Λ F G₂ :=
    ⟨(mem_map_iff n₂ _ _).1 (hU₂ ▸ hy2.1), hpF hn₂ hy2.2⟩
  have hY1' : n₁.symm y1' ∈ Ylift' Λ F G₁ :=
    ⟨(mem_map_iff n₁ _ _).1 (hU₁ ▸ hy1'.1), hpG hn₁ hm₁ hf₁ hy1'.2⟩
  have hY2'' : n₂.symm y2'' ∈ Ylift' Λ F G₂ :=
    ⟨(mem_map_iff n₂ _ _).1 (hU₂ ▸ hy2''.1), hpG hn₂ hm₂ hf₂ hy2''.2⟩
  have hc12 : n₁.symm y1 - n₂.symm y2 ∈ Xsp F := by
    have a := (nlam_inv hn₁).2.2 y1 (hoX hy1.2)
    have b := (nlam_inv hn₂).2.2 y2 (hoX hy2.2)
    have : n₁.symm y1 - n₂.symm y2 = (n₁⁻¹ y1 - y1) - (n₂⁻¹ y2 - y2) + (y1 - y2) := by
      show _ = (n₁.symm y1 - y1) - (n₂.symm y2 - y2) + (y1 - y2); abel
    rw [this]; exact add_mem (sub_mem a b) h12
  have hc2 : n₂.symm y2'' - β (n₁.symm y1') ∈ Xsp G₂ := by
    have h0 : y2'' - (n₂ * m₂ * β * τ * m₁⁻¹ * n₁⁻¹) y1' ∈ Xsp K₂ := h2''
    have happ : (n₂ * m₂ * β * τ * m₁⁻¹ * n₁⁻¹) y1' = n₂ (m₂ (β (τ (m₁.symm (n₁.symm y1'))))) := rfl
    rw [happ, hX₂, mem_map_iff, map_sub, LinearEquiv.symm_apply_apply] at h0
    have hk := key_mod hm₁ hm₂ hβ hβX hτX hτ (hoX' _ hY1'.2)
    have : n₂.symm y2'' - β (n₁.symm y1') =
        (n₂.symm y2'' - m₂ (β (τ (m₁.symm (n₁.symm y1'))))) + (m₂ (β (τ (m₁.symm (n₁.symm y1')))) - β (n₁.symm y1')) := by
      abel
    rw [this]; exact add_mem h0 hk
  have key := hS _ hY1 _ hY2 _ hY1' _ hY2'' hc12 hc2 al al'
  have s1 := sg_move hn₁ hX₁ (hzK hm₁ hL₁ hX₁ hz₁) hLF (n₁.symm y1) (n₁.symm y1') al al'
  have s2 := sg_move hn₂ hX₂ (hzK hm₂ hL₂ hX₂ hz₂) hLF (n₂.symm y2) (n₂.symm y2'') al al'
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at s1 s2
  exact s1.trans (key.trans s2.symm)
end Formalism.L2.SG.Pf.FinXP
