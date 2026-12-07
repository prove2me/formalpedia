-- Prove2me | solution 1 for GlobalTheory.DelEps.GaussBridge.sum_shellReps_eq_gaussSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:03.574288+00:00
-- url     : https://prove2.me/submissions/61c13b4f-2a5b-4507-b967-6fb173ef7a9b

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_19.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTateEpsTateEpsAndNeZero
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionary
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_21.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonFactorsAtOneHalf
import Theorems.hex_d3.hex_fa.Thm_GlobalTheory_DelEps_GaussBridge_inv_mul_mem_of_sub_mem
import Theorems.hex_99.hex_ab.Thm_GlobalTheory_DelEps_GaussBridge_sub_mem_of_inv_mul_mem
import Theorems.hex_94.hex_38.Thm_GlobalTheory_DelEps_GaussBridge_term_eq
import Theorems.hex_79.hex_64.Thm_Formalism_FN_WDiv_term_eq
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_27.hex_07.Thm_Formalism_IndefR_NX_IsThOf_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_c8.hex_64.Thm_Formalism_L2_NC_HC_At_unique
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_74.hex_42.Thm_GlobalTheory_EllipticCM_Transports_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FactorSeriesSupport_IsPowLabel_unique
import Theorems.hex_38.hex_bb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ToricSymbols_IsTwistedSum_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_72.hex_e1.Thm_GlobalTheory_LocLanglands_IsTateEps_unique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_26.hex_35.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_unique
import Theorems.hex_9d.hex_99.Thm_GroundTheory_LocalField_eq_of_mem_unitsModCoset
import Theorems.hex_26.hex_77.Thm_GroundTheory_LocalField_mem_unitsModCoset
import Theorems.hex_d3.hex_9e.Thm_GroundTheory_LocalField_mem_unitsModCoset_mk
import Theorems.hex_ec.hex_53.Thm_GroundTheory_LocalField_quasiCharConductor_pos
import Theorems.hex_58.hex_e8.Thm_GroundTheory_LocalField_unitsModRep_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DelEps GlobalTheory.DelEps.GaussBridge
open GroundTheory.LocalField (valBall unitFiltrationUnits addCharConductor quasiCharConductor
  IsUnramifiedChar unifUnit unitsModRep unitsModFiltration unitsModCoset gaussSum)
local notation "ordF" => GroundTheory.LocalField.ord
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {χ : Fˣ →* ℂˣ} {ψ : AddChar F Circle}
namespace GlobalTheory.DelEps.GaussBridge
theorem _root_.solution (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) (hχ : Continuous χ)
    (hr : ¬ IsUnramifiedChar χ) {R : Finset Fˣ}
    (hR1 : ∀ r ∈ R, ordF (r : F) = addCharConductor ψ - quasiCharConductor χ)
    (hR2 : ∀ y : Fˣ, ordF (y : F) = addCharConductor ψ - quasiCharConductor χ →
      ∃! r : Fˣ, r ∈ R ∧ (y : F) - r ∈ valBall F (addCharConductor ψ)) :
    ∑ r ∈ R, ((χ r : ℂˣ) : ℂ)⁻¹ * (ψ (r : F) : ℂ) = gaussSum χ ψ := by
  set m : ℤ := addCharConductor ψ - quasiCharConductor χ with hm
  set π := unifUnit F
  have hy : ∀ t : unitsModFiltration F (quasiCharConductor χ),
      ordF ((π ^ m * unitsModRep t : Fˣ) : F) = m := by
    intro t
    rw [GroundTheory.LocalField.ord_units_mul, GroundTheory.LocalField.ord_unifUnit_zpow,
      GroundTheory.LocalField.mem_unitFiltrationUnits_zero_iff_ord.1 (GroundTheory.LocalField.unitsModRep_mem t),
      add_zero]
  let g : unitsModFiltration F (quasiCharConductor χ) → Fˣ := fun t =>
    Classical.choose (hR2 _ (hy t)).exists
  have hg : ∀ t, g t ∈ R ∧ ((π ^ m * unitsModRep t : Fˣ) : F) - g t ∈ valBall F (addCharConductor ψ) :=
    fun t => Classical.choose_spec (hR2 _ (hy t)).exists
  have hnm : m + (quasiCharConductor χ : ℤ) = addCharConductor ψ := by rw [hm, sub_add_cancel]
  have ha := GroundTheory.LocalField.quasiCharConductor_pos hχ hr
  symm
  unfold GroundTheory.LocalField.gaussSum
  refine Finset.sum_bij (fun t _ => g t) (fun t _ => (hg t).1) ?_ ?_ ?_
  · intro t₁ _ t₂ _ h12
    have h1 := (hg t₁).2
    have h2 := (hg t₂).2
    rw [h12] at h1
    have hd : ((π ^ m * unitsModRep t₂ : Fˣ) : F) - ((π ^ m * unitsModRep t₁ : Fˣ) : F) ∈
        valBall F (m + (quasiCharConductor χ : ℤ)) := by
      rw [hnm]
      have := sub_mem h2 h1
      rwa [sub_sub_sub_cancel_right] at this
    have hw := inv_mul_mem_of_sub_mem ha (hy t₁) hd
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hw
    refine GroundTheory.LocalField.eq_of_mem_unitsModCoset (x := unitsModRep t₂)
      (GroundTheory.LocalField.mem_unitsModCoset.2 hw) ?_
    rw [GroundTheory.LocalField.mem_unitsModCoset, inv_mul_cancel]
    exact one_mem _
  · intro r hr
    have hu : π ^ (-m) * r ∈ unitFiltrationUnits F 0 := by
      rw [GroundTheory.LocalField.mem_unitFiltrationUnits_zero_iff_ord, GroundTheory.LocalField.ord_units_mul,
        GroundTheory.LocalField.ord_unifUnit_zpow, hR1 r hr]
      ring
    set t : unitsModFiltration F (quasiCharConductor χ) := QuotientGroup.mk ⟨_, hu⟩
    refine ⟨t, Finset.mem_univ _, ?_⟩
    have hc : (unitsModRep t)⁻¹ * (π ^ (-m) * r) ∈ unitFiltrationUnits F (quasiCharConductor χ) :=
      GroundTheory.LocalField.mem_unitsModCoset.1 (GroundTheory.LocalField.mem_unitsModCoset_mk (c := quasiCharConductor χ) hu)
    have he : (π ^ m * unitsModRep t)⁻¹ * r = (unitsModRep t)⁻¹ * (π ^ (-m) * r) := by
      rw [mul_inv_rev, zpow_neg, mul_assoc]
    have hs := sub_mem_of_inv_mul_mem (hy t) (he ▸ hc)
    rw [hnm] at hs
    refine (hR2 _ (hy t)).unique (hg t) ⟨hr, ?_⟩
    rw [← neg_sub]
    exact neg_mem hs
  · intro t _
    have h := term_eq hψ hψ1 hχ hr (hy t) (z := g t) (by rw [← neg_sub]; exact neg_mem (hg t).2)
    exact h.symm
end GlobalTheory.DelEps.GaussBridge
