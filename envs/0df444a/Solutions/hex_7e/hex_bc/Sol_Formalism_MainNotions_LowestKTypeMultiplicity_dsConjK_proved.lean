-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.dsConjK_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:25.296856+00:00
-- url     : https://prove2.me/submissions/ba0d1617-dc12-4f68-9e2a-15bd525c2c1e

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_41.hex_b8.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kType_transport
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dc.hex_2b.Thm_Formalism_REAL_maximal_compact_facts
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution : DSConjK := by
  intro n ε lam H _ _ σ κ hκ h
  obtain ⟨hc, hnt, ⟨⟨h1, hm⟩, hiso, hcont⟩, hirr, hsq, ⟨S0, hS0⟩, hmin⟩ := h
  have hKU : ∀ g ∈ Formalism.REAL.Kset ε, g ∈ UJset ε := fun g hg => (Formalism.REAL.maximal_compact_facts n ε).1 g hg
  have hκU : κ ∈ UJset ε := hKU κ hκ
  have hd : IsUnit κ.det := Matrix.isUnit_det_of_right_inverse (Matrix.mem_unitaryGroup_iff.1 hκ.1)
  have e1 : κ⁻¹ * κ = 1 := Matrix.nonsing_inv_mul κ hd
  have e2 : κ * κ⁻¹ = 1 := Matrix.mul_nonsing_inv κ hd
  have hκinvK : κ⁻¹ ∈ Formalism.REAL.Kset ε := by
    have hκi : κ⁻¹ = star κ := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.1 hκ.1)
    refine ⟨by rw [hκi]; exact Unitary.star_mem hκ.1, ?_⟩
    calc κ⁻¹ * Formalism.REAL.Jm ε = κ⁻¹ * Formalism.REAL.Jm ε * (κ * κ⁻¹) := by rw [e2, Matrix.mul_one]
      _ = κ⁻¹ * (Formalism.REAL.Jm ε * κ) * κ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = κ⁻¹ * (κ * Formalism.REAL.Jm ε) * κ⁻¹ := by rw [hκ.2]
      _ = Formalism.REAL.Jm ε * κ⁻¹ := by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
  have hκiU : κ⁻¹ ∈ UJset ε := hKU _ hκinvK
  have ujmul : ∀ a b : Matrix (Fin n) (Fin n) ℂ, a ∈ UJset ε → b ∈ UJset ε → a * b ∈ UJset ε := by
    intro a b ha hb
    show (a * b)ᴴ * Formalism.REAL.Jm ε * (a * b) = Formalism.REAL.Jm ε
    have ha' : aᴴ * Formalism.REAL.Jm ε * a = Formalism.REAL.Jm ε := ha
    have hb' : bᴴ * Formalism.REAL.Jm ε * b = Formalism.REAL.Jm ε := hb
    calc (a * b)ᴴ * Formalism.REAL.Jm ε * (a * b) = bᴴ * (aᴴ * Formalism.REAL.Jm ε * a) * b := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε := by rw [ha', hb']
  have hmemU : ∀ g ∈ UJset ε, κ⁻¹ * g * κ ∈ UJset ε := fun g hg => ujmul _ _ (ujmul _ _ hκiU hg) hκU
  have hτ : ∀ g ∈ UJset ε, σ (κ⁻¹ * g * κ) = (σ κ⁻¹).comp ((σ g).comp (σ κ)) := by
    intro g hg
    rw [hm _ (ujmul _ _ hκiU hg) _ hκU, hm _ hκiU _ hg, ContinuousLinearMap.comp_assoc]
  have hAA : ∀ x, σ κ⁻¹ (σ κ x) = x := by
    intro x
    have := hm _ hκiU _ hκU
    rw [e1, h1] at this
    have := congrArg (fun L : H →L[ℂ] H => L x) this
    simpa using this.symm
  have hA'A : ∀ x, σ κ (σ κ⁻¹ x) = x := by
    intro x
    have := hm _ hκU _ hκiU
    rw [e2, h1] at this
    have := congrArg (fun L : H →L[ℂ] H => L x) this
    simpa using this.symm
  have hadj : ∀ x y, ⟪x, σ κ⁻¹ y⟫_ℂ = ⟪σ κ x, y⟫_ℂ := by
    intro x y
    let L : H →ₗᵢ[ℂ] H := ⟨(σ κ).toLinearMap, hiso κ hκU⟩
    have := L.inner_map_map x (σ κ⁻¹ y)
    simp only [L] at this
    change ⟪σ κ x, σ κ (σ κ⁻¹ y)⟫_ℂ = _ at this
    rw [hA'A] at this
    exact this.symm
  have hKT : ∀ μ S, IsKTypeOf ε σ μ S →
      IsKTypeOf ε (fun g => σ (κ⁻¹ * g * κ)) μ (S.map ((σ κ⁻¹ : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
    intro μ S hS
    refine kType_transport (σ κ) (σ κ⁻¹) hAA hA'A ?_ hS
    intro g hg x
    rw [hτ g (hKU g hg)]
    rfl
  have hKT' : ∀ μ S, IsKTypeOf ε (fun g => σ (κ⁻¹ * g * κ)) μ S →
      IsKTypeOf ε σ μ (S.map ((σ κ : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
    intro μ S hS
    refine kType_transport (σ κ⁻¹) (σ κ) hA'A hAA ?_ hS
    intro g hg x
    show σ g x = σ κ (σ (κ⁻¹ * g * κ) (σ κ⁻¹ x))
    rw [hτ g (hKU g hg)]
    simp [hA'A]
  refine ⟨hc, hnt, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ⟨_, hKT _ _ hS0⟩, ?_⟩
  · show σ (κ⁻¹ * 1 * κ) = 1
    rw [Matrix.mul_one, e1, h1]
  · intro a ha b hb
    show σ (κ⁻¹ * (a * b) * κ) = (σ (κ⁻¹ * a * κ)).comp (σ (κ⁻¹ * b * κ))
    rw [hτ _ (ujmul _ _ ha hb), hτ _ ha, hτ _ hb, hm _ ha _ hb]
    ext x
    simp [hA'A]
  · intro g hg v
    exact hiso _ (hmemU g hg) v
  · intro v
    have hc' : Continuous (fun g : Matrix (Fin n) (Fin n) ℂ => κ⁻¹ * g * κ) := by fun_prop
    exact (hcont v).comp hc'.continuousOn (fun g hg => hmemU g hg)
  · intro S hS hst
    refine hirr S hS ?_
    intro g hg v hv
    have := hst (κ * g * κ⁻¹) (ujmul _ _ (ujmul _ _ hκU hg) hκiU) v hv
    have e : κ⁻¹ * (κ * g * κ⁻¹) * κ = g := by
      calc κ⁻¹ * (κ * g * κ⁻¹) * κ = (κ⁻¹ * κ) * g * (κ⁻¹ * κ) := by simp only [Matrix.mul_assoc]
        _ = g := by rw [e1, Matrix.one_mul, Matrix.mul_one]
    simpa only [e] using this
  · intro v w
    have : coefOn (ε := ε) (fun g => σ (κ⁻¹ * g * κ)) v w = coefOn (ε := ε) σ (σ κ v) (σ κ w) := by
      funext g
      show ⟪w, σ (κ⁻¹ * umat g * κ) v⟫_ℂ = ⟪σ κ w, σ (umat g) (σ κ v)⟫_ℂ
      rw [hτ _ g.2]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hadj]
    rw [this]
    exact hsq _ _
  · intro μ S hS
    exact hmin μ _ (hKT' μ S hS)
end Formalism.MainNotions.LowestKTypeMultiplicity
