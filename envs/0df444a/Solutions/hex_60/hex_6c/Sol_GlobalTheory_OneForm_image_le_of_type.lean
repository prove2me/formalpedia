-- Prove2me | solution 1 for GlobalTheory.OneForm.image_le_of_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:08.943381+00:00
-- url     : https://prove2.me/submissions/f89a9887-395a-4978-af59-dc51d10cdc54

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_2d.hex_b5.Thm_GlobalTheory_OneForm_chiIdem_eq_sum
import Theorems.hex_3b.hex_85.Thm_GlobalTheory_OneForm_asAlg_mem
import Theorems.hex_ff.hex_ec.Thm_GlobalTheory_OneForm_semi_asAlg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_45.hex_3c.Thm_Formalism_L2_DIV_idemOf_central
import Theorems.hex_7c.hex_b6.Thm_Formalism_L2_DIV_idemOf_mul_self
import Theorems.hex_13.hex_ae.Thm_Formalism_L2_DIV_lvlIdem_idem
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
  {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory.OneForm
theorem _root_.solution {V₀ : Type} [AddCommGroup V₀] [Module K V₀] {σ : K →+* ℂ} {E : Type} [AddCommGroup E] [Module ℂ E]
    (r : Representation K G V) (r₀ : Representation K G V₀) (ρ : Representation ℂ G E)
    (ι : V →ₛₗ[σ] E) (ι₀ : V₀ →ₛₗ[σ] E) (hι : ∀ g x, ι (r g x) = ρ g (ι x)) (hι₀ : ∀ g x, ι₀ (r₀ g x) = ρ g (ι₀ x))
    (Z : Submodule K V) (Z₀ : Submodule K V₀) (hZ : ∀ g, ∀ x ∈ Z, r g x ∈ Z) (hZ₀ : ∀ g, ∀ x ∈ Z₀, r₀ g x ∈ Z₀)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (P : Subgroup G) (ψ : P →* Kˣ)
    (hgen : ∀ χ ∈ X, typeSum P ψ χ ≠ 0)
    (h0 : ∀ y ∈ Z ⊓ LinearMap.range (r.asAlgebraHom (goodAt X P ψ)), ∃ y₀ ∈ Z₀, ι₀ y₀ = ι y)
    (P' : Subgroup G) (ψ' : P' →* Kˣ) :
    ∀ x ∈ Z ⊓ LinearMap.range (r.asAlgebraHom (goodAt X P' ψ')),
      ∃ x₀ ∈ Z₀ ⊓ LinearMap.range (r₀.asAlgebraHom (goodAt X P' ψ')), ι₀ x₀ = ι x := by
  classical
  rintro x ⟨hxZ, w, hw⟩
  have hidem := idemOf_mul_self X hX
  have hcen := idemOf_central X hX
  have he : r.asAlgebraHom (idemOf X) x = x := by
    rw [← hw, ← Module.End.mul_apply, ← map_mul, goodAt, ← mul_assoc, hidem]
  have hg : r.asAlgebraHom (goodAt X P' ψ') x = x := by
    rw [← hw, ← Module.End.mul_apply, ← map_mul, goodAt, mul_assoc, ← mul_assoc (lvlIdem P' ψ'), hcen, mul_assoc,
      lvlIdem_idem, ← mul_assoc, hidem]

  let S : Submodule K V :=
    { carrier := {y | ∃ y₀ ∈ Z₀, ι₀ y₀ = ι y}
      add_mem' := by
        rintro a b ⟨a₀, ha, ha'⟩ ⟨b₀, hb, hb'⟩
        exact ⟨a₀ + b₀, Z₀.add_mem ha hb, by rw [map_add, map_add, ha', hb']⟩
      zero_mem' := ⟨0, Z₀.zero_mem, by simp⟩
      smul_mem' := by
        rintro c a ⟨a₀, ha, ha'⟩
        exact ⟨c • a₀, Z₀.smul_mem c ha, by rw [map_smulₛₗ, map_smulₛₗ, ha']⟩ }
  have hS : ∀ g, ∀ y ∈ S, r g y ∈ S := by
    rintro g y ⟨y₀, hy, hy'⟩
    exact ⟨r₀ g y₀, hZ₀ g _ hy, by rw [hι, hι₀, hy']⟩
  have hxS : x ∈ S := by
    rw [← he, idemOf, map_sum, LinearMap.sum_apply]
    refine S.sum_mem fun χ hχ => ?_
    obtain ⟨c, hc⟩ := chiIdem_eq_sum (hX χ hχ) P ψ (hgen χ hχ)
    rw [hc, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
    refine S.smul_mem c (S.sum_mem fun g _ => ?_)
    rw [map_mul, Module.End.mul_apply]
    refine asAlg_mem r hS _ (h0 _ ⟨asAlg_mem r hZ _ hxZ, ?_⟩)
    refine ⟨r.asAlgebraHom (MonoidAlgebra.single g⁻¹ (1 : K) * chiIdem χ) x, ?_⟩
    conv_rhs => rw [← he]
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, hcen, goodAt, mul_assoc]
  obtain ⟨x₀, hx₀, hx₀'⟩ := hxS
  refine ⟨r₀.asAlgebraHom (goodAt X P' ψ') x₀, ⟨asAlg_mem r₀ hZ₀ _ hx₀, x₀, rfl⟩, ?_⟩
  rw [semi_asAlg r₀ ρ ι₀ hι₀, hx₀', ← semi_asAlg r ρ ι hι, hg]
end GlobalTheory.OneForm
