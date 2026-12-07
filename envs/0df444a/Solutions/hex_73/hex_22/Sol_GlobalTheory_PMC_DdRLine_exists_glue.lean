-- Prove2me | solution 1 for GlobalTheory.PMC.DdRLine.exists_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:33.606345+00:00
-- url     : https://prove2.me/submissions/b0f7c650-0ead-4f78-b30c-14a7a96fd242

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_40.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisEquivariantPeriodFamily
import Theorems.hex_8b.hex_d6.Thm_GlobalTheory_PMC_DdRLine_exists_sep
import Theorems.hex_9e.hex_18.Thm_GlobalTheory_PMC_DdRLine_pair_sep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_95.hex_88.Thm_GlobalTheory_DiscEval_IsEval_add
import Theorems.hex_fd.hex_80.Thm_GlobalTheory_DiscEval_Tends_add
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_d7.hex_ea.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_def
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.DdRLine
namespace GlobalTheory.PMC.DdRLine
theorem _root_.solution {G F K₀ K B D E Ω : Type} [Group G] [Field F] [CharZero F] [Field K₀] [Field K]
    [Algebra F K₀] [Algebra F K] [Algebra K₀ K] [IsScalarTower F K₀ K]
    [CommRing B] [CommRing D] [Algebra F B] [Algebra K₀ B] [IsScalarTower F K₀ B]
    [Algebra F D] [Algebra K₀ D] [Algebra K D] [IsScalarTower F K D]
    [IsScalarTower K₀ K D] [IsScalarTower F K₀ D] (PD : PeriodData G F K₀ K B D)
    [Field E] [Algebra F E] [FiniteDimensional F E] [Field Ω] [Algebra F Ω]
    (j : Ω →ₐ[F] D) (s : G → (Ω ≃ₐ[F] Ω)) (hs : ∀ g ω, PD.actdR g (j ω) = j (s g ω))
    (μ : G →* Eˣ) (ρ : Representation E G (Fin 1 → E)) (hρ : ∀ g v, ρ g v = (μ g : E) • v)
    (τ : K →ₐ[F] E) (y : (E →ₐ[F] Ω) → D) (hΩ : ∀ ω, j ω ∈ PD.Fil 0) (hy : ∀ ν, y ν ∈ PD.Fil 0)
    (hG : ∀ g (ν : E →ₐ[F] Ω), j (s g (ν (μ g : E))) * PD.actdR g (y ν) = y ((s g).toAlgHom.comp ν))
    (hK : ∀ (ν : E →ₐ[F] Ω) (c : K), j (ν (τ c)) * y ν = algebraMap K D c * y ν) :
    ∃ x ∈ DdRE PD ρ τ, x ∈ FilV PD (LL := E) (V := Fin 1 → E) 0 ∧
      ∀ (ν : E →ₐ[F] Ω) (f : (Fin 1 → E) ⊗[F] D →ₗ[F] D),
        (∀ v b, f (v ⊗ₜ b) = j (ν (v 0)) * b) → f x = y ν := by
  classical
  obtain ⟨e, h1, h2⟩ := exists_sep F E
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : E →ₗ[F] (Fin 1 → E), ∀ a, L₁ a = fun _ => a :=
    ⟨LinearMap.pi fun _ => LinearMap.id, fun _ => rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L₂ : E →ₗ[F] D, ∀ b, L₂ b = ∑ ν : E →ₐ[F] Ω, j (ν b) * y ν :=
    ⟨∑ ν : E →ₐ[F] Ω, LinearMap.mulRight F (y ν) ∘ₗ (j.comp ν).toLinearMap, fun b => by
      simp [LinearMap.sum_apply]⟩
  have hsm : ∀ c a : E, c • L₁ a = L₁ (c * a) := fun c a => by
    rw [hL₁, hL₁]; rfl
  have hact : ∀ g b, PD.actdR g (L₂ b) = L₂ ((((μ g)⁻¹ : Eˣ) : E) * b) := fun g b => by
    let q : (E →ₐ[F] Ω) ≃ (E →ₐ[F] Ω) :=
      { toFun := fun ν => (s g).toAlgHom.comp ν
        invFun := fun ν => (s g).symm.toAlgHom.comp ν
        left_inv := fun ν => by ext a; simp
        right_inv := fun ν => by ext a; simp }
    rw [hL₂, hL₂, map_sum]
    conv_rhs => rw [← q.sum_comp]
    refine Finset.sum_congr rfl fun ν _ => ?_
    change _ = j (s g (ν _)) * y ((s g).toAlgHom.comp ν)
    rw [← hG, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, mul_right_comm, Units.inv_mul, one_mul, map_mul, hs]
  have hmul : ∀ (c : K) b, algebraMap K D c * L₂ b = L₂ (τ c * b) := fun c b => by
    rw [hL₂, hL₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_left_comm, ← hK, map_mul, map_mul]
    ring
  let Ψ : E ⊗[F] E →ₗ[F] (Fin 1 → E) ⊗[F] D := TensorProduct.map L₁ L₂
  have hΨ : ∀ a b, Ψ (a ⊗ₜ b) = L₁ a ⊗ₜ L₂ b := fun _ _ => rfl
  have hA : ∀ g t, actVdR PD ρ g (Ψ t) = Ψ (((μ g : E) ⊗ₜ[F] (((μ g)⁻¹ : Eˣ) : E)) * t) := fun g t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hΨ, hΨ, ← hsm, ← hact, ← hρ]
      rfl
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  have hM : ∀ (c : K) t, mulVdR (Qp := F) (K := K) (BdR := D) (V := Fin 1 → E) (LL := E) c (Ψ t) =
      Ψ (((1 : E) ⊗ₜ[F] τ c) * t) := fun c t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hΨ, hΨ, ← hmul, one_mul]
      rfl
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  have hS : ∀ (c : E) t, c • Ψ t = Ψ ((c ⊗ₜ[F] (1 : E)) * t) := fun c t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero, smul_zero]
    | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, hΨ, hΨ, ← hsm, one_mul, TensorProduct.smul_tmul']
    | add a b ha hb => simp only [map_add, mul_add, smul_add, ha, hb]
  refine ⟨Ψ e, ⟨?_, ?_⟩, ?_, fun ν f hf => ?_⟩
  · simp only [DdR, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
    intro g
    have h3 : ((μ g : E) ⊗ₜ[F] (((μ g)⁻¹ : Eˣ) : E)) =
        ((1 : E) ⊗ₜ[F] (((μ g)⁻¹ : Eˣ) : E)) * ((μ g : E) ⊗ₜ[F] (1 : E)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [hA, h3, mul_assoc, h1, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul,
      ← Algebra.TensorProduct.one_def, one_mul]
  · simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    intro c
    rw [hM, hS, h1]
  · generalize e = t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a b =>
      have hb : L₂ b ∈ PD.Fil 0 := by
        rw [hL₂]
        exact Submodule.sum_mem _ fun ν _ => by simpa using PD.Fil_mul 0 0 _ _ (hΩ (ν b)) (hy ν)
      exact ⟨L₁ a ⊗ₜ ⟨L₂ b, hb⟩, rfl⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  · have h4 : ∀ t, f (Ψ t) = ∑ ν' : E →ₐ[F] Ω, j (Algebra.TensorProduct.productMap ν ν' t) * y ν' := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [hΨ, hf, hL₁, hL₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν' _ => ?_
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, mul_assoc]
      | add a b ha hb => simp only [map_add, ha, hb, add_mul, Finset.sum_add_distrib]
    rw [h4, Finset.sum_eq_single ν]
    · rw [pair_sep e h1 h2, if_pos rfl, map_one, one_mul]
    · intro ν' _ hne
      rw [pair_sep e h1 h2, if_neg (Ne.symm hne), map_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ ν) h
end GlobalTheory.PMC.DdRLine
