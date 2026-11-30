-- Prove2me | solution 1 for GlobalTheory.TraceJacobian.exists_trace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:15:46.052646+00:00
-- url     : https://prove2.me/submissions/3272eb49-ddae-4a35-bbc1-5d86cd0dc4a0

import Mathlib
import Definitions.hex_cf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitDetOfProductMapNeZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTraceEqFormMulDiagonal
import Definitions.hex_57.hex_54.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantDvdTraceOfJacobianFiniteColength
import Theorems.hex_5e.hex_36.Thm_GlobalTheory_TraceJacobian_exists_eq_C_add_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_df.hex_5c.Thm_GlobalTheory_DiscrJacobian_X_mem_jacobson
import Theorems.hex_62.hex_0f.Thm_GlobalTheory_DiscrJacobian_der_mul
import Theorems.hex_da.hex_b4.Thm_GlobalTheory_DiscrJacobian_der_tmul
import Theorems.hex_2c.hex_03.Thm_GlobalTheory_DiscrJacobian_exists_eq_C_add_sum
import Theorems.hex_d5.hex_fa.Thm_GlobalTheory_DiscrJacobian_map_mem_radical
import Theorems.hex_2f.hex_32.Thm_GlobalTheory_DiscrJacobian_mem_span_of_mu_eq_zero
import Theorems.hex_db.hex_2e.Thm_GlobalTheory_DiscrJacobian_mu_tmul
import Theorems.hex_6a.hex_94.Thm_GlobalTheory_DiscrJacobian_pairing_tmul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_96.hex_10.Thm_GlobalTheory_SocleDet_det_mul_mem
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_0e.hex_b8.Thm_GlobalTheory_exists_trace_eq_form_mul_diagonal
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] GlobalTheory.DiscrJacobian.der_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.mu_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.pairing_tmul
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
open IsLocalRing MvPowerSeries
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceJacobian
open DiscrJacobian
namespace GlobalTheory.TraceJacobian
theorem _root_.solution {A B σ : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [Fintype σ] [DecidableEq σ] [Algebra A B] [Algebra (MvPowerSeries σ A) B]
    [IsScalarTower A (MvPowerSeries σ A) B] [Module.Free A B] [Module.Finite A B]
    (hsurj : Function.Surjective (algebraMap (MvPowerSeries σ A) B))
    (f : σ → MvPowerSeries σ A) (hf0 : ∀ i, algebraMap _ B (f i) = 0)
    (ε : B →+* ResidueField A)
    (hε : ∀ s : MvPowerSeries σ A, ε (algebraMap _ B s) = residue A (constantCoeff s))
    (hW : ∀ a : Matrix σ σ B, (∀ i, algebraMap A B (constantCoeff (f i)) =
        ∑ j, a i j * -algebraMap (MvPowerSeries σ A) B (X j)) →
      a.det ∉ (maximalIdeal A).map (algebraMap A B)) :
    ∃ lam : B →ₗ[A] A, ∀ x : B, Algebra.trace A B x =
      lam (x * algebraMap _ B (Matrix.of fun i j => pderiv A j (f i)).det) := by
  let S := MvPowerSeries σ A
  have : Module.Finite S B := Module.Finite.of_restrictScalars_finite A S B
  have : Module.FinitePresentation S B := Module.finitePresentation_of_finite S B
  let t : σ → S ⊗[A] B := fun j => (X j : S) ⊗ₜ[A] (1 : B) - (1 : S) ⊗ₜ[A] algebraMap S B (X j)
  have hker : ∀ z : S ⊗[A] B, mu A S B z = 0 → z ∈ Ideal.span (Set.range t) :=
    mem_span_of_mu_eq_zero (fun j => (X j : S)) X_mem_jacobson fun s =>
      ⟨constantCoeff s, exists_eq_C_add_sum s⟩
  choose a ha using fun i => Ideal.mem_span_range_iff_exists_fun.1
    (hker (f i ⊗ₜ 1) (by simp [S, hf0]))
  let P : Matrix σ σ (S ⊗[A] B) := Matrix.of a
  have hmt : ∀ j, mu A S B (t j) = 0 := fun j => by simp [t]
  have hmu : ∀ i j, mu A S B (a i j) = algebraMap S B (pderiv A j (f i)) := by
    intro i j
    have := congrArg (der (S := S) (B := B) (pderiv A j)) (ha i)
    simp only [map_sum, der_mul, hmt, zero_mul, add_zero, der_tmul, mul_one] at this
    rw [← this, Finset.sum_eq_single j]
    · simp [t, S]
    · intro l _ hl
      simp [t, S, hl]
    · simp
  let q : S →ₐ[A] B := IsScalarTower.toAlgHom A S B
  let π : S ⊗[A] B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.map q (AlgHom.id A B)
  have hπ : ∀ s w, π (s ⊗ₜ w) = algebraMap S B s ⊗ₜ w := fun s w => rfl
  have hDt : ∀ z ∈ Ideal.span (Set.range t), π z * π P.det = 0 := by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := SocleDet.det_mul_mem (RingHom.ker π) P t j fun r => by
      have : (P.mulVec t) r = f r ⊗ₜ 1 := ha r
      rw [this, RingHom.mem_ker, hπ, hf0, TensorProduct.zero_tmul]
    rw [RingHom.mem_ker, map_mul] at this
    rw [map_mul, mul_assoc, mul_comm (π (t j)), this, mul_zero]
  have hD : ∀ x : B, (TensorProduct.tmul A x 1 - TensorProduct.tmul A 1 x) * π P.det = 0 := by
    intro x
    obtain ⟨s, rfl⟩ := hsurj x
    have := hDt _ (hker (s ⊗ₜ 1 - 1 ⊗ₜ algebraMap S B s) (by simp))
    rwa [map_sub, hπ, hπ, map_one] at this
  have hJ : Algebra.TensorProduct.lmul' (S := B) A (π P.det)
      = algebraMap S B (Matrix.of fun i j => pderiv A j (f i)).det := by
    have e : ∀ z, Algebra.TensorProduct.lmul' (S := B) A (π z) = mu A S B z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul s w => simp [hπ]
    rw [e, AlgHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    exact hmu i j
  rw [← hJ]
  have hεA : ∀ c, ε (algebraMap A B c) = residue A c := fun c => by
    rw [IsScalarTower.algebraMap_apply A S B, hε]
    simp [S, MvPowerSeries.algebraMap_apply]
  let m : Ideal B := (maximalIdeal A).map (algebraMap A B)
  refine exists_trace_eq_form_mul_diagonal A B _ ε (RingHom.ext hεA) (fun x hx => ?_) hD ?_
  · obtain ⟨s, rfl⟩ := hsurj x
    obtain ⟨u, hu⟩ := exists_eq_C_add_sum s
    rw [hε, residue_eq_zero_iff] at hx
    change _ ∈ m.radical
    rw [hu, map_add, map_sum]
    refine add_mem (Ideal.le_radical ?_) (Ideal.sum_mem _ fun j _ => ?_)
    · have : algebraMap S B (C (constantCoeff s)) = algebraMap A B (constantCoeff s) :=
        (IsScalarTower.algebraMap_apply A S B _).symm
      rw [this]
      exact Ideal.mem_map_of_mem _ hx
    · rw [map_mul]
      exact Ideal.mul_mem_right _ _ (map_mem_radical hsurj (X_mem_jacobson j))
  · intro s hs lift hlift hmem
    let κ : ResidueField A →+* B ⧸ m :=
      Ideal.Quotient.lift _ ((Ideal.Quotient.mk m).comp (algebraMap A B)) fun c hc =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hc)
    have hκ : ∀ c, κ (residue A c) = Ideal.Quotient.mk m (algebraMap A B c) := fun c => rfl
    let E : B →ₐ[A] B ⧸ m :=
      { κ.comp ε with commutes' := fun c => by simp [hεA, hκ] }
    have hE : ∀ x, E x = κ (ε x) := fun x => rfl
    let cc : S →ₐ[A] B :=
      { (algebraMap A B).comp (constantCoeff : S →+* A) with
        commutes' := fun r => by simp [S, MvPowerSeries.algebraMap_apply] }
    have hcc : ∀ s, cc s = algebraMap A B (constantCoeff s) := fun s => rfl
    let η : S ⊗[A] B →ₐ[A] B := Algebra.TensorProduct.productMap cc (AlgHom.id A B)
    have hη : ∀ s w, η (s ⊗ₜ w) = algebraMap A B (constantCoeff s) * w := fun s w => rfl
    have e : ∀ z, Algebra.TensorProduct.productMap E (Ideal.Quotient.mkₐ A m) (π z)
        = Ideal.Quotient.mk m (η z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul s w =>
        rw [hπ, hη, map_mul, ← hκ, ← hε]; rfl
    have h1 := e P.det
    rw [hs, map_sum, AlgHom.map_det] at h1
    refine hW (η.mapMatrix P) (fun i => ?_) ?_
    · have := congrArg η (ha i)
      simp only [map_sum, map_mul, hη, mul_one] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [t, hη, P, S]
    · rw [← Ideal.Quotient.eq_zero_iff_mem, ← h1, ← Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Algebra.smul_def, map_mul, ← hκ, hlift]
      rfl
end GlobalTheory.TraceJacobian
