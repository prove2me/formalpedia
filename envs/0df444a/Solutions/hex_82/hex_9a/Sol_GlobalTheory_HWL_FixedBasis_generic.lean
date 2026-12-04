-- Prove2me | solution 1 for GlobalTheory.HWL.FixedBasis.generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:36:08.576523+00:00
-- url     : https://prove2.me/submissions/6c8b6e62-3601-4d51-a281-186ad11115ad

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
import Theorems.hex_70.hex_ba.Thm_GlobalTheory_HWL_FixedBasis_shift_mem
import Theorems.hex_17.hex_3e.Thm_GlobalTheory_HWL_FixedBasis_exists_fixed
import Theorems.hex_69.hex_76.Thm_GlobalTheory_HWL_FixedBasis_mem_mult
import Theorems.hex_76.hex_86.Thm_GlobalTheory_HWL_FixedBasis_mult_sep
import Theorems.hex_16.hex_ed.Thm_GlobalTheory_HWL_FixedBasis_mult_complete
import Theorems.hex_ae.hex_a3.Thm_GlobalTheory_HWL_FixedBasis_exists_basis
import Theorems.hex_53.hex_1c.Thm_GlobalTheory_HWL_FixedBasis_surjective_of_matrix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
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
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {H Z O W T ι κ : Type} [Group H] [CommRing Z] [CommRing O] [CommRing W] [Algebra Z O]
  [Algebra Z W] [AddCommGroup T] [Module O T] [Module Z T] [IsScalarTower Z O T] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.HWL.FixedBasis
theorem _root_.solution (b : Module.Basis ι O T) (c : Module.Basis κ Z T) (ρ : H →* (T →ₗ[O] T))
    (a : H →* (W ≃ₐ[Z] W)) (p : ℕ) [Nontrivial (O ⊗[Z] W)]
    [IsAdicComplete (Ideal.span {(p : O ⊗[Z] W)}) (O ⊗[Z] W)]
    (𝒩 : Set (Subgroup H)) (hnorm : ∀ N ∈ 𝒩, N.Normal)
    (hdir : ∀ N ∈ 𝒩, ∀ N' ∈ 𝒩, ∃ N'' ∈ 𝒩, N'' ≤ N ∧ N'' ≤ N')
    (hfin : ∀ N ∈ 𝒩, Finite (H ⧸ N))
    (hsmall : ∀ m, ∃ N ∈ 𝒩, ∀ ν ∈ N, ∀ i, ρ ν (b i) - b i ∈ mult T (p : Z) m)
    (hbase : ∀ N ∈ 𝒩, ∀ [Fintype (H ⧸ N)] {μ : Type} [Fintype μ] [DecidableEq μ]
      (B : H ⧸ N → Matrix μ μ Z) (q₀ : H ⧸ N), IsUnit (B q₀).det →
      ∃ y : W, (∀ ν ∈ N, a ν y = y) ∧ IsUnit (∑ q, a q.out y • (B q).map (algebraMap Z W)).det) :
    ∃ e : Module.Basis ι (O ⊗[Z] W) ((O ⊗[Z] W) ⊗[O] T), ∀ g i,
      TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id O O) (a g).toAlgHom).toLinearMap
        (ρ g) (e i) = e i := by
  classical
  let σ : H → (O ⊗[Z] W →ₐ[O] O ⊗[Z] W) := fun g =>
    Algebra.TensorProduct.map (AlgHom.id O O) (a g).toAlgHom
  have hσ : ∀ g (w : W), σ g ((1 : O) ⊗ₜ[Z] w) = (1 : O) ⊗ₜ[Z] a g w := fun g w => by simp [σ]
  have hσmul : ∀ g h x, σ (g * h) x = σ g (σ h x) := fun g h x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul o w => simp [σ]
    | add x y hx hy => simp [hx, hy]
  let τ : H → (O ⊗[Z] W) ⊗[O] T →+ (O ⊗[Z] W) ⊗[O] T := fun g =>
    (TensorProduct.map (σ g).toLinearMap (ρ g)).toAddMonoidHom
  have hτ : ∀ g r t, τ g (r ⊗ₜ[O] t) = σ g r ⊗ₜ[O] ρ g t := fun g r t => by simp [τ]
  have hmul : ∀ g h x, τ (g * h) x = τ g (τ h x) := fun g h x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r t => simp [hτ, hσmul]
    | add x y hx hy => simp [hx, hy]
  have hsm : ∀ g r x, τ g (r • x) = σ g r • τ g x := fun g r x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r' t => simp only [TensorProduct.smul_tmul', hτ, smul_eq_mul, map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  let bM := Algebra.TensorProduct.basis (O ⊗[Z] W) b
  have hbM : ∀ i, bM i = 1 ⊗ₜ[O] b i := fun i => Algebra.TensorProduct.basis_apply b i
  let J := mult ((O ⊗[Z] W) ⊗[O] T) (p : O ⊗[Z] W)
  have hJ : ∀ n g, ∀ x ∈ J n, τ g x ∈ J n := by
    rintro n g _ ⟨z, rfl⟩
    exact ⟨τ g z, by simp only [LinearMap.lsmul_apply, hsm, map_pow, map_natCast]⟩
  have htr : ∀ N ∈ 𝒩, ∃ (_ : Fintype (H ⧸ N)) (b : O ⊗[Z] W), (∀ ν ∈ N, σ ν b = b) ∧
      ∑ q : H ⧸ N, σ q.out b = 1 := by
    intro N hN
    haveI := hfin N hN
    letI := Fintype.ofFinite (H ⧸ N)
    obtain ⟨y, hy, hu⟩ := hbase N hN (μ := Unit) (fun _ => 1) ((1 : H) : H ⧸ N) (by simp)
    rw [Matrix.det_unique, Matrix.sum_apply] at hu
    have hu' : IsUnit (∑ q : H ⧸ N, a q.out y) := by simpa using hu
    have ht : ∀ h, a h (∑ q : H ⧸ N, a q.out y) = ∑ q : H ⧸ N, a q.out y := fun h => by
      have := shift_mem (fun g => (a g).toAddEquiv.toAddMonoidHom) (fun g h x => by simp) ⊥
        (fun g x hx => by rw [AddSubgroup.mem_bot] at hx ⊢; simp [hx]) N y
        (fun ν hν => by simp [hy ν hν]) h
      exact sub_eq_zero.1 (AddSubgroup.mem_bot.1 this)
    obtain ⟨w, hw⟩ := hu'.exists_right_inv
    have hwf : ∀ h, a h w = w := fun h => by
      have h1 := congrArg (a h) hw
      rw [map_mul, map_one, ht h] at h1
      exact hu'.mul_left_cancel (h1.trans hw.symm)
    refine ⟨inferInstance, (1 : O) ⊗ₜ[Z] (y * w), fun ν hν => ?_, ?_⟩
    · rw [hσ, map_mul, hy ν hν, hwf]
    · simp only [hσ, map_mul, hwf]
      rw [← TensorProduct.tmul_sum, ← Finset.sum_mul, hw]
      rfl
  have hz : ∀ (z : Z) (t : T), (1 : O ⊗[Z] W) ⊗ₜ[O] (z • t) =
      ((1 : O) ⊗ₜ[Z] algebraMap Z W z) • ((1 : O ⊗[Z] W) ⊗ₜ[O] t) := fun z t => by
    rw [← algebraMap_smul O z t, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hsmall' : ∀ m, ∃ N ∈ 𝒩, ∀ i, ∀ ν ∈ N, τ ν (bM i) - bM i ∈ J m := fun m => by
    obtain ⟨N, hN, h⟩ := hsmall m
    refine ⟨N, hN, fun i ν hν => ?_⟩
    obtain ⟨z, hz'⟩ := mem_mult.1 (h ν hν i)
    refine mem_mult.2 ⟨1 ⊗ₜ[O] z, ?_⟩
    rw [hbM, hτ, map_one, ← TensorProduct.tmul_sub, ← hz', hz, map_pow, map_natCast]
    congr 1
    have := map_pow (Algebra.TensorProduct.includeRight : W →ₐ[Z] O ⊗[Z] W) (p : W) (m + 1)
    rw [map_natCast] at this
    exact this.symm
  obtain ⟨N₀, hN₀, h₀⟩ := hsmall' 0
  haveI := hfin N₀ hN₀
  letI := Fintype.ofFinite (H ⧸ N₀)
  obtain ⟨y, hy, hu⟩ := hbase N₀ hN₀
    (fun q => LinearMap.toMatrix c c ((ρ q.out).restrictScalars Z)) ((1 : H) : H ⧸ N₀) (by
      haveI := Module.Free.of_basis c
      haveI := Module.Finite.of_basis c
      rw [LinearMap.det_toMatrix, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
      exact (Module.End.isUnit_iff (ρ _)).1 ((Group.isUnit _).map ρ))
  have hex := fun i => exists_fixed (fun g => σ g) τ hmul hsm J hJ (mult_complete bM _)
    (mult_sep bM _) 𝒩 hnorm hdir htr (bM i)
    (fun m => (hsmall' m).imp fun N h => ⟨h.1, h.2 i⟩) N₀ hN₀ (h₀ i) ((1 : O) ⊗ₜ[Z] y)
    (fun ν hν => by rw [hσ, hy ν hν])
  choose e he he' using hex
  let u : (O ⊗[Z] W) ⊗[O] T →ₗ[O ⊗[Z] W] (O ⊗[Z] W) ⊗[O] T :=
    ∑ q : H ⧸ N₀, ((1 : O) ⊗ₜ[Z] a q.out y) • (ρ q.out).baseChange (O ⊗[Z] W)
  have hut : ∀ t, u (1 ⊗ₜ[O] t) =
      ∑ q : H ⧸ N₀, ((1 : O) ⊗ₜ[Z] a q.out y) • ((1 : O ⊗[Z] W) ⊗ₜ[O] ρ q.out t) := fun t => by
    simp only [u, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul]
  have hsurj : Function.Surjective u := by
    refine surjective_of_matrix
      (Algebra.TensorProduct.includeRight : W →ₐ[Z] O ⊗[Z] W).toRingHom
      (fun k => 1 ⊗ₜ[O] c k) ?_ u _ hu fun k => ?_
    · rw [eq_top_iff, ← bM.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [hbM, ← c.sum_repr (b i), TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [hz]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [hut]
      simp only [Matrix.sum_apply, map_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      conv_lhs => rw [← c.sum_repr (ρ q.out (c k)), TensorProduct.tmul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz, smul_smul]
      simp [LinearMap.toMatrix_apply]
  obtain ⟨e', he''⟩ := exists_basis bM _ u hsurj e fun i => by
    have := he' i
    simp only [hbM, hσ, hτ, map_one] at this
    rw [hbM, hut]
    exact this
  exact ⟨e', fun g i => by rw [he'']; exact he i g⟩
end GlobalTheory.HWL.FixedBasis
