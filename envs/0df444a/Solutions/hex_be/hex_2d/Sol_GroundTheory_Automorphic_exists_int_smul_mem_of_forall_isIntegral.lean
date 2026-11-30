-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_int_smul_mem_of_forall_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:39:10.747265+00:00
-- url     : https://prove2.me/submissions/aaa93f72-4161-4514-8832-16cc19cb269d

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Theorems.hex_ee.hex_02.Thm_GroundTheory_Automorphic_vecCoords_smul
import Theorems.hex_8a.hex_06.Thm_GroundTheory_Automorphic_vecCoords_stdVec
import Theorems.hex_39.hex_9c.Thm_GroundTheory_Automorphic_toFinAdele_smul
import Theorems.hex_36.hex_95.Thm_GroundTheory_Automorphic_exists_int_mul_isIntegral
import Theorems.hex_dc.hex_87.Thm_GroundTheory_Automorphic_stdVec_mem_stdLattice
import Theorems.hex_10.hex_ac.Thm_GroundTheory_Automorphic_unitaryMat_inv_mul
import Theorems.hex_5d.hex_97.Thm_GroundTheory_Automorphic_mem_adelicLattice
import Theorems.hex_ff.hex_21.Thm_GroundTheory_Automorphic_mem_transLattice
import Theorems.hex_64.hex_10.Thm_GroundTheory_Automorphic_closure_image_adelicLattice
import Theorems.hex_06.hex_a4.Thm_GroundTheory_Automorphic_algebraMap_hermTrace
import Theorems.hex_16.hex_3d.Thm_GroundTheory_Automorphic_algebraMap_mem_of_isIntegral
import Theorems.hex_ce.hex_4f.Thm_GroundTheory_Automorphic_continuous_sum_coords_mul
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_hermTraceBilin_apply
import Theorems.hex_c9.hex_d0.Thm_GroundTheory_Automorphic_hermTrace_eq_sum_traceGram
import Theorems.hex_36.hex_69.Thm_GroundTheory_Automorphic_hermTrace_mulVec
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_ec.hex_18.Thm_GroundTheory_Global_t2Space_finiteAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.hermTraceBilin_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable {H : Matrix ι ι E} {b}
variable (H b)
namespace GroundTheory.Automorphic
theorem _root_.solution [DecidableEq κ] (hM : IsUnit (traceGram H b).det) (c : K)
    (hc : c ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ (g : unitaryPoints K E H (FinAdele K)) (y : ι → K ⊗[K] E),
      (∀ x ∈ adelicLattice b H g, IsIntegral ℤ (c * hermTrace K H K y x)) →
        (m : K) • y ∈ adelicLattice b H g := by
  classical
  set M := traceGram H b
  set A : Matrix (ι × κ) (ι × κ) K := c • Mᵀ
  have hA : IsUnit A.det := by
    rw [Matrix.det_smul, Matrix.det_transpose]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 hc)).mul hM
  set N := A⁻¹
  obtain ⟨m, hm0, hm⟩ := exists_int_mul_isIntegral
    (Finset.univ.image fun p : (ι × κ) × (ι × κ) => N p.1 p.2)
  refine ⟨m, hm0, fun g y hy => ?_⟩
  set φ := algebraMap K (FinAdele K)
  set p := toFinAdele K E ι y
  set u := unitaryMat g⁻¹ *ᵥ p
  have hT2 : T2Space (FinAdele K) := t2Space_finiteAdeleRing K

  have hS : ∀ a, φ c * hermTrace K H (FinAdele K) p (unitaryMat g *ᵥ stdVec (FinAdele K) b a) ∈
      intAdeles K := by
    have hclosed : IsClosed {z : ι → FinAdele K ⊗[K] E |
        φ c * hermTrace K H (FinAdele K) p z ∈ intAdeles K} := by
      have hfun : (fun z : ι → FinAdele K ⊗[K] E => φ c * hermTrace K H (FinAdele K) p z) =
          fun z => φ c * ∑ a, ∑ c', vecCoords (FinAdele K) b p a * vecCoords (FinAdele K) b z c' *
            φ (M a c') := by
        funext z
        rw [hermTrace_eq_sum_traceGram (H := H) (b := b) (FinAdele K)]
      have hcont : Continuous fun z : ι → FinAdele K ⊗[K] E =>
          φ c * hermTrace K H (FinAdele K) p z := by
        rw [hfun]
        exact continuous_const.mul (continuous_sum_coords_mul p fun a c' => φ (M a c'))
      exact (isCompact_integralFiniteAdeles K).isClosed.preimage hcont
    have hsub : toFinAdele K E ι '' (adelicLattice b H g : Set (ι → K ⊗[K] E)) ⊆
        {z | φ c * hermTrace K H (FinAdele K) p z ∈ intAdeles K} := by
      rintro _ ⟨x, hx, rfl⟩
      show φ c * hermTrace K H (FinAdele K) p (toFinAdele K E ι x) ∈ intAdeles K
      rw [← algebraMap_hermTrace, ← map_mul]
      exact algebraMap_mem_of_isIntegral (hy x hx)
    have hcl := closure_minimal hsub hclosed
    rw [closure_image_adelicLattice] at hcl
    intro a
    apply hcl
    rw [mem_transLattice, mulVec_mulVec, unitaryMat_inv_mul, one_mulVec]
    exact stdVec_mem_stdLattice b a

  set cu : ι × κ → FinAdele K := fun a => vecCoords (FinAdele K) b u a
  have hAu : ∀ a, (A.map φ *ᵥ cu) a ∈ intAdeles K := by
    intro a
    have h := hS a
    rw [← hermTrace_mulVec g⁻¹, mulVec_mulVec, unitaryMat_inv_mul, one_mulVec,
      hermTrace_eq_sum_traceGram (H := H) (b := b) (FinAdele K)] at h
    simp only [vecCoords_stdVec, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    convert h using 1
    simp only [mulVec, dotProduct, Matrix.map_apply, A, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul, map_mul, Finset.mul_sum, cu]
    refine Finset.sum_congr rfl fun a' _ => ?_
    ring
  have hcu : cu = N.map φ *ᵥ (A.map φ *ᵥ cu) := by
    rw [mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul A hA, Matrix.map_one φ (map_zero φ)
      (map_one φ), one_mulVec]
  rw [mem_adelicLattice, toFinAdele_smul, mulVec_smul, mem_stdLattice_iff]
  intro a
  rw [vecCoords_smul]
  change φ m * cu a ∈ intAdeles K
  rw [hcu, mulVec, dotProduct, Finset.mul_sum]
  refine Subring.sum_mem _ fun a' _ => ?_
  rw [Matrix.map_apply, ← mul_assoc, ← map_mul]
  exact mul_mem (algebraMap_mem_of_isIntegral (hm _ (Finset.mem_image_of_mem _
    (Finset.mem_univ (a, a'))))) (hAu a')
end GroundTheory.Automorphic
