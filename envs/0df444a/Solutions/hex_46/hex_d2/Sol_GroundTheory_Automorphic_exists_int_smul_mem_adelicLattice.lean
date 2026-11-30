-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_int_smul_mem_adelicLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:11:00.434108+00:00
-- url     : https://prove2.me/submissions/8eae8fb0-d58a-4324-bac6-49ca16039fbd

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Theorems.hex_b8.hex_12.Thm_GroundTheory_Automorphic_vecCoords_toFinAdele
import Theorems.hex_39.hex_9c.Thm_GroundTheory_Automorphic_toFinAdele_smul
import Theorems.hex_a8.hex_19.Thm_GroundTheory_Automorphic_stdLattice_sum
import Theorems.hex_5d.hex_97.Thm_GroundTheory_Automorphic_mem_adelicLattice
import Theorems.hex_16.hex_3d.Thm_GroundTheory_Automorphic_algebraMap_mem_of_isIntegral
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_hermTraceBilin_apply
import Theorems.hex_27.hex_2e.Thm_GroundTheory_Automorphic_isOpen_stdLattice
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_30.hex_dd.Thm_GroundTheory_Automorphic_sum_coords_smul_stdVec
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
import Theorems.hex_53.hex_e3.Thm_GroundTheory_Global_exists_forall_mul_mem_of_mem_nhds
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_98.hex_b7.Thm_GroundTheory_Global_isOpen_integralFiniteAdeles
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
namespace GroundTheory.Automorphic
theorem _root_.solution [DecidableEq κ] (g : unitaryPoints K E H (FinAdele K)) :
    ∃ r : ℤ, r ≠ 0 ∧ ∀ x : ι → K ⊗[K] E, (∀ a, IsIntegral ℤ (vecCoords K b x a)) →
      (r : K) • x ∈ adelicLattice b H g := by
  classical
  set W0 : Set (FinAdele K) := {t | ∀ a : ι × κ, t • (unitaryMat g⁻¹ *ᵥ stdVec (FinAdele K) b a) ∈
    stdLattice ι (FinAdele K) b (intAdeles K)}
  have hW0 : W0 ∈ 𝓝 (0 : FinAdele K) := by
    have hopen : IsOpen W0 := by
      have : W0 = ⋂ a : ι × κ, (fun t : FinAdele K => t • (unitaryMat g⁻¹ *ᵥ
          stdVec (FinAdele K) b a)) ⁻¹' stdLattice ι (FinAdele K) b (intAdeles K) := by
        ext t
        simp [W0]
      rw [this]
      exact isOpen_iInter_of_finite fun a =>
        (isOpen_stdLattice (FinAdele K) b (isOpen_integralFiniteAdeles (R := 𝓞 K) (K := K))).preimage
          (continuous_id.smul continuous_const)
    refine hopen.mem_nhds fun a => ?_
    rw [zero_smul, mem_stdLattice_iff]
    intro c
    rw [vecCoords_zero]
    exact zero_mem _
  obtain ⟨d, hd0, hd⟩ := exists_forall_mul_mem_of_mem_nhds hW0
  set r : ℕ := Ideal.absNorm (Ideal.span {d})
  have hr0 : r ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hd0
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {d}))
  refine ⟨r, by exact_mod_cast hr0, fun x hx => ?_⟩
  rw [mem_adelicLattice, toFinAdele_smul, mulVec_smul]
  have hx' : toFinAdele K E ι x =
      ∑ a, algebraMap K (FinAdele K) (vecCoords K b x a) • stdVec (FinAdele K) b a := by
    conv_lhs => rw [← sum_coords_smul_stdVec b (toFinAdele K E ι x)]
    simp only [vecCoords_toFinAdele]
  rw [hx', mulVec_sum, Finset.smul_sum]
  refine stdLattice_sum b fun a _ => ?_
  rw [mulVec_smul, smul_smul]
  have hre : ((r : ℤ) : K) = algebraMap (𝓞 K) K e * algebraMap (𝓞 K) K d := by
    rw [← map_mul, he, map_natCast, Int.cast_natCast]
  have : algebraMap K (FinAdele K) ((r : ℤ) : K) * algebraMap K (FinAdele K) (vecCoords K b x a) =
      algebraMap K (FinAdele K) (algebraMap (𝓞 K) K d) *
        algebraMap K (FinAdele K) (algebraMap (𝓞 K) K e * vecCoords K b x a) := by
    rw [hre]
    simp only [← map_mul]
    congr 1
    rw [map_mul]
    ring
  rw [this]
  exact hd _ (algebraMap_mem_of_isIntegral ((RingOfIntegers.isIntegral_coe e).mul (hx a))) a
end GroundTheory.Automorphic
