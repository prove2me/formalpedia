-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.exists_adelicNorm_vecMul_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:32:17.976511+00:00
-- url     : https://prove2.me/submissions/dd5a3b17-aa57-4aff-b311-32220de59958

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
import Theorems.hex_99.hex_97.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_le_of_local
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_c5.hex_97.Thm_GroundTheory_Automorphic_Reduction_continuous_GL_apply
import Theorems.hex_8a.hex_b1.Thm_GroundTheory_Automorphic_Reduction_continuous_finAt
import Theorems.hex_9b.hex_13.Thm_GroundTheory_Automorphic_Reduction_continuous_infAt
import Theorems.hex_ac.hex_c4.Thm_GroundTheory_Automorphic_Reduction_euclidNorm_vecMul_le
import Theorems.hex_3d.hex_fa.Thm_GroundTheory_Automorphic_Reduction_exists_finite_forall_mem_integralGL
import Theorems.hex_98.hex_53.Thm_GroundTheory_Automorphic_Reduction_exists_one_le_bound
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_17.hex_c4.Thm_GroundTheory_Automorphic_Reduction_finComp_vecMul_GL
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_a6.hex_a5.Thm_GroundTheory_Automorphic_Reduction_infComp_vecMul_GL
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_39.hex_1e.Thm_GroundTheory_Automorphic_Reduction_norm_vecMul_integralGL
import Theorems.hex_d5.hex_52.Thm_GroundTheory_Automorphic_Reduction_norm_vecMul_le_of_norm_le
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {C : Set (AdelicGLn.AdelicGL K n)} (hC : IsCompact C) :
    ∃ P : ℝ, 0 < P ∧ ∀ g ∈ C, ∀ y : Fin n → 𝔸[K], HasFiniteContent y →
      adelicNorm (y ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K])) ≤ P * adelicNorm y := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun g _ y _ => ?_⟩
    rw [one_mul, Subsingleton.elim (y ᵥ* (g : Matrix (Fin 0) (Fin 0) 𝔸[K])) y]
  obtain ⟨S, hS⟩ := exists_finite_forall_mem_integralGL hC
  have hinf : ∀ w : InfinitePlace K, ∃ m : ℝ, 1 ≤ m ∧ ∀ g ∈ C, ∀ i j : Fin n,
      ‖(infAt w g : GL (Fin n) w.Completion) i j‖ ≤ m := fun w => by
    obtain ⟨m, hm1, hm⟩ := exists_one_le_bound hC (f := fun g : AdelicGLn.AdelicGL K n =>
      ∑ i, ∑ j, ‖(infAt w g : GL (Fin n) w.Completion) i j‖)
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((continuous_GL_apply i j).comp (continuous_infAt w)).norm)
    refine ⟨m, hm1, fun g hg i j => le_trans ?_ (hm g hg)⟩
    exact (Finset.single_le_sum (f := fun j => ‖(infAt w g : GL (Fin n) w.Completion) i j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(infAt w g : GL (Fin n) w.Completion) i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hfin : ∀ v : HeightOneSpectrum (𝓞 K), ∃ m : ℝ, 1 ≤ m ∧ ∀ g ∈ C, ∀ i j : Fin n,
      ‖(finAt v g : GL (Fin n) (v.adicCompletion K)) i j‖ ≤ m := fun v => by
    obtain ⟨m, hm1, hm⟩ := exists_one_le_bound hC (f := fun g : AdelicGLn.AdelicGL K n =>
      ∑ i, ∑ j, ‖(finAt v g : GL (Fin n) (v.adicCompletion K)) i j‖)
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((continuous_GL_apply i j).comp (continuous_finAt v)).norm)
    refine ⟨m, hm1, fun g hg i j => le_trans ?_ (hm g hg)⟩
    exact (Finset.single_le_sum (f := fun j => ‖(finAt v g : GL (Fin n) (v.adicCompletion K)) i j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(finAt v g : GL (Fin n) (v.adicCompletion K)) i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  choose a ha1 ha using hinf
  choose b hb1 hb using hfin
  set b' : HeightOneSpectrum (𝓞 K) → ℝ := fun v => if v ∈ S then b v else 1 with hb'
  set P : ℝ := (∏ w, (√n * (n * a w)) ^ w.mult) * ∏ v ∈ S, b' v with hP
  have hPpos : 0 < P := by
    refine mul_pos (Finset.prod_pos fun w _ => pow_pos ?_ _) (Finset.prod_pos fun v hv => ?_)
    · have : (0 : ℝ) < n := Nat.cast_pos.2 hn
      exact mul_pos (Real.sqrt_pos.2 this) (mul_pos this (lt_of_lt_of_le one_pos (ha1 w)))
    · rw [hb']
      dsimp only
      rw [if_pos hv]
      exact lt_of_lt_of_le one_pos (hb1 v)
  refine ⟨P, hPpos, fun g hg y hy => ?_⟩
  refine (adelicNorm_le_of_local (hy.vecMul g) hy (fun w => √n * (n * a w)) b' S (fun w => ?_)
    (fun v hv => by rw [hb']; dsimp only; rw [if_neg hv]) (fun v => ?_)).trans (le_of_eq rfl)
  · rw [infComp_vecMul_GL]
    exact euclidNorm_vecMul_le (zero_le_one.trans (ha1 w)) (ha w g hg) _
  · rw [finComp_vecMul_GL, hb']
    dsimp only
    split_ifs with hv
    · exact norm_vecMul_le_of_norm_le v (zero_le_one.trans (hb1 v)) (hb v g hg) _
    · rw [norm_vecMul_integralGL v (hS g hg v hv), one_mul]
end GroundTheory.Automorphic.Reduction
