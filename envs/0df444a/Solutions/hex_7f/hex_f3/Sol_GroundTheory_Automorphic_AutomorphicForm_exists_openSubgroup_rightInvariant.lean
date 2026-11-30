-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.exists_openSubgroup_rightInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:33.70192+00:00
-- url     : https://prove2.me/submissions/56f22358-e3a0-4836-97dd-59360f44bf24

import Mathlib
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Theorems.hex_be.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_finset_eval_eq_zero
import Theorems.hex_fc.hex_e5.Thm_GroundTheory_Automorphic_AutomorphicForm_finEmb_mem_maxCompact
import Theorems.hex_ff.hex_79.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_rightTranslate_one__24ccb1867211
import Theorems.hex_98.hex_ac.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_rightTranslate_mul__af4139ea6e7c
import Theorems.hex_9f.hex_ed.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmooth_eventually_mul_finEmb_mul
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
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
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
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
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} (hs : IsSmooth φ)
    (hk : IsKFinite φ) :
    ∃ U : OpenSubgroup (AdelicGLn.FiniteAdelicGL K n),
      (U : Set (AdelicGLn.FiniteAdelicGL K n)) ⊆ AdelicGLn.integralFiniteGL K n ∧
        ∀ g, ∀ u ∈ U, φ (g * finEmb K n u) = φ g := by
  classical
  set Kc := (maxCompact : Subgroup (AdelicGLn.AdelicGL K n))
  set s : Set (AdelicGLn.AdelicGL K n → ℂ) :=
    range fun k : Kc => rightTranslate (k : AdelicGLn.AdelicGL K n) φ with hs_def
  set W := Submodule.span ℂ s
  have : FiniteDimensional ℂ W := hk
  obtain ⟨S, hS⟩ := exists_finset_eval_eq_zero W
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent ℂ s
  have hbfin : b.Finite := by
    have hli : LinearIndependent ℂ (fun x : b => (⟨(x : AdelicGLn.AdelicGL K n → ℂ),
        Submodule.subset_span (hbs x.2)⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      exact hbli
    exact Set.finite_coe_iff.1 hli.finite

  have hbk : ∀ w ∈ b, ∃ k : Kc, w = rightTranslate (k : AdelicGLn.AdelicGL K n) φ := by
    intro w hw
    obtain ⟨k, hk⟩ := hbs hw
    exact ⟨k, hk.symm⟩

  have hstab : ∀ u ∈ AdelicGLn.integralFiniteGL K n, ∀ w ∈ W,
      rightTranslate (finEmb K n u) w ∈ W := by
    intro u hu w hw
    refine Submodule.span_induction (p := fun w _ => rightTranslate (finEmb K n u) w ∈ W)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨k, rfl⟩
      rw [← rightTranslate_mul']
      exact Submodule.subset_span ⟨⟨_, mul_mem (finEmb_mem_maxCompact hu) k.2⟩, rfl⟩
    · exact W.zero_mem
    · intro x y _ _ hx hy
      exact W.add_mem hx hy
    · intro c x _ hx
      exact W.smul_mem c hx

  have hnhds : ∀ᶠ u in 𝓝 (1 : AdelicGLn.FiniteAdelicGL K n),
      u ∈ AdelicGLn.integralFiniteGL K n ∧
        ∀ w ∈ hbfin.toFinset, ∀ x ∈ S, w (x * finEmb K n u) = w x := by
    have h0 : ∀ᶠ u in 𝓝 (1 : AdelicGLn.FiniteAdelicGL K n), u ∈ AdelicGLn.integralFiniteGL K n :=
      (AdelicGLn.isOpen_integralFiniteGL K n).mem_nhds (one_mem _)
    refine h0.and ?_
    rw [eventually_all_finset]
    intro w hw
    rw [eventually_all_finset]
    intro x _
    obtain ⟨k, rfl⟩ := hbk w (hbfin.mem_toFinset.1 hw)
    simpa only [rightTranslate] using hs.eventually_mul_finEmb_mul x k

  let H : Subgroup (AdelicGLn.FiniteAdelicGL K n) :=
    { carrier := {u | u ∈ AdelicGLn.integralFiniteGL K n ∧
        ∀ w ∈ W, rightTranslate (finEmb K n u) w = w}
      one_mem' := ⟨one_mem _, fun w _ => by rw [map_one, rightTranslate_one']⟩
      mul_mem' := fun {u v} hu hv => ⟨mul_mem hu.1 hv.1, fun w hw => by
        rw [map_mul, rightTranslate_mul', hv.2 w hw, hu.2 w hw]⟩
      inv_mem' := fun {u} hu => ⟨inv_mem hu.1, fun w hw => by
        have := congrArg (rightTranslate (finEmb K n u⁻¹)) (hu.2 w hw)
        rw [← rightTranslate_mul', ← map_mul, inv_mul_cancel, map_one, rightTranslate_one'] at this
        exact this.symm⟩ }
  have hHnhds : (H : Set (AdelicGLn.FiniteAdelicGL K n)) ∈ 𝓝 1 := by
    refine Filter.mem_of_superset hnhds fun u hu => ⟨hu.1, fun w hw => ?_⟩

    rw [show W = Submodule.span ℂ b from hbspan.symm] at hw
    refine Submodule.span_induction (p := fun w _ => rightTranslate (finEmb K n u) w = w)
      ?_ ?_ ?_ ?_ hw
    · intro w hwb
      have hwW : w ∈ W := Submodule.subset_span (hbs hwb)
      have hd := W.sub_mem (hstab u hu.1 w hwW) hwW
      have := hS _ hd fun x hx => by
        simp only [Pi.sub_apply, rightTranslate]
        rw [hu.2 w (hbfin.mem_toFinset.2 hwb) x hx, sub_self]
      exact sub_eq_zero.1 this
    · rfl
    · intro x y _ _ hx hy
      rw [show rightTranslate (finEmb K n u) (x + y) =
        rightTranslate (finEmb K n u) x + rightTranslate (finEmb K n u) y from rfl, hx, hy]
    · intro c x _ hx
      rw [show rightTranslate (finEmb K n u) (c • x) = c • rightTranslate (finEmb K n u) x from rfl,
        hx]
  refine ⟨⟨H, Subgroup.isOpen_of_mem_nhds H hHnhds⟩, fun u hu => hu.1, fun g u hu => ?_⟩
  have hφW : φ ∈ W := Submodule.subset_span ⟨1, rightTranslate_one' φ⟩
  exact congrFun (hu.2 φ hφW) g
end GroundTheory.Automorphic.AutomorphicForm
