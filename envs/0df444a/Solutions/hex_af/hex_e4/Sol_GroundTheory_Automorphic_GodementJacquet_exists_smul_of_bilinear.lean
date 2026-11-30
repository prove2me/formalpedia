-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_smul_of_bilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:31:13.401316+00:00
-- url     : https://prove2.me/submissions/8e461585-5912-4ecd-9e83-dfa988fc5132

import Mathlib
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Theorems.hex_a9.hex_89.Thm_GroundTheory_Automorphic_GodementJacquet_apply_fixedProj_of_invariant
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_5b.hex_2c.Thm_GroundTheory_Automorphic_SchurOrthogonality_span_orbit_eq_top
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_c4.hex_68.Thm_GroundTheory_Automorphic_eq_of_invariant_of_eqOn
import Theorems.hex_a8.hex_dc.Thm_GroundTheory_Automorphic_fixedContragredientEquiv_apply
import Theorems.hex_e0.hex_22.Thm_GroundTheory_Automorphic_fixedProj_apply_of_mem
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_45.hex_15.Thm_GroundTheory_Automorphic_isSmooth_contragredient
import Theorems.hex_e7.hex_5a.Thm_GroundTheory_Automorphic_restrictFixed_apply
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
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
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
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open SchurOrthogonality
variable {𝔊 : Type*} [Group 𝔊] [TopologicalSpace 𝔊] [IsTopologicalGroup 𝔊] [LocallyCompactSpace 𝔊]
  [T2Space 𝔊] [TotallyDisconnectedSpace 𝔊]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ 𝔊 W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hρ : IsAdmissible ρ) [ρ.IsIrreducible] {K : Subgroup 𝔊}
    (hKc : IsCompact (K : Set 𝔊)) (hKo : IsOpen (K : Set 𝔊))
    (b : W →ₗ[ℂ] smoothVectors (Representation.dual ρ) →ₗ[ℂ] ℂ)
    (hinvR : ∀ u ∈ fixedVectors ρ K, ∀ k ∈ K, ∀ l, b u (contragredient ρ k l) = b u l)
    (hinvL : ∀ l ∈ fixedVectors (contragredient ρ) K, ∀ k ∈ K, ∀ w, b (ρ k w) l = b w l)
    (hcomm : ∀ u ∈ fixedVectors ρ K, ∀ l ∈ fixedVectors (contragredient ρ) K, ∀ z,
      b (ρ z u) l = b u (contragredient ρ z⁻¹ l)) :
    ∃ c : ℂ, ∀ u ∈ fixedVectors ρ K, ∀ l : smoothVectors (Representation.dual ρ),
      b u l = c * (l : Module.Dual ℂ W) u := by
  classical
  set U := fixedVectors ρ K
  have : FiniteDimensional ℂ U := hρ.2 K hKc hKo
  set FC := fixedVectors (contragredient ρ) K
  set e := fixedContragredientEquiv hρ.1 hKc hKo with he
  set β : U →ₗ[ℂ] Module.Dual ℂ (Module.Dual ℂ U) :=
    (b ∘ₗ U.subtype).compl₂ (FC.subtype ∘ₗ (e.symm : Module.Dual ℂ U →ₗ[ℂ] FC)) with hβ
  set T : U →ₗ[ℂ] U := (Module.evalEquiv ℂ U).symm.toLinearMap ∘ₗ β with hTdef
  have hT : ∀ (u : U) (φ : Module.Dual ℂ U), φ (T u) = b u (e.symm φ : FC) := by
    intro u φ
    have h := congrArg (fun ψ : Module.Dual ℂ (Module.Dual ℂ U) => ψ φ)
      ((Module.evalEquiv ℂ U).apply_symm_apply (β u))
    simpa [hTdef, Module.evalEquiv_apply, hβ] using h
  have hTl : ∀ (u : U) (l : FC), ((l : smoothVectors (Representation.dual ρ)) :
      Module.Dual ℂ W) (T u) = b u l := by
    intro u l
    have h := hT u (e l)
    rw [e.symm_apply_apply] at h
    have h2 : (e l) (T u) = ((l : smoothVectors (Representation.dual ρ)) : Module.Dual ℂ W)
        (T u) := by
      rw [he, fixedContragredientEquiv_apply, restrictFixed_apply]
    rw [← h2, h]

  have hText : ∀ (u : U) (l : smoothVectors (Representation.dual ρ)),
      b u l = (l : Module.Dual ℂ W) (T u) := by
    intro u
    let g : smoothVectors (Representation.dual ρ) →ₗ[ℂ] ℂ :=
      { toFun := fun l => (l : Module.Dual ℂ W) (T u)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heq := eq_of_invariant_of_eqOn (isSmooth_contragredient ρ) hKc hKo (f := b u) (g := g)
      (fun k hk l => hinvR u u.2 k hk l)
      (fun k hk l => by
        show ((contragredient ρ k l : smoothVectors (Representation.dual ρ)) :
          Module.Dual ℂ W) (T u) = (l : Module.Dual ℂ W) (T u)
        rw [contragredient_apply_apply, (T u).2 k⁻¹ (inv_mem hk)])
      (fun l hl => (hTl u ⟨l, hl⟩).symm)
    exact fun l => LinearMap.congr_fun heq l

  have hsep : ∀ x : U, (∀ l : FC, ((l : smoothVectors (Representation.dual ρ)) :
      Module.Dual ℂ W) x = 0) → x = 0 := by
    intro x hx
    refine (Module.forall_dual_apply_eq_zero_iff ℂ x).1 fun φ => ?_
    have := hx (e.symm φ)
    rw [← this]
    conv_lhs => rw [← e.apply_symm_apply φ]
    rw [he, fixedContragredientEquiv_apply, restrictFixed_apply]

  set E := fixedProj ρ hρ.1 hKc hKo
  set S : 𝔊 → U →ₗ[ℂ] U := fun z => E ∘ₗ ρ z ∘ₗ U.subtype with hS
  have hEl : ∀ l : FC, ∀ w : W, ((l : smoothVectors (Representation.dual ρ)) :
      Module.Dual ℂ W) (E w) = (l : Module.Dual ℂ W) w := fun l w =>
    apply_fixedProj_of_invariant hρ.1 hKc hKo (f := (l : Module.Dual ℂ W))
      (fun k hk v => (mem_fixedVectors_contragredient.1 l.2) k hk v) w
  have hcommT : ∀ z (u : U), T (S z u) = S z (T u) := by
    intro z u
    rw [← sub_eq_zero]
    refine hsep _ fun l => ?_
    rw [Submodule.coe_sub, map_sub, sub_eq_zero]
    rw [hTl, show S z (T u) = E (ρ z (T u)) from rfl, hEl]
    have h1 : b (S z u) l = b (ρ z u) l := by
      show b (E (ρ z u)) l = b (ρ z u) l
      exact apply_fixedProj_of_invariant hρ.1 hKc hKo (f := b.flip l)
        (fun k hk w => hinvL l l.2 k hk w) _
    rw [h1, hcomm u u.2 l l.2 z, hText u]
    rw [contragredient_apply_apply, inv_inv]

  have hspan : ∀ x : U, x ≠ 0 → ∀ y : U, y ∈ Submodule.span ℂ (Set.range fun z => S z x) := by
    intro x hx y
    have hx' : (x : W) ≠ 0 := fun h => hx (Subtype.ext h)
    have hy : (y : W) ∈ Submodule.span ℂ (Set.range fun z => ρ z (x : W)) := by
      rw [span_orbit_eq_top hx']; trivial
    have hmap := Submodule.mem_map_of_mem (f := E) hy
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    rwa [show E (y : W) = y from Subtype.ext (fixedProj_apply_of_mem hρ.1 hKc hKo y.2)] at hmap

  by_cases htriv : Subsingleton U
  · refine ⟨0, fun u hu l => ?_⟩
    have : (⟨u, hu⟩ : U) = 0 := Subsingleton.elim _ _
    have hu0 : u = 0 := congrArg Subtype.val this
    rw [hu0, map_zero, LinearMap.zero_apply, map_zero, mul_zero]
  · rw [not_subsingleton_iff_nontrivial] at htriv
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    have hall : ∀ y : U, T y = c • y := by
      intro y
      have hmem : y ∈ Module.End.eigenspace T c := by
        refine Submodule.span_le.2 ?_ (hspan x hx.2 y)
        rintro _ ⟨z, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
        show T (S z x) = c • S z x
        rw [hcommT,
          (Module.End.mem_eigenspace_iff.1 hx.1), map_smul]
      exact Module.End.mem_eigenspace_iff.1 hmem
    refine ⟨c, fun u hu l => ?_⟩
    rw [show u = ((⟨u, hu⟩ : U) : W) from rfl, hText, hall, Submodule.coe_smul, map_smul,
      smul_eq_mul]
end GroundTheory.Automorphic.GodementJacquet
