-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_coeffFE_of_inducedFE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:43:38.078659+00:00
-- url     : https://prove2.me/submissions/bd20e637-7349-4ab1-ac23-1314f7b4ef57

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Theorems.hex_89.hex_8b.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_inv_mul
import Theorems.hex_cb.hex_9e.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_invariant
import Theorems.hex_46.hex_d9.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_and_integral_mul_coeff_eq
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_a1.hex_3c.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_antitone
import Theorems.hex_df.hex_64.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_le
import Theorems.hex_dc.hex_bc.Thm_GroundTheory_Automorphic_GLnLocal_hasBasis_nhds_one
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_ad.hex_a3.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_comp_mul_left
import Theorems.hex_d2.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_congruence_invariant
import Theorems.hex_cf.hex_b5.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_invariant
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_72.hex_aa.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_sum
import Theorems.hex_e7.hex_bd.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_mul
import Theorems.hex_63.hex_7b.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_of_mem_integralGL
import Theorems.hex_dd.hex_4f.Thm_GroundTheory_Automorphic_GodementJacquet_exists_eval_decomposition
import Theorems.hex_a4.hex_9e.Thm_GroundTheory_Automorphic_GodementJacquet_exists_extend_dual
import Theorems.hex_f5.hex_d7.Thm_GroundTheory_Automorphic_GodementJacquet_exists_reps_congruenceSubgroup
import Theorems.hex_fc.hex_b3.Thm_GroundTheory_Automorphic_GodementJacquet_isCompact_shell
import Theorems.hex_5d.hex_cd.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_inv
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_91.hex_57.Thm_GroundTheory_Automorphic_Measures_inv_eq_self_GL
import Theorems.hex_97.hex_87.Thm_GroundTheory_Automorphic_Parabolic_exists_embedding_parabolicInd
import Theorems.hex_64.hex_4a.Thm_GroundTheory_Automorphic_Parabolic_isOpen_subgroupOf_levi
import Theorems.hex_48.hex_be.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_parabolicInd
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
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
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [π.IsIrreducible] (hπ : IsAdmissible π)
    (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1)
    (hI : ∀ (β : Fin n → ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
      (σ : Representation ℂ (levi F n β) W), IsAdmissible σ → σ.IsIrreducible → IsCuspidal σ →
        ∃ γ, InducedFE F σ μ ψ γ) :
    ∃ γ : RatFunc ℂ, ∀ Φ : Matrix (Fin n) (Fin n) F → ℂ, IsSchwartzBruhat Φ → ∀ v : V,
      ∀ ℓ ∈ smoothVectors (Representation.dual π),
        (∃ s₁ : ℝ, ∀ s : ℂ, s₁ < s.re → Integrable (fun g : GL (Fin n) F =>
          Φ (g : Matrix (Fin n) (Fin n) F) * matrixCoeff π v ℓ g *
            detPow g (s + ((n : ℂ) - 1) / 2)) μ) ∧
        (∃ s₁ : ℝ, ∀ s : ℂ, s.re < s₁ → Integrable (fun g : GL (Fin n) F =>
          localMatrixFourier ψ Φ (g : Matrix (Fin n) (Fin n) F) * matrixCoeff π v ℓ g⁻¹ *
            detPow g ((1 - s) + ((n : ℂ) - 1) / 2)) μ) ∧
        RatFE F γ (zetaIntegral μ Φ (matrixCoeff π v ℓ))
          (fun s => zetaIntegral μ (localMatrixFourier ψ Φ) (fun g => matrixCoeff π v ℓ g⁻¹)
            (1 - s)) := by
  classical
  obtain ⟨β, W, _, _, σ, hσirr, hσs, hσc, hσa, ι, hι⟩ :=
    exists_embedding_parabolicInd (π := π) hπ.1
  obtain ⟨γ, hγ⟩ := hI β W σ hσa hσirr hσc
  refine ⟨γ, fun Φ hΦ v ℓ hℓ => ?_⟩
  have : μ.IsInvInvariant := ⟨inv_eq_self_GL F n μ⟩

  obtain ⟨m₀, hm₀⟩ := hΦ.exists_congruence_invariant
  obtain ⟨m₁, -, hm₁⟩ := (hasBasis_nhds_one F n).mem_iff.1
    ((hπ.1 v).mem_nhds (one_mem (stabilizerOf π v)))
  obtain ⟨m₂, -, hm₂⟩ := (hasBasis_nhds_one F n).mem_iff.1
    ((mem_smoothVectors.1 hℓ).mem_nhds (one_mem (stabilizerOf (Representation.dual π) ℓ)))
  set m := max m₀ (max m₁ m₂) with hmdef
  set K := congruenceSubgroup F n m with hKdef
  have hKc : IsCompact (K : Set (GL (Fin n) F)) := isCompact_congruenceSubgroup F n m
  have hKo : IsOpen (K : Set (GL (Fin n) F)) := isOpen_congruenceSubgroup F n m
  have hK0 : ∀ k ∈ K, k ∈ integralGL F n := fun k hk => congruenceSubgroup_le F n m hk
  have hvK : ∀ k ∈ K, π k v = v := fun k hk =>
    hm₁ (congruenceSubgroup_antitone F n (le_max_of_le_right (le_max_left m₁ m₂)) hk)
  have hℓK : ∀ k ∈ K, ∀ x, ℓ (π k x) = ℓ x := mem_fixedVectors_dual.1 fun k hk =>
    hm₂ (congruenceSubgroup_antitone F n (le_max_of_le_right (le_max_right m₁ m₂)) hk)
  have hΦK : ∀ k ∈ K, ∀ X, Φ ((k : Matrix (Fin n) (Fin n) F) * X) = Φ X ∧
      Φ (X * (k : Matrix (Fin n) (Fin n) F)) = Φ X := fun k hk =>
    hm₀ k (congruenceSubgroup_antitone F n (le_max_left _ _) hk)

  obtain ⟨lam, hlamK, hlam⟩ := exists_extend_dual hπ.1 (isSmooth_parabolicInd σ) ι hι hKc hKo hℓK
  obtain ⟨R, hR₀, hR⟩ := exists_reps_congruenceSubgroup F n m
  obtain ⟨ℓx, hℓxK, hdec⟩ := exists_eval_decomposition hσs hR₀ hR lam
  set φ : parabolicIndSpace F n β σ := ι v with hφdef
  have hφK : φ ∈ fixedVectors (parabolicInd F n β σ) K := fun k hk => by
    rw [hφdef, ← ι.isIntertwining, hvK k hk]
  have hf : ∀ g, matrixCoeff π v ℓ g = lam (parabolicInd F n β σ g φ) := fun g => by
    rw [matrixCoeff, ← hlam, hφdef, ι.isIntertwining]
  have hℓxs : ∀ x, ℓx x ∈ smoothVectors (Representation.dual σ) := fun x =>
    mem_smoothVectors_of_mem_fixedVectors (isOpen_subgroupOf_levi hKo) (hℓxK x)

  set Φx : GL (Fin n) F → Matrix (Fin n) (Fin n) F → ℂ := fun x X =>
    Φ (((x⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * X) with hΦxdef
  have hΦx : ∀ x, IsSchwartzBruhat (Φx x) := fun x => hΦ.comp_mul_left x⁻¹
  have hJ := fun x : GL (Fin n) F =>
    hγ (Φx x) (hΦx x) (φ : GL (Fin n) F → W) φ.2 (ℓx x) (hℓxs x)
  choose hJA hJB hJR using hJ
  choose sA hsA using hJA
  choose sB hsB using hJB
  set SA : ℝ := ∑ x ∈ R, |sA x| with hSA
  have hSAx : ∀ x ∈ R, sA x ≤ SA := fun x hx =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |sA x|)
      (fun _ _ => abs_nonneg _) hx)
  set SB : ℝ := -∑ x ∈ R, |sB x| with hSB
  have hSBx : ∀ x ∈ R, SB ≤ sB x := fun x hx => by
    have h1 := Finset.single_le_sum (f := fun x => |sB x|) (fun _ _ => abs_nonneg _) hx
    have h2 := neg_abs_le (sB x)
    linarith

  obtain ⟨r, A, -, hA⟩ := hΦ.exists_invariant
  have hAdec : ∀ s : ℂ, SA < s.re →
      Integrable (fun g : GL (Fin n) F => (Φ (g : Matrix (Fin n) (Fin n) F) * detPow g (s + ((n : ℂ) - 1) / 2)) *
        lam (parabolicInd F n β σ g φ)) μ ∧
      ∫ g : GL (Fin n) F, (Φ (g : Matrix (Fin n) (Fin n) F) * detPow g (s + ((n : ℂ) - 1) / 2)) *
        lam (parabolicInd F n β σ g φ) ∂μ =
        ∑ x ∈ R, ∫ g : GL (Fin n) F, (Φ (g : Matrix (Fin n) (Fin n) F) * detPow g (s + ((n : ℂ) - 1) / 2)) *
          ℓx x ((φ : GL (Fin n) F → W) (x * g)) ∂μ := by
    intro s hs
    refine integrable_and_integral_mul_coeff_eq μ hKc hKo hK0 hlamK hφK hdec
      (H := fun g : GL (Fin n) F => Φ (g : Matrix (Fin n) (Fin n) F) * detPow g (s + ((n : ℂ) - 1) / 2))
      (fun k hk g => ?_) (fun k hk g => ?_) (fun j => ?_) (fun x hx => ?_)
    · rw [Units.val_mul, (hΦK k hk _).1, detPow_mul, detPow_of_mem_integralGL (hK0 k hk), one_mul]
    · rw [Units.val_mul, (hΦK k hk _).2, detPow_mul, detPow_of_mem_integralGL (hK0 k hk), mul_one]
    · refine HasCompactSupport.intro (isCompact_shell F n A j) fun g hg => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hj
      · by_contra hne
        exact hg ⟨hA _ (left_ne_zero_of_mul hne), hj⟩
      · rfl
    · refine ((hsA x s (lt_of_le_of_lt (hSAx x hx) hs)).comp_mul_left x).congr
        (Filter.Eventually.of_forall fun g => ?_)
      simp only [Φx]
      rw [Units.val_mul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mul, detPow_mul, detPow_of_mem_integralGL (hR₀ x hx), one_mul]

  have hΦh : IsSchwartzBruhat (localMatrixFourier ψ Φ) := hΦ.localMatrixFourier hψ hψ1
  have hΦhK := localMatrixFourier_invariant ψ hK0 hΦK
  obtain ⟨r', A', -, hA'⟩ := hΦh.exists_invariant
  have hBdec : ∀ s : ℂ, s.re < SB →
      Integrable (fun g : GL (Fin n) F =>
        (localMatrixFourier ψ Φ ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
          detPow g⁻¹ (1 - s + ((n : ℂ) - 1) / 2)) * lam (parabolicInd F n β σ g φ)) μ ∧
      ∫ g : GL (Fin n) F, (localMatrixFourier ψ Φ ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
          detPow g⁻¹ (1 - s + ((n : ℂ) - 1) / 2)) * lam (parabolicInd F n β σ g φ) ∂μ =
        ∑ x ∈ R, ∫ g : GL (Fin n) F,
          (localMatrixFourier ψ Φ ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
            detPow g⁻¹ (1 - s + ((n : ℂ) - 1) / 2)) * ℓx x ((φ : GL (Fin n) F → W) (x * g)) ∂μ := by
    intro s hs
    refine integrable_and_integral_mul_coeff_eq μ hKc hKo hK0 hlamK hφK hdec
      (H := fun g : GL (Fin n) F =>
        localMatrixFourier ψ Φ ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
          detPow g⁻¹ (1 - s + ((n : ℂ) - 1) / 2))
      (fun k hk g => ?_) (fun k hk g => ?_) (fun j => ?_) (fun x hx => ?_)
    · rw [_root_.mul_inv_rev, Units.val_mul, (hΦhK k⁻¹ (inv_mem hk) _).2, detPow_mul,
        detPow_of_mem_integralGL (hK0 _ (inv_mem hk)), mul_one]
    · rw [_root_.mul_inv_rev, Units.val_mul, (hΦhK k⁻¹ (inv_mem hk) _).1, detPow_mul,
        detPow_of_mem_integralGL (hK0 _ (inv_mem hk)), one_mul]
    · refine HasCompactSupport.intro ((isCompact_shell F n A' (-j)).image continuous_inv)
        fun g hg => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hj
      · by_contra hne
        exact hg ⟨g⁻¹, ⟨hA' _ (left_ne_zero_of_mul hne), by rw [ordDet_inv, hj]⟩, inv_inv g⟩
      · rfl
    · refine (((hsB x s (lt_of_lt_of_le hs (hSBx x hx))).comp_inv).comp_mul_left x).congr
        (Filter.Eventually.of_forall fun g => ?_)
      simp only [Φx]
      rw [inv_inv, _root_.mul_inv_rev, Units.val_mul, localMatrixFourier_inv_mul ψ (hR₀ x hx),
        Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
        detPow_mul, detPow_of_mem_integralGL (inv_mem (hR₀ x hx)), mul_one]

  have hsumFE := RatFE.sum (F := F) (γ := γ) R (fun x _ => hJR x)
  refine ⟨⟨SA, fun s hs => ?_⟩, ⟨SB, fun s hs => ?_⟩,
    hsumFE.congr ⟨SA, fun s hs => ?_⟩ ⟨SB, fun s hs => ?_⟩⟩
  · refine (hAdec s hs).1.congr (Filter.Eventually.of_forall fun g => ?_)
    simp only
    rw [hf g]
    ring
  · refine ((hBdec s hs).1.comp_inv).congr (Filter.Eventually.of_forall fun g => ?_)
    simp only
    rw [inv_inv, hf g⁻¹]
    ring
  · have e1 : zetaIntegral μ Φ (matrixCoeff π v ℓ) s = ∫ g : GL (Fin n) F,
        (Φ (g : Matrix (Fin n) (Fin n) F) * detPow g (s + ((n : ℂ) - 1) / 2)) *
          lam (parabolicInd F n β σ g φ) ∂μ := by
      rw [zetaIntegral]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      simp only
      rw [hf g]
      ring
    rw [e1, (hAdec s hs).2]
    refine Finset.sum_congr rfl fun x hx => ?_
    calc ∫ g : GL (Fin n) F, (Φ (g : Matrix (Fin n) (Fin n) F) *
          detPow g (s + ((n : ℂ) - 1) / 2)) * ℓx x ((φ : GL (Fin n) F → W) (x * g)) ∂μ
        = ∫ g : GL (Fin n) F, (fun g : GL (Fin n) F => Φx x (g : Matrix (Fin n) (Fin n) F) *
            detPow g (s + ((n : ℂ) - 1) / 2) * ℓx x ((φ : GL (Fin n) F → W) g)) (x * g) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          simp only [Φx]
          rw [Units.val_mul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mul, detPow_mul, detPow_of_mem_integralGL (hR₀ x hx), one_mul]
      _ = _ := integral_mul_left_eq_self (μ := μ) (fun g : GL (Fin n) F =>
          Φx x (g : Matrix (Fin n) (Fin n) F) * detPow g (s + ((n : ℂ) - 1) / 2) *
            ℓx x ((φ : GL (Fin n) F → W) g)) x
  · have e1 : zetaIntegral μ (localMatrixFourier ψ Φ) (fun g => matrixCoeff π v ℓ g⁻¹) (1 - s) =
        ∫ g : GL (Fin n) F, (fun g : GL (Fin n) F =>
          (localMatrixFourier ψ Φ ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
            detPow g⁻¹ (1 - s + ((n : ℂ) - 1) / 2)) * lam (parabolicInd F n β σ g φ)) g⁻¹ ∂μ := by
      rw [zetaIntegral]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      simp only [inv_inv]
      rw [hf g⁻¹]
      ring
    rw [e1, integral_inv_eq_self (fun g : GL (Fin n) F =>
      (localMatrixFourier ψ Φ ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
        detPow g⁻¹ (1 - s + ((n : ℂ) - 1) / 2)) * lam (parabolicInd F n β σ g φ)) μ,
      (hBdec s hs).2]
    refine Finset.sum_congr rfl fun x hx => ?_
    set Bx : GL (Fin n) F → ℂ := fun g => localMatrixFourier ψ (Φx x) (g : Matrix (Fin n) (Fin n) F) *
      detPow g (1 - s + ((n : ℂ) - 1) / 2) * ℓx x ((φ : GL (Fin n) F → W) g⁻¹) with hBx
    calc ∫ g : GL (Fin n) F,
          (localMatrixFourier ψ Φ ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
            detPow g⁻¹ (1 - s + ((n : ℂ) - 1) / 2)) * ℓx x ((φ : GL (Fin n) F → W) (x * g)) ∂μ
        = ∫ g : GL (Fin n) F, (fun g => Bx g⁻¹) (x * g) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          simp only [Bx, Φx]
          rw [inv_inv, _root_.mul_inv_rev, Units.val_mul, localMatrixFourier_inv_mul ψ (hR₀ x hx),
            Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
            detPow_mul, detPow_of_mem_integralGL (inv_mem (hR₀ x hx)), mul_one]
      _ = ∫ g : GL (Fin n) F, Bx g⁻¹ ∂μ :=
          integral_mul_left_eq_self (μ := μ) (fun g : GL (Fin n) F => Bx g⁻¹) x
      _ = ∫ g : GL (Fin n) F, Bx g ∂μ := integral_inv_eq_self Bx μ
end GroundTheory.Automorphic.GodementJacquet
