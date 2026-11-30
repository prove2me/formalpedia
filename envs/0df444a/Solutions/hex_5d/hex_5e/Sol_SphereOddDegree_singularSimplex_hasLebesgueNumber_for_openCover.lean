-- Prove2me | solution 1 for SphereOddDegree.singularSimplex_hasLebesgueNumber_for_openCover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:34:32.287743+00:00
-- url     : https://prove2.me/submissions/55389f16-6732-444c-9012-3de2a909ff09

import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Mathlib
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id



set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open scoped Topology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    {X : TopCat.{0}} (𝒰 : OpenCoverData X) {n : ℕ}
    (σ : singularSimplices X n) :
    ∃ eps : ℝ, 0 < eps ∧
      ∀ A : Set (Delta n), Metric.diam A < eps →
        ∃ U ∈ 𝒰.sets, (mvSimplexMap σ) '' A ⊆ U := by
  -- Apply the Lebesgue number lemma to the compact space `Delta n` and the open cover `𝒰`.
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ x : Delta n, ∃ U ∈ 𝒰.sets, Metric.ball x δ ⊆ (mvSimplexMap σ) ⁻¹' U := by
    have h_lebesgue : ∀ {s : Set (Delta n)}, IsCompact s → (∀ U ∈ 𝒰.sets, IsOpen ((mvSimplexMap σ) ⁻¹' U)) → s ⊆ ⋃ U ∈ 𝒰.sets, (mvSimplexMap σ) ⁻¹' U → ∃ δ > 0, ∀ x ∈ s, ∃ U ∈ 𝒰.sets, Metric.ball x δ ⊆ (mvSimplexMap σ) ⁻¹' U := by
      intros s hs h_open h_cover;
      have := @lebesgue_number_lemma_of_metric;
      convert this hs ( fun i : { U : Set X // U ∈ 𝒰.sets } => h_open _ i.2 ) _;
      · exact ⟨ fun ⟨ U, hU₁, hU₂ ⟩ => ⟨ ⟨ U, hU₁ ⟩, hU₂ ⟩, fun ⟨ ⟨ U, hU₁ ⟩, hU₂ ⟩ => ⟨ U, hU₁, hU₂ ⟩ ⟩;
      · exact fun x hx => by rcases Set.mem_iUnion₂.mp ( h_cover hx ) with ⟨ U, hU, hxU ⟩ ; exact Set.mem_iUnion.mpr ⟨ ⟨ U, hU ⟩, hxU ⟩ ;
    convert h_lebesgue isCompact_univ _ _;
    · aesop;
    · exact fun U hU => IsOpen.preimage ( mvSimplexMap σ |>.continuous ) ( 𝒰.isOpen_mem U hU );
    · exact fun x _ => by rcases 𝒰.covers ( mvSimplexMap σ x ) with ⟨ U, hU₁, hU₂ ⟩ ; exact Set.mem_iUnion₂.mpr ⟨ U, hU₁, hU₂ ⟩ ;
  refine' ⟨ δ, hδ_pos, fun A hA => _ ⟩;
  by_cases hA_empty : A.Nonempty;
  · obtain ⟨ x, hx ⟩ := hA_empty;
    obtain ⟨ U, hU₁, hU₂ ⟩ := hδ x;
    refine' ⟨ U, hU₁, Set.image_subset_iff.mpr fun y hy => hU₂ <| Metric.mem_ball.mpr <| lt_of_le_of_lt ( Metric.dist_le_diam_of_mem ( show Bornology.IsBounded A from _ ) hy hx ) hA ⟩;
    exact isCompact_univ.isBounded.subset ( Set.subset_univ _ );
  · simp_all +decide [ Set.not_nonempty_iff_eq_empty.mp hA_empty ];
    exact Exists.elim ( hδ _ ( Classical.choose_spec ( show ∃ x : Fin ( n + 1 ) → ℝ, x ∈ Delta n from by
                                                        exact ⟨ fun _ => 1 / ( n + 1 ), fun _ => by positivity, by norm_num [ Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀, Nat.cast_add_one_ne_zero ] ⟩ ) ) ) fun U hU => ⟨ U, hU.1 ⟩
end SphereOddDegree
