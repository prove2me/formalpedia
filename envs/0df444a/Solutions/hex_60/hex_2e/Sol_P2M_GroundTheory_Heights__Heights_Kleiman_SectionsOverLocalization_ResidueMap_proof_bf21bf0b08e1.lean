-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueMap_proof_bf21bf0b08e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:43:50.349254+00:00
-- url     : https://prove2.me/submissions/0965d8e1-a252-4a0b-847d-934227ddb27b

import Mathlib
import Definitions.hex_9a.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTail
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_b0.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MConeMapOverOfIsMultiHomog
import Theorems.hex_72.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueMap_isMultiHomog_rename_10a3db47579e
import Theorems.hex_93.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueMap_aeval_rename_block_9d155f05a40e
import Theorems.hex_5e.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueMap_frac_spec_1d07803572a2
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_d9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_isMultiHomog_X_410350c0267f
import Theorems.hex_35.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomog_rename_fd9a6cb3fd55
import Theorems.hex_85.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_X
import Theorems.hex_39.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_add
import Theorems.hex_fc.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_mul
import Theorems.hex_c0.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (isMultiHomog_mul isMultiHomog_add isMultiHomog_X isMultiHomog_one)
open ResidueMap
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ResidueMap
theorem _root_.solution : ResidueMap.Statement := by
  intro F _ K _ ι _ Ω _ _ y K' _ _ y' hle
  classical
  refine ⟨locR hle, sigma hle, ?_, ?_, ?_⟩
  · intro f g n hf hg hg'
    exact frac_spec hle hf hg hg' _ rfl
  · intro k f g m hf hg hg'
    have hg'' : aeval y' (rename (fun i : ι k => (⟨k, i⟩ : Σ k, ι k)) g) ≠ 0 := by
      rwa [aeval_rename_block]
    obtain ⟨h, hσ⟩ := frac_spec hle (isMultiHomog_rename k hf) (isMultiHomog_rename k hg) hg''
      (aeval (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k) f / aeval (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k) g)
      (by rw [aeval_rename_block, aeval_rename_block])
    refine ⟨h, ?_⟩
    rw [hσ, aeval_rename_block, aeval_rename_block]
  · intro d hd z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨k, i⟩, rfl⟩ := hx
      obtain ⟨h, hσ⟩ := frac_spec hle (isMultiHomog_X (F := F) k i) (isMultiHomog_X (F := F) k (d k))
        (by rw [aeval_X]; exact hd k) _ (by rw [aeval_X, aeval_X])
      refine ⟨h, ?_⟩
      rw [hσ, aeval_X, aeval_X]
      exact Algebra.subset_adjoin ⟨⟨k, i⟩, rfl⟩
    | algebraMap r =>
      refine ⟨Subalgebra.algebraMap_mem _ r, ?_⟩
      show sigma hle (algebraMap F (locR hle) r) ∈ _
      rw [AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ r
    | add x x' _ _ ih ih' =>
      obtain ⟨h, hσ⟩ := ih
      obtain ⟨h', hσ'⟩ := ih'
      refine ⟨add_mem h h', ?_⟩
      rw [show (⟨x + x', add_mem h h'⟩ : locR hle) = ⟨x, h⟩ + ⟨x', h'⟩ from rfl, map_add]
      exact add_mem hσ hσ'
    | mul x x' _ _ ih ih' =>
      obtain ⟨h, hσ⟩ := ih
      obtain ⟨h', hσ'⟩ := ih'
      refine ⟨mul_mem h h', ?_⟩
      rw [show (⟨x * x', mul_mem h h'⟩ : locR hle) = ⟨x, h⟩ * ⟨x', h'⟩ from rfl, map_mul]
      exact mul_mem hσ hσ'
end ResidueMap
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
