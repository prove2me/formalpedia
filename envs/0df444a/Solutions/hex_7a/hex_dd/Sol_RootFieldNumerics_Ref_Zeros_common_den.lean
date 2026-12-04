-- Prove2me | solution 1 for RootFieldNumerics.Ref.Zeros.common_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:33:55.836392+00:00
-- url     : https://prove2.me/submissions/52c1e070-264a-426d-b688-0417cfa05fc5

import Mathlib
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_54.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogRelationRatioReindex
import Definitions.hex_bf.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioDivisorSupportEq
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_24.hex_cd.Def_Development_WeilBound_CoreStatements_FlagImmersions_BirationalOfClosure
import Theorems.hex_61.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Giv_aeval_eq_zero_of_mem_mCoordIdeal
import Theorems.hex_b7.hex_b4.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_mul__65f46f5d130b
import Theorems.hex_5c.hex_47.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_prod__0b883b4f4c43
import Theorems.hex_3a.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_mem_mCoordIdeal_of_aeval_eq_zero_ec494e73ff2d
import Theorems.hex_6c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_mem_mCoordIdeal_of_aeval_eq_zero_dc89286f7623
import Theorems.hex_b1.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_mul__e45397fb456c
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_07.hex_36.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul__08bacea3b256


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref RootFieldNumerics.Ref.Zeros
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
open GroundTheory.Heights₂.Heights.LowerBoundFree (mem_mCoordIdeal_of_aeval_eq_zero)
open GlobalTheory.CompanionTheory.Ar.Giv (aeval_eq_zero_of_mem_mCoordIdeal)
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)]
  [∀ k, Fintype (J k)]
namespace RootFieldNumerics.Ref.Zeros
theorem _root_.solution {Ω₀ : Type} [Field Ω₀] (y₀ : (Σ k, J₀ k) → Ω₀) (hB : Birational y₀) (b : ℕ → Ω₀) (n : ℕ) :
    ∃ (c : ℕ → MRing J₀) (a : K₀ → ℕ) (H : Ω₀), H ≠ 0 ∧ ∀ j ∈ Finset.range n,
      IsMultiHomog (c j) a ∧ aeval y₀ (c j) = b j * H := by
  classical
  choose d g h hg hh h0 he using fun j => hB (b j)
  refine ⟨fun j => g j * ∏ k ∈ (Finset.range n).erase j, h k, ∑ k ∈ Finset.range n, d k,
    ∏ k ∈ Finset.range n, aeval y₀ (h k), Finset.prod_ne_zero_iff.2 fun k _ => h0 k, fun j hj => ⟨?_, ?_⟩⟩
  · rw [← Finset.add_sum_erase _ _ hj]
    exact isMultiHomog_mul' (hg j) (isMultiHomog_prod' _ fun k _ => hh k)
  · rw [← Finset.mul_prod_erase _ _ hj, map_mul, map_prod, he, mul_assoc]
end RootFieldNumerics.Ref.Zeros
