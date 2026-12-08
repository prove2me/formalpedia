-- Prove2me | solution 1 for GlobalTheory.HtWittLow.size_det_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:32:23.161922+00:00
-- url     : https://prove2.me/submissions/12206638-2f3b-4d7a-9315-cc8dfc4fb18f

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo
import Theorems.hex_05.hex_0e.Thm_GlobalTheory_HtWittLow_size_prod_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtWittLow
open Matrix
open scoped NNReal
variable {R : Type} [CommRing R]
variable (N : R → ℝ≥0) (κ : ℕ → ℝ≥0) (hmul : ∀ x y, N (x * y) ≤ N x * N y) (hone : N 1 ≤ 1) (hneg : ∀ x, N (-x) = N x)
  (hsum : ∀ (ι : Type) [Fintype ι] (f : ι → R) (c : ℝ≥0), (∀ i, N (f i) ≤ c) → N (∑ i, f i) ≤ κ (Fintype.card ι) * c)
include hmul hone hneg hsum
namespace GlobalTheory.HtWittLow
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (c : ι → ℝ≥0) (h : ∀ i j, N (M i j) ≤ c j) :
    N M.det ≤ κ (Fintype.card (Equiv.Perm ι)) * ∏ j, c j := by
  rw [Matrix.det_apply]
  refine hsum _ _ _ fun σ => ?_
  have h1 : N (∏ i, M (σ i) i) ≤ ∏ j, c j :=
    (size_prod_le N hmul hone _ _).trans (Finset.prod_le_prod' fun j _ => h _ j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
  · rwa [e, one_smul]
  · rwa [e, Units.neg_smul, one_smul, hneg]
end GlobalTheory.HtWittLow
