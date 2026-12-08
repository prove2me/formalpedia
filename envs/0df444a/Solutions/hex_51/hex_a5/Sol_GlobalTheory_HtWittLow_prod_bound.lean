-- Prove2me | solution 1 for GlobalTheory.HtWittLow.prod_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:03:08.503723+00:00
-- url     : https://prove2.me/submissions/5b77f175-0d50-4025-ba93-e0b3b8cece1c

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo
import Theorems.hex_47.hex_ad.Thm_CompanionTheory_D_gk_RF_Covers_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_b4.hex_44.Thm_PIW_AdelClassFin_FinCl_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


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
namespace GlobalTheory.HtWittLow
theorem _root_.solution {α β : Type} [Fintype α] (n : ℕ) {y c h x : α → ℝ≥0} {y' K h' x' : β → ℝ≥0}
    (h1 : ∀ w, y w ≤ c w * h w ^ n * x w) (h2 : ∀ v, y' v ≤ K v ^ n * h' v ^ n * x' v)
    (hK : ∀ᶠ v in Filter.cofinite, K v = 1) (hh : (Function.mulSupport h').Finite)
    (hy : ∀ᶠ v in Filter.cofinite, y' v = 1) (hx : ∀ᶠ v in Filter.cofinite, x' v ≤ 1) :
    (∏ w, y w) * ∏ᶠ v, y' v ≤
      ((∏ w, c w) * ∏ᶠ v, K v ^ n) * ((∏ w, h w) * ∏ᶠ v, h' v) ^ n * ((∏ w, x w) * ∏ᶠ v, x' v) := by
  have fs : ∀ {f : β → ℝ≥0}, (∀ᶠ v in Filter.cofinite, f v = 1) → (Function.mulSupport f).Finite :=
    fun h => Filter.eventually_cofinite.1 h
  have h5 : ∀ᶠ v in Filter.cofinite, h' v = 1 := Filter.eventually_cofinite.2 hh
  have h6 : ∀ᶠ v in Filter.cofinite, x' v = 1 := by
    filter_upwards [hK, hy, h5, hx] with v a1 a2 a3 a4
    have := h2 v
    rw [a1, a2, a3, one_pow, one_mul, one_mul] at this
    exact le_antisymm a4 this
  have hK' : ∀ᶠ v in Filter.cofinite, K v ^ n = 1 := hK.mono fun v hv => by rw [hv, one_pow]
  have h5' : ∀ᶠ v in Filter.cofinite, h' v ^ n = 1 := h5.mono fun v hv => by rw [hv, one_pow]
  have h7 : ∏ᶠ v, y' v ≤ (∏ᶠ v, K v ^ n) * (∏ᶠ v, h' v) ^ n * ∏ᶠ v, x' v := by
    rw [finprod_pow hh, ← finprod_mul_distrib (fs hK') (fs h5'),
      ← finprod_mul_distrib (fs ((hK'.and h5').mono fun v hv => by rw [hv.1, hv.2, one_mul])) (fs h6)]
    exact finprod_le_finprod' (fs hy) (fs (((hK'.and h5').and h6).mono fun v hv => by
      rw [hv.1.1, hv.1.2, hv.2, one_mul, one_mul])) h2
  have h8 : ∏ w, y w ≤ (∏ w, c w) * (∏ w, h w) ^ n * ∏ w, x w := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun w _ => h1 w
  refine (mul_le_mul' h8 h7).trans_eq ?_
  ring
end GlobalTheory.HtWittLow
