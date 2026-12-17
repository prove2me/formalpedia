-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClosLoc.exists_localRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:43:39.038614+00:00
-- url     : https://prove2.me/submissions/5e425f88-313b-440e-b15d-00f8615aaf08

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_86.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemPtsOverOfMemMcPts
import Definitions.hex_e6.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneMemChartLatNm
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringCoordRatioValue
import Theorems.hex_0d.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_ClosLoc_ratio_hasVal
import Theorems.hex_8a.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_ClosLoc_nat_hasVal
import Theorems.hex_fb.hex_96.Thm_CoverDenseAlt_PtExt_valRing
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9d.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Ht_Diag_hasVal_unique
import Theorems.hex_dd.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_hasVal_unique
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_2f.hex_34.Thm_GlobalTheory_ProjVar_Var_hasVal_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClosLoc
open GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
namespace GlobalTheory.CompanionTheory.Ar.ClosLoc
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] (y : (Σ k, J k) → Ω) (L : Type) [Field L] (z : (Σ k, J k) → L), z ∈ Small.ptsOver L (mCoordIdeal y) → ∃ (A : Subring Ω) (_ : IsLocalRing A), (∀ (k : K) (a b : J k), z ⟨k, b⟩ ≠ 0 → y ⟨k, b⟩ ≠ 0 ∧ y ⟨k, a⟩ / y ⟨k, b⟩ ∈ A) ∧ (∀ n : ℕ, (n : L) ≠ 0 → (n : Ω) ≠ 0 ∧ (n : Ω)⁻¹ ∈ A) ∧ ∀ s ∈ A, s⁻¹ ∈ A → s ≠ 0 → ∃ w : L, w ≠ 0 ∧ Small.HasVal y (0 : K → ℤ) s z w := by
  intro K _ J _ Ω _ y L _ z hz
  refine ⟨valRing y z, RingHom.domain_isLocalRing (evVal hz), fun k a b hb => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := ratio_hasVal hz k a b hb
    exact ⟨h1, _, h2⟩
  · obtain ⟨h1, h2⟩ := nat_hasVal hz n hn
    exact ⟨h1, _, h2⟩
  · rintro s ⟨w, hw⟩ ⟨w', hw'⟩ hs
    refine ⟨w, ?_, hw⟩
    rintro rfl
    have h1 := hasVal_mul hw hw'
    rw [mul_inv_cancel₀ hs, zero_mul] at h1
    exact zero_ne_one (GlobalTheory.CompanionTheory.Ar.Ht.Diag.hasVal_unique hz h1 hasVal_one)
end GlobalTheory.CompanionTheory.Ar.ClosLoc
