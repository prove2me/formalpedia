-- Prove2me | solution 1 for GlobalTheory.GrassTop.basis_subset_succ_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:03:49.189501+00:00
-- url     : https://prove2.me/submissions/57be5e5e-7acb-4911-b69a-0747a08ea020

import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_16.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGrassmannianRelationIdealSupMonomialSpan
import Theorems.hex_35.hex_6d.Thm_GlobalTheory_GrassTop_wt_single
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_69.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_T0_WH_wt_single
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GrassTop
namespace GlobalTheory.GrassTop
theorem _root_.solution (p q : ℕ) : basis p (q + 1) ⊆ basis (p + 1) (q + 1) := by
  rintro f (⟨d, hd, rfl⟩ | rfl)
  · exact Or.inl ⟨d, lt_of_lt_of_le hd (Nat.mul_le_mul_right _ (Nat.le_succ p)), rfl⟩
  · refine Or.inl ⟨Finsupp.single (true, p) (q + 1), ?_, X_pow_eq_monomial⟩
    rw [wt_single]
    show p * (q + 1) < (p + 1) * (q + 1)
    nlinarith
end GlobalTheory.GrassTop
