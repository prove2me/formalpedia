-- Prove2me | solution 1 for GlobalTheory.NL.IoXQ.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:44:36.808352+00:00
-- url     : https://prove2.me/submissions/f2adbfe7-fc85-44c5-8e09-f6e41a24cf8e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Theorems.hex_0b.hex_81.Thm_P2M_GlobalTheory_NL_IoXQ_isUnit__A_pow_0697c4c04723
import Theorems.hex_90.hex_53.Thm_GlobalTheory_NL_IoXQ_isUnit_X
import Theorems.hex_70.hex_6e.Thm_GlobalTheory_NL_IoXQ_isUnit_Q
import Theorems.hex_a7.hex_e5.Thm_GlobalTheory_NL_IoXQ_io_X
import Theorems.hex_99.hex_e4.Thm_GlobalTheory_NL_IoXQ_io_Q
import Theorems.hex_d7.hex_27.Thm_P2M_GlobalTheory_NL_IoXQ_incl_io___127782110de0
import Theorems.hex_31.hex_ba.Thm_GlobalTheory_NL_IoXQ_ioE_inj_inter
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IoXQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL PowerSeries
namespace GlobalTheory.NL.IoXQ
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; E.io W.X = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (D.locA l).π₁ ∧ E.io W.Q = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (D.locA l).ξ ∧ Function.Injective (inclR LL) ∧ Function.Injective E.ioE ∧ (∀ a, inclR LL (E.io (W.φA a)) = φRW LL (inclR LL (E.io a))) ∧ (∀ x : W.EE, (∃ y, inclR LL y = E.ioE x) → ∃ a : AA K LL, algebraMap _ W.EE a = x) ∧ ∀ j : ℕ, IsUnit (algebraMap (AA K LL) W.EE ((W.φA ^ j) W.X)) ∧ IsUnit (algebraMap (AA K LL) W.EE ((W.φA ^ j) W.Q)) := by
  intro D HW F l _ K s LL h W E
  have hs : W.s = s := (HW l).W_s K s LL h
  exact ⟨io_X E hs, io_Q E hs, (GlobalTheory.HWL.TensorWitt.main l LL).2.2.1, (ioE_inj_inter E).1, incl_io_φ E,
    (ioE_inj_inter E).2, fun j => ⟨isUnit_φA_pow W (isUnit_X W) j, isUnit_φA_pow W (isUnit_Q W) j⟩⟩
end GlobalTheory.NL.IoXQ
