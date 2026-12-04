-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CKC.rec_stepc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:27:06.901857+00:00
-- url     : https://prove2.me/submissions/3f22b337-4300-4449-bb21-ed267dbb018d

import Mathlib
import Definitions.hex_05.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FderivDeterminantPowerColumnNeg
import Definitions.hex_cc.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyG
import Definitions.hex_e0.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyEq
import Definitions.hex_be.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CapelliDeterminantRisingFactorial
import Theorems.hex_6c.hex_28.Thm_PositivityTheory_Rg_Sw_HSt_CKC_term_pc
import Theorems.hex_df.hex_38.Thm_PositivityTheory_Rg_Sw_HSt_CKC_iterated_derivative_corner_case
import Theorems.hex_7d.hex_26.Thm_PositivityTheory_Rg_Sw_HSt_CKC_iterated_derivative_column_case
import Theorems.hex_f1.hex_90.Thm_PositivityTheory_Rg_Sw_HSt_CKC_analyticAt_determinant_power_zero
import Theorems.hex_3c.hex_0b.Thm_PositivityTheory_Rg_Sw_LVs_CK_detD_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CKC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.CK
theorem solution (t : ℂ) (N : ℕ) : detD (Hc (N + 1) t) = (t + N) * detD (Hc N t) := by
  have h0 : ∀ e : Equiv.Perm (Fin N),
      iteratedFDeriv ℂ (N + 1) (Hc (N + 1) t) 0
        (fun k => Matrix.single k (Equiv.Perm.decomposeFin.symm (0, e) k) 1) =
      t * iteratedFDeriv ℂ N (Hc N t) 0 (fun k => Matrix.single k (e k) 1) := by
    intro e
    rw [term_pc]
    simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
    exact iterated_derivative_corner_case t e
  have h1 : ∀ (N : ℕ) (c : Fin N) (e : Equiv.Perm (Fin N)),
      iteratedFDeriv ℂ (N + 1) (Hc (N + 1) t) 0
        (fun k => Matrix.single k (Equiv.Perm.decomposeFin.symm (c.succ, e) k) 1) =
      -iteratedFDeriv ℂ N (Hc N t) 0 (fun k => Matrix.single k (e k) 1) := by
    intro N
    cases N with
    | zero => intro c e; exact c.elim0
    | succ M => intro c e; rw [term_pc]; exact iterated_derivative_column_case t M e c
  have h1N := h1 N
  rw [detD_fin (N + 1) _ (analyticAt_determinant_power_zero (N + 1) t),
    detD_fin N _ (analyticAt_determinant_power_zero N t),
    ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Equiv.Perm.decomposeFin.symm_sign, h0, h1N, Fin.succ_ne_zero, if_true, if_false,
    Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
    one_mul, neg_one_mul, mul_neg, neg_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

