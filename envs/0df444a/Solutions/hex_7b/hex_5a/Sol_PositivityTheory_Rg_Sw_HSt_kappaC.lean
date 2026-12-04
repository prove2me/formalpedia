-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.kappaC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T05:32:10.374212+00:00
-- url     : https://prove2.me/submissions/5ede7ee0-3470-4b8b-a7e4-57b4e2308df6

import Mathlib
import Definitions.hex_05.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FderivDeterminantPowerColumnNeg
import Definitions.hex_cc.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyG
import Definitions.hex_e0.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyEq
import Definitions.hex_be.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CapelliDeterminantRisingFactorial
import Theorems.hex_6c.hex_28.Thm_PositivityTheory_Rg_Sw_HSt_CKC_term_pc
import Theorems.hex_df.hex_38.Thm_PositivityTheory_Rg_Sw_HSt_CKC_iterated_derivative_corner_case
import Theorems.hex_7d.hex_26.Thm_PositivityTheory_Rg_Sw_HSt_CKC_iterated_derivative_column_case
import Theorems.hex_3c.hex_0b.Thm_PositivityTheory_Rg_Sw_LVs_CK_detD_fin
import Theorems.hex_f1.hex_90.Thm_PositivityTheory_Rg_Sw_HSt_CKC_analyticAt_determinant_power_zero
open PositivityTheory.Rg.Sw.HSt.CKC
open PositivityTheory.Rg.Sw.LVs.CK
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw.LVs
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution : KappaC := by
  intro N t
  have rec_stepc : ∀ (s : ℂ) (N : ℕ), detD (Hc (N + 1) s) = (s + N) * detD (Hc N s) := by
    intro s N
    have h0 : ∀ e : Equiv.Perm (Fin N),
        iteratedFDeriv ℂ (N + 1) (Hc (N + 1) s) 0
          (fun k => Matrix.single k (Equiv.Perm.decomposeFin.symm (0, e) k) 1) =
        s * iteratedFDeriv ℂ N (Hc N s) 0 (fun k => Matrix.single k (e k) 1) := by
      intro e
      rw [term_pc]
      simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
      exact iterated_derivative_corner_case s e
    have h1 : ∀ (N : ℕ) (c : Fin N) (e : Equiv.Perm (Fin N)),
        iteratedFDeriv ℂ (N + 1) (Hc (N + 1) s) 0
          (fun k => Matrix.single k (Equiv.Perm.decomposeFin.symm (c.succ, e) k) 1) =
        -iteratedFDeriv ℂ N (Hc N s) 0 (fun k => Matrix.single k (e k) 1) := by
      intro N
      cases N with
      | zero => intro c e; exact c.elim0
      | succ M => intro c e; rw [term_pc]; exact iterated_derivative_column_case s M e c
    have h1N := h1 N
    rw [detD_fin (N + 1) _ (analyticAt_determinant_power_zero (N + 1) s),
      detD_fin N _ (analyticAt_determinant_power_zero N s),
      ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [Equiv.Perm.decomposeFin.symm_sign, h0, h1N, Fin.succ_ne_zero, if_true, if_false,
      Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
      one_mul, neg_one_mul, mul_neg, neg_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have capelli : ∀ (N : ℕ), detD (Hc N t) = ∏ i ∈ Finset.range N, (t + i) := by
    intro N
    induction N with
    | zero =>
      rw [detD_fin 0 _ (analyticAt_determinant_power_zero 0 t)]
      simp [Hc, iteratedFDeriv_zero_apply]
    | succ N ih =>
      rw [rec_stepc t N, ih, Finset.prod_range_succ]
      ring
  exact capelli N
