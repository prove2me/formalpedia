-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.raising_symMap_eq_one_level_down
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:31:04.734177+00:00
-- url     : https://prove2.me/submissions/20ab9237-252d-48e0-ba03-519a5cae58de

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_5e.hex_09.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_firstPositionRemainder_eq
import Theorems.hex_e3.hex_dc.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_tailRemainder
import Theorems.hex_cf.hex_ab.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_symMap_succ_eq
import Theorems.hex_c2.hex_6f.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_succ_eq_sum_contract
import Theorems.hex_1a.hex_17.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_zero_eq_default
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
theorem pair_sum_split_aux {X : Type*} [AddCommMonoid X] {n : ℕ} (F : Fin (n + 2) → Fin (n + 2) → X) :
    ∑ j, ∑ l ∈ Finset.univ.filter (j < ·), F j l =
      ∑ t : Fin (n + 1), F 0 t.succ + ∑ j : Fin (n + 1), ∑ l ∈ Finset.univ.filter (j < ·), F j.succ l.succ := by
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Finset.sum_filter, Fin.sum_univ_succ]; simp [Fin.succ_pos]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
    simp [Fin.succ_lt_succ_iff]
theorem solution : ∀ (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)),
    S.e v0 (S.mu (n + 1) z) = S.mu n (raisingRemainder S n v0 z) := by
  intro n
  induction n with
  | zero =>
    intro v0 z
    rw [raising_symMap_succ_eq, ← symMap_firstPositionRemainder_eq]
    have h0 : ∀ v, S.e v0 (S.mu 0 (contr k 0 v z)) = 0 := by
      intro v; rw [symMap_zero_eq_default]; exact S.kill _ _ _ (Submodule.coe_mem _)
    simp only [h0, map_zero, Finset.sum_const_zero, zero_add]
    congr 1
    simp [raisingRemainder, firstPositionRemainder, Finset.sum_filter]
  | succ n ih =>
    intro v0 z
    rw [raising_symMap_succ_eq]
    simp only [ih, ← contract_zero_tailRemainder]
    rw [← symMap_succ_eq_sum_contract, ← symMap_firstPositionRemainder_eq, ← map_add]
    congr 1
    rw [raisingRemainder, pair_sum_split_aux, Fin.sum_univ_succ (n := n + 1), firstPositionRemainder,
      tailRemainder]
    abel

