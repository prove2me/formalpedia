-- Prove2me | solution 1 for CVQKD.Discrete.branch_roots
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:42.805002+00:00
-- url     : https://prove2.me/submissions/dc9657c9-8cdb-4cc0-8d01-3f8db7f22c47

import Definitions.hex_f9.hex_9a.Def_CVQKD_Discrete_Recovery_BranchForm
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Theorems.hex_a3.hex_97.Thm_CVQKD_Discrete_exists_branch_root

noncomputable section

/-! The fixed photon compression and actual physical recovery. A finite
direct sum of Hilbert-space row norms represents the branch probabilities.
Branch outputs themselves are trace-class operators on the original Eve. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution InnerProductSpace
variable {H J E : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive)
    (ht : ∀ T, trace (Φ T) = trace T) :
    ∃ R : J → H →L[ℂ] H, (∀ j z, ‖R j z‖ ^ 2 = (trace (branchState Φ j z)).re) ∧
      (∀ z, ∑ j, ‖R j z‖ ^ 2 = ‖z‖ ^ 2) := by
  have hn (j : J) (z : H) : 0 ≤ (trace (branchState Φ j z)).re := by
    rw [trace_positive _ (branchState_positive Φ hp j z), Complex.ofReal_re]
    exact ENNReal.toReal_nonneg
  have ex (j : J) : ∃ R : H →L[ℂ] H, ∀ z, ‖R z‖ ^ 2 = (trace (branchState Φ j z)).re := by
    let φ := trace.comp ((crossMap (coord j) (coord j)).comp Φ)
    refine exists_branch_root φ (fun z => ?_) (hn j) (fun z => ?_)
    · change (trace (branchState Φ j z)).im = 0
      rw [trace_positive _ (branchState_positive Φ hp j z), Complex.ofReal_im]
    · exact (Finset.single_le_sum (f := fun k => (trace (branchState Φ k z)).re)
        (fun i _ => hn i z) (Finset.mem_univ j)).trans_eq (branchState_sum Φ ht z)
  choose R hR using ex
  exact ⟨R, hR, fun z => by simp_rw [hR]; exact branchState_sum Φ ht z⟩
