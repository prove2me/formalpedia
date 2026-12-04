-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolySes.sh_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:05:04.047262+00:00
-- url     : https://prove2.me/submissions/da851d5b-8a69-4ee0-9cfa-dc8bb66f6796

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Theorems.hex_de.hex_2b.Thm_GlobalTheory_CompanionTheory_PolySes_sh_single_zero
import Theorems.hex_70.hex_98.Thm_GlobalTheory_CompanionTheory_PolySes_sh_single_succ
import Theorems.hex_02.hex_d3.Thm_GlobalTheory_CompanionTheory_PolySes_tr_single
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
namespace GlobalTheory.CompanionTheory.PolySes
theorem _root_.solution {T T' : C} (φ : T ⟶ T') (t : Φ.A.obj T') (c : ℕ →₀ Φ.A.obj T) :
    sh (tr φ t c) = tr φ t (sh c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single n y =>
    cases n with
    | zero =>
      rw [sh_single_zero, tr_single, map_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      exact sh_single_zero _
    | succ n =>
      rw [sh_single_succ, tr_single, tr_single, map_sum, Finset.Nat.sum_antidiagonal_succ, sh_single_zero, zero_add]
      exact Finset.sum_congr rfl fun p _ => sh_single_succ _ _
end GlobalTheory.CompanionTheory.PolySes
