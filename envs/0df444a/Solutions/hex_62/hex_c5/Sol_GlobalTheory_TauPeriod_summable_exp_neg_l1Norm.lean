-- Prove2me | solution 1 for GlobalTheory.TauPeriod.summable_exp_neg_l1Norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:13.422529+00:00
-- url     : https://prove2.me/submissions/33040450-b65b-4621-a992-70a7343a89b4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod
namespace GlobalTheory.TauPeriod
theorem _root_.solution {g : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun n : Fin g → ℤ => Real.exp (-c * l1 n) := by
  classical
  have h0 : Summable fun n : ℕ => Real.exp (-c * n) := by
    have := summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.2 (by linarith))
    refine this.congr fun n => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h1 : Summable fun n : ℤ => Real.exp (-c * |(n : ℝ)|) :=
    Summable.of_nat_of_neg (by simpa using h0) (by simpa using h0)
  refine summable_of_sum_le (c := ∏ _i : Fin g, ∑' n : ℤ, Real.exp (-c * |(n : ℝ)|))
    (fun _ => (Real.exp_pos _).le) fun S => ?_
  calc ∑ m ∈ S, Real.exp (-c * l1 m)
      ≤ ∑ m ∈ Fintype.piFinset (fun i => S.image fun m : Fin g → ℤ => m i),
          Real.exp (-c * l1 m) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hm)
          fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ i, ∑ n ∈ S.image (fun m : Fin g → ℤ => m i), Real.exp (-c * |((n : ℤ) : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Real.exp_sum, l1, Finset.mul_sum]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        fun _ _ => h1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
end GlobalTheory.TauPeriod
