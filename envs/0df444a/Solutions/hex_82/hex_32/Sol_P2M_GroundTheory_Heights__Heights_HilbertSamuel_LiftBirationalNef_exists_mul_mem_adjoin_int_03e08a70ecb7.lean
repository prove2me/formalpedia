-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_mul_mem_adjoin_int_03e08a70ecb7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:09.489415+00:00
-- url     : https://prove2.me/submissions/c458f897-3e05-4d55-95b1-7c274104f0b1

import Mathlib
import Definitions.hex_fb.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalNef
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
theorem _root_.solution {T : Set Ω} {x : Ω} (hx : x ∈ Algebra.adjoin ℚ T) :
    ∃ m : ℕ, 0 < m ∧ (m : Ω) * x ∈ Algebra.adjoin ℤ T := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_pos, by rw [Nat.cast_one, one_mul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have hq : (q.den : Ω) * algebraMap ℚ Ω q = (q.num : Ω) := by
      rw [← map_natCast (algebraMap ℚ Ω), ← map_mul, mul_comm, Rat.mul_den_eq_num, map_intCast]
    rw [hq]
    exact Subalgebra.intCast_mem _ _
  | add a b _ _ ha hb =>
    obtain ⟨m1, hm1, h1⟩ := ha
    obtain ⟨m2, hm2, h2⟩ := hb
    refine ⟨m1 * m2, Nat.mul_pos hm1 hm2, ?_⟩
    have he : ((m1 * m2 : ℕ) : Ω) * (a + b) = (m2 : Ω) * ((m1 : Ω) * a) + (m1 : Ω) * ((m2 : Ω) * b) := by
      push_cast; ring
    rw [he]
    exact add_mem (mul_mem (Subalgebra.natCast_mem _ _) h1) (mul_mem (Subalgebra.natCast_mem _ _) h2)
  | mul a b _ _ ha hb =>
    obtain ⟨m1, hm1, h1⟩ := ha
    obtain ⟨m2, hm2, h2⟩ := hb
    refine ⟨m1 * m2, Nat.mul_pos hm1 hm2, ?_⟩
    have he : ((m1 * m2 : ℕ) : Ω) * (a * b) = ((m1 : Ω) * a) * ((m2 : Ω) * b) := by push_cast; ring
    rw [he]
    exact mul_mem h1 h2
end GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
