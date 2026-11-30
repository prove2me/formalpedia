-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.UpperTriangularReduction.tendsto_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:47:12.920134+00:00
-- url     : https://prove2.me/submissions/6a6b56dc-de14-4614-9394-85d7dd587c29

import Mathlib
import Definitions.hex_fb.hex_50.Def_Formalism_SharpRestriction_GlobalSchurBounds_ConclusionR7abs
import Definitions.hex_b5.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_BranchingInterlacingPairs
import Definitions.hex_e3.hex_8e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PairwiseIndependenceComplementHolds
import Theorems.hex_11.hex_4d.Thm_Formalism_MainNotions_UnusedSlot33_UpperTriangularReduction_red_pow
import Theorems.hex_3e.hex_4d.Thm_Formalism_MainNotions_UnusedSlot33_UpperTriangularReduction_lift_one
import Theorems.hex_22.hex_3d.Thm_Formalism_MainNotions_UnusedSlot33_UpperTriangularReduction_pow_one_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.MainNotions.UnusedSlot33.UpperTriangularReduction
open Matrix Filter Topology Polynomial
variable (g k : ℕ) [Fact g.Prime]
namespace Formalism.MainNotions.UnusedSlot33.UpperTriangularReduction
theorem _root_.solution (A : Matrix (Fin k) (Fin k) ℤ_[g])
    (hA : UT (A.map (PadicInt.toZMod (p := g)))) :
    Tendsto (fun m => A ^ g ^ m) atTop (𝓝 1) := by
  obtain ⟨Y, hY⟩ := lift_one g k (A ^ g ^ k) (by rw [Matrix.map_pow]; exact red_pow g k hA)
  rw [← tendsto_add_atTop_iff_nat k]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg1 : (1 : ℝ) < g := by exact_mod_cast (Fact.out : g.Prime).one_lt
  have hlim : Tendsto (fun b : ℕ => ((g : ℝ)⁻¹) ^ (b + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hg1)).comp
      (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun b => ?_) hlim
  obtain ⟨Z, hZ⟩ := pow_one_add g k Y b
  have e : A ^ g ^ (b + k) = 1 + (g ^ (b + 1)) • Z := by
    rw [pow_add, mul_comm, pow_mul, hY, hZ]
  rw [e, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul, norm_mul]
  push_cast
  rw [norm_pow, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
end Formalism.MainNotions.UnusedSlot33.UpperTriangularReduction
