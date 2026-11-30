-- Prove2me | solution 1 for GlobalTheory.FixBound.E_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:19:25.321968+00:00
-- url     : https://prove2.me/submissions/b95be5c0-c1e6-4f13-ab8f-1263fef084b3

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Theorems.hex_e9.hex_0a.Thm_GlobalTheory_FixBound_enorm_le_of
import Theorems.hex_ed.hex_33.Thm_GlobalTheory_FixBound_norm_mulMap_le_one
import Theorems.hex_71.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Obar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FixBound
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.FixBound
theorem _root_.solution (G : HTGroup p) {k : Gr G 1} (hk : k ∈ KHT p G.m G.n 1 G.Fw) :
    E G k ≤ ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 1 + ∑ _w : Fin G.m, (G.n : ℝ) * G.n * 1 := by
  rw [KHT, Subgroup.mem_prod] at hk
  obtain ⟨h1, h2⟩ := hk
  refine add_le_add ?_ (Finset.sum_le_sum fun w _ => ?_)
  · refine enorm_le_of _ _ fun i j => ?_
    obtain ⟨x, hx⟩ := h1
    rw [← hx]
    exact mem_Obar_iff.1 (((x : Matrix (Fin 1) (Fin 1) (GlobalTheory.LKLoc.intR p (Q0 p) 1)) i j).2)
  · refine enorm_le_of _ _ fun i j => ?_
    obtain ⟨x, hx⟩ := (Subgroup.mem_pi _).1 h2 w (Set.mem_univ w)
    rw [← hx]
    exact norm_mulMap_le_one _ (((x : Matrix (Fin G.n) (Fin G.n) (intKQ p (G.Fw w) 1)) i j).2)
end GlobalTheory.FixBound
