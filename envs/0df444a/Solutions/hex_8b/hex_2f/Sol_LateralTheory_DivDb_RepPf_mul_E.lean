-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.mul_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:55:44.763752+00:00
-- url     : https://prove2.me/submissions/c51cbeff-d17d-401b-8fca-251d0f904095

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
import Theorems.hex_a0.hex_6b.Thm_LateralTheory_DivDb_RepPf_coef_zero
import Theorems.hex_98.hex_cd.Thm_LateralTheory_DivDb_RepPf_coef_spec
import Theorems.hex_0f.hex_27.Thm_LateralTheory_DivDb_RepPf_E_left
import Theorems.hex_de.hex_f1.Thm_LateralTheory_DivDb_RepPf_bb_ne
import Theorems.hex_bc.hex_08.Thm_LateralTheory_DivDb_RepPf_bb_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}
namespace LateralTheory.DivDb.RepPf
theorem _root_.solution {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) {a : Mat C N}
    (ha : a ∈ R) (j : Fin n) : a * E j (bb E j) = ∑ i, coef p E a i j • E i (bb E i) := by
  have h1 : a * E j (bb E j) = ∑ i, (p i * a * p j) * E j (bb E j) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hp.1.complete, one_mul, mul_assoc,
      E_left hp hM]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coef_spec hM ha, smul_mul_assoc]
  by_cases hij : E i j = 0
  · simp [hij, coef_zero p E hij]
  rw [(hM.2.2.2.2.1 i j (bb E j) hij (bb_ne hp hM j)).1, bb_congr hp hM hij]
end LateralTheory.DivDb.RepPf
