-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.zT_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:26:58.657479+00:00
-- url     : https://prove2.me/submissions/fd9984e9-218a-419d-b128-b258cf0ac5b8

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_d3.hex_63.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_decomp
import Theorems.hex_01.hex_77.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_E
import Theorems.hex_aa.hex_e0.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_E_zT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) {T : Finset (Fin n)} (hT : Closed E T)
    {a : Mat C N} (ha : a ∈ A) : zT p T * a = a * zT p T := by
  rw [decomp hp a]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := hE.2.2.2.2.2 a ha i j
  rw [hc, mul_smul_comm, smul_mul_assoc, zT_E hp hE, E_zT hp hE]
  by_cases hij : E i j = 0
  · simp [hij]
  · simp only [hT i j hij]
end LateralTheory.DivDb.UnitFactorizationTheorem
