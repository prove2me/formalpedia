-- Prove2me | solution 1 for GlobalTheory.TorCls.OpenP.exists_pow_mul_entries_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:36:18.117382+00:00
-- url     : https://prove2.me/submissions/d9c1d618-8c7c-4fdb-aea3-4f93178f8ae9

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionModuleStructure
import Theorems.hex_8b.hex_db.Thm_GlobalTheory_TorCls_OpenP_natCast_pow_mem_intKQ
import Theorems.hex_30.hex_37.Thm_GlobalTheory_TorCls_OpenP_exists_pow_mul_mem_intKQ
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.OpenP
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.TorCls.OpenP
theorem _root_.solution (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (KQ p K r)) :
    ∃ N : ℕ, ∀ i j, (p : KQ p K r) ^ N * A i j ∈ intKQ p K r := by
  choose f hf using exists_pow_mul_mem_intKQ p K r
  refine ⟨Finset.univ.sup fun ij : Fin n × Fin n => f (A ij.1 ij.2), fun i j => ?_⟩
  have hle : f (A i j) ≤ Finset.univ.sup fun ij : Fin n × Fin n => f (A ij.1 ij.2) :=
    Finset.le_sup (f := fun ij : Fin n × Fin n => f (A ij.1 ij.2)) (Finset.mem_univ (i, j))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, add_comm, pow_add, mul_assoc]
  exact mul_mem (natCast_pow_mem_intKQ p K r _) (hf _)
end GlobalTheory.TorCls.OpenP
