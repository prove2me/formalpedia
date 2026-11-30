-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.exists_of_mem_algO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T23:04:46.230249+00:00
-- url     : https://prove2.me/submissions/ef5829ef-22aa-4b3b-bce7-53b0d38d26f2

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution {g : Module.End ℚ D.VQ} (hg : g ∈ D.algO) :
    ∃ (q : ℚ) (x : D.O), g = q • D.actQ x := by
  induction hg using Algebra.adjoin_induction with
  | mem g hg => obtain ⟨x, rfl⟩ := hg; exact ⟨1, x, by rw [one_smul]⟩
  | algebraMap r => exact ⟨r, 1, by rw [map_one, Algebra.algebraMap_eq_smul_one]⟩
  | add g h _ _ hg hh =>
    obtain ⟨q, x, rfl⟩ := hg
    obtain ⟨q', x', rfl⟩ := hh
    refine ⟨1 / (q.den * q'.den), (q.num * q'.den : ℤ) • x + (q'.num * q.den : ℤ) • x', ?_⟩
    rw [map_add, map_zsmul, map_zsmul, smul_add, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
      smul_smul, smul_smul]
    congr 2
    · push_cast; conv_lhs => rw [← Rat.num_div_den q]
      field_simp
    · push_cast; conv_lhs => rw [← Rat.num_div_den q']
      field_simp
  | mul g h _ _ hg hh =>
    obtain ⟨q, x, rfl⟩ := hg
    obtain ⟨q', x', rfl⟩ := hh
    exact ⟨q * q', x * x', by rw [smul_mul_smul_comm, map_mul]⟩
end Datum
end GlobalTheory.UPel.HT
