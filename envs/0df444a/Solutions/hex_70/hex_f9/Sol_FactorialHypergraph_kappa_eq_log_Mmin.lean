-- Prove2me | solution 1 for FactorialHypergraph.kappa_eq_log_Mmin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:02:13.682399+00:00
-- url     : https://prove2.me/submissions/7ba96e7a-acf8-40b8-8433-70caded76ff8

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Theorems.hex_af.hex_1b.Thm_FactorialHypergraph_RainbowCover_modulus_pos
import Theorems.hex_02.hex_a3.Thm_FactorialHypergraph_coverWeights_eq_image
import Theorems.hex_2c.hex_3e.Thm_FactorialHypergraph_CoveringSystem_modulus_pos

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
namespace FactorialHypergraph
theorem _root_.solution (hne : (coveringModuli L).Nonempty) :
    kappa L = Real.log ((Mmin L : ℕ) : ℝ) := by
  have hmem : Mmin L ∈ coveringModuli L := Nat.sInf_mem hne
  have hpos : ∀ M ∈ coveringModuli L, 0 < M := by
    rintro M ⟨S, rfl⟩
    exact S.modulus_pos
  have hle : ∀ M ∈ coveringModuli L, Mmin L ≤ M := fun M hM => Nat.sInf_le hM
  rw [kappa, coverWeights_eq_image]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨Mmin L, hmem, rfl⟩
    rintro w ⟨M, hM, rfl⟩
    exact Real.log_nonneg (by exact_mod_cast (hpos M hM))
  · refine le_csInf ⟨Real.log ((Mmin L : ℕ) : ℝ), Mmin L, hmem, rfl⟩ ?_
    rintro w ⟨M, hM, rfl⟩
    exact Real.log_le_log (by exact_mod_cast hpos _ hmem) (by exact_mod_cast hle M hM)
end FactorialHypergraph
