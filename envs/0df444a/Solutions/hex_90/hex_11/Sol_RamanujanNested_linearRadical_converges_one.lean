-- Prove2me | solution 1 for RamanujanNested.linearRadical_converges_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:30:18.284798+00:00
-- url     : https://prove2.me/submissions/3b4d1b5a-99d9-4a5e-ac83-f1f8c3b47425

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Theorems.hex_fd.hex_31.Thm_RamanujanNested_linearCoeff_one_eq_classicalCoeff
public import Theorems.hex_6d.hex_22.Thm_RamanujanNested_linearRadical_converges

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadical (classicalCoeff N)) atTop (𝓝 L) ∧ L ≤ N := by
  rw [← linearCoeff_one_eq_classicalCoeff]
  exact linearRadical_converges (le_refl 1) (by linarith)
end RamanujanNested
