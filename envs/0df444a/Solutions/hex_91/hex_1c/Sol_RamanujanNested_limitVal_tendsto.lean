-- Prove2me | solution 1 for RamanujanNested.limitVal_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:59:50.889928+00:00
-- url     : https://prove2.me/submissions/a959d425-f188-4f5d-bf5c-0c6cf1a3451a

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
public import Theorems.hex_ba.hex_c6.Thm_RamanujanNested_classicalCoeff_bounded
public import Theorems.hex_b9.hex_5d.Thm_RamanujanNested_truncRadical_monotone

section
namespace RamanujanNested
open Filter Topology
section Basic
private theorem limitVal_bddAbove {N : ℝ} (hN : 2 ≤ N) :
    BddAbove (Set.range (truncRadical (classicalCoeff N))) := by
  refine ⟨N, ?_⟩
  rintro x ⟨d, rfl⟩
  exact (classicalCoeff_bounded (by linarith) d).2
private theorem limitVal_mono {N : ℝ} (hN : 2 ≤ N) :
    Monotone (truncRadical (classicalCoeff N)) := by
  have hnonneg : ∀ k, 0 ≤ classicalCoeff N k := fun k => by
    unfold classicalCoeff
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  exact truncRadical_monotone (classicalCoeff N) hnonneg
end Basic
end RamanujanNested
end

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) :
    Tendsto (truncRadical (classicalCoeff N)) atTop (𝓝 (limitVal N)) :=
  tendsto_atTop_ciSup (limitVal_mono hN) (limitVal_bddAbove hN)
end RamanujanNested
