-- Prove2me | solution 1 for Erdos274.CyclotomicBlock.exists_conj_mem_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:12:00.45681+00:00
-- url     : https://prove2.me/submissions/54d3041b-319d-425c-912b-7271aa6dc102

module
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Field.ZMod
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.CyclotomicBlock
open MulAction
open scoped Pointwise
universe u
variable {H : Type u} [Group H]
variable [Finite H]
namespace Erdos274.CyclotomicBlock
theorem _root_.solution {p : ℕ} [Fact p.Prime] {Q Y : Subgroup H}
    (hQ : IsPGroup p Q) (hpY : ¬ p ∣ Y.index) : ∃ g : H, ∀ x ∈ Q, g⁻¹ * x * g ∈ Y := by
  classical
  obtain ⟨c, hc⟩ : (fixedPoints Q (H ⧸ Y)).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hmod := hQ.card_modEq_card_fixedPoints (H ⧸ Y)
    rw [hne] at hmod
    simp only [Nat.card_of_isEmpty] at hmod
    exact hpY ((Nat.modEq_zero_iff_dvd).mp hmod)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨g, fun x hx ↦ ?_⟩
  have h : (x⁻¹ : H) • (g : H ⧸ Y) = (g : H ⧸ Y) := hc ⟨x⁻¹, Q.inv_mem hx⟩
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at h
  simpa [mul_assoc] using h
end Erdos274.CyclotomicBlock
