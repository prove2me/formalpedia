-- Prove2me | solution 1 for BN.vecMulVec_sub_single_offDiag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:30:47.878795+00:00
-- url     : https://prove2.me/submissions/5a8c5fab-dab4-405a-845c-73adfbc6d3ae

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_46.hex_28.Thm_BN_vecMulVec_sub_single_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [Fintype n] [LinearOrder n]
namespace BN
theorem _root_.solution {p q i j : n} (hij : i ≠ j) :
    vecMulVec (e p - e q) (e p - e q) i j =
      if p = i ∧ q = j then (-1 : ℝ)
      else if p = j ∧ q = i then -1
      else 0 := by
  rcases eq_or_ne p q with hpq | hpq
  · subst hpq
    simp only [sub_self, vecMulVec_apply, Pi.zero_apply, mul_zero]
    have hii : ¬ (p = i ∧ p = j) := fun h ↦ hij (h.1.symm.trans h.2)
    have hjj : ¬ (p = j ∧ p = i) := fun h ↦ hij (h.2.symm.trans h.1)
    simp [hii, hjj]
  · rw [vecMulVec_sub_single_apply hpq]
    have hii : ¬ (i = p ∧ j = p) := fun h ↦ hij (h.1.trans h.2.symm)
    have hjj : ¬ (i = q ∧ j = q) := fun h ↦ hij (h.1.trans h.2.symm)
    simp only [hii, hjj, ite_false]
    have hA : (i = p ∧ j = q) ↔ (p = i ∧ q = j) :=
      ⟨fun ⟨hp, hq⟩ ↦ ⟨hp.symm, hq.symm⟩, fun ⟨hp, hq⟩ ↦ ⟨hp.symm, hq.symm⟩⟩
    have hB : (i = q ∧ j = p) ↔ (p = j ∧ q = i) :=
      ⟨fun ⟨hp, hq⟩ ↦ ⟨hq.symm, hp.symm⟩, fun ⟨hp, hq⟩ ↦ ⟨hq.symm, hp.symm⟩⟩
    simp only [hA, hB]
end BN
