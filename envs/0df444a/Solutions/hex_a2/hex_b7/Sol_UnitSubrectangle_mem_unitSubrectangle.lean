-- Prove2me | solution 1 for UnitSubrectangle.mem_unitSubrectangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:54.542046+00:00
-- url     : https://prove2.me/submissions/5b1cef96-a968-451b-95a7-b7b14c01db6b

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma

set_option autoImplicit true
universe u
open scoped unitInterval
open UnitSubrectangle
open Set
namespace UnitSubrectangle
theorem _root_.solution {t₀ t₁ : ℝ} {n m i j : ℕ} (hi : i < n.succ) (hj : j < m.succ)
  (ht₀ : t₀ ∈ Icc ((i : ℝ)/↑(n.succ)) (↑(i+1)/↑(n.succ))) (ht₁ : t₁ ∈ Icc ((j : ℝ)/↑(m.succ)) (↑(j+1)/↑(m.succ))) :
    ((⟨t₀, UnitIntervalSub.mem_I_of_mem_interval hi ht₀⟩ : I),
      (⟨t₁, UnitIntervalSub.mem_I_of_mem_interval hj ht₁⟩ : I)) ∈ UnitSubrectangle hi hj :=
  ⟨⟨ht₀.1, ht₀.2⟩, ⟨ht₁.1, ht₁.2⟩⟩
end UnitSubrectangle
