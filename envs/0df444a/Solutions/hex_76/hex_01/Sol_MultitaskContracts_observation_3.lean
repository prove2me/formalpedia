-- Prove2me | solution 1 for MultitaskContracts.observation_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:50:58.345716+00:00
-- url     : https://prove2.me/submissions/2f29cfe2-66cb-42a1-8ccf-3de200d87781

import Mathlib
import Definitions.hex_9a.hex_b5.Def_MultitaskContracts_Instance
import Definitions.hex_20.hex_18.Def_MultitaskContracts_Instance_IsIndependent
import Definitions.hex_8f.hex_55.Def_MultitaskContracts_Instance_MMLRP
import Definitions.hex_70.hex_52.Def_MultitaskContracts_Instance_StrongestIndicator

open MultitaskContracts

theorem observation3_mmlrp {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K)
    (h : I.IsIndependent) : I.MMLRP := by
  intro S S' Y Y' hS hY
  rw [h S' Y, h S Y', h S' Y', h S Y, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hq := I.q_nonneg
  have hqp := I.q_lt_p
  have hp1 := I.p_le_one
  apply Finset.prod_le_prod
  · intro k _
    have := hq k; have := hqp k; have := hp1 k
    split_ifs <;> nlinarith
  · intro k _
    have := hq k; have := hqp k; have := hp1 k
    by_cases a : k ∈ S <;> by_cases b : k ∈ S' <;> by_cases c : k ∈ Y <;>
      by_cases d : k ∈ Y' <;> simp [a, b, c, d] <;>
      first | linarith | nlinarith | exact absurd (hS a) b | exact absurd (hY c) d

theorem solution {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) (h : I.IsIndependent) :
    I.MMLRP ∧ I.StrongestIndicator := by
  have hm := observation3_mmlrp I h
  exact ⟨hm, fun S Y =>
    hm S Finset.univ Y Finset.univ (Finset.subset_univ S) (Finset.subset_univ Y)⟩
