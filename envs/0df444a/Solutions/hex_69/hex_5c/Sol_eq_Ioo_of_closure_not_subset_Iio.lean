-- Prove2me | solution 1 for eq_Ioo_of_closure_not_subset_Iio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:32:30.044368+00:00
-- url     : https://prove2.me/submissions/b046a114-ac69-4915-acd1-fbc6ed3a66b3

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Theorems.hex_a3.hex_bf.Thm_classify_connected_nnreal_interval


set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution {v : NNReal} {A : Set NNReal}
    (hA : A ⊆ Iio v) (hAo : IsOpen A) (hAc : IsConnected A)
    (hAne : A ≠ Iio v)
    (hesc : ¬ closure A ⊆ Iio v) :
    ∃ p, p < v ∧ A = Ioo p v := by
  obtain ⟨e, heA, hev⟩ := not_subset.mp hesc
  have hve : v ≤ e := not_lt.mp hev
  obtain ⟨a, ha⟩ := hAc.nonempty
  rcases classify_connected_nnreal_interval A hAo hAc with ⟨p, q, hpq⟩ | ⟨q, hq⟩ | ⟨p, hp⟩ | h
  · -- `A = Ioo p q`: the escape forces `q = v`
    have hpq' : p < q := by
      have ha' : a ∈ Ioo p q := hpq.symm ▸ ha
      exact lt_trans ha'.1 ha'.2
    have hqv : q ≤ v := by
      by_contra hqv
      push Not at hqv
      obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hpq' hqv)
      have htA : t ∈ A := hpq ▸ mem_Ioo.mpr ⟨lt_of_le_of_lt (le_max_left p v) ht1, ht2⟩
      exact absurd (mem_Iio.mp (hA htA))
        (not_lt.mpr (le_trans (le_max_right p v) ht1.le))
    have hclA : closure A = Icc p q := by
      rw [← hpq]
      exact closure_Ioo hpq'.ne
    have heIcc : e ∈ Icc p q := hclA ▸ heA
    have hqveq : q = v := le_antisymm hqv (le_trans hve heIcc.2)
    exact ⟨p, hqveq ▸ hpq', by rw [← hpq, hqveq]⟩
  · -- `A = Iio q`: forces `A = Iio v`, contradiction
    exfalso
    have hqv : q ≤ v := by
      by_contra hqv
      push Not at hqv
      exact lt_irrefl v (hA (hq ▸ mem_Iio.mpr hqv))
    have hclA : closure A = Iic q := by
      rw [← hq]
      exact closure_Iio' ⟨a, hq.symm ▸ ha⟩
    have heq : e ≤ q := (hclA ▸ heA : e ∈ Iic q)
    have : q = v := le_antisymm hqv (le_trans hve heq)
    exact hAne (by rw [← hq, this])
  · -- `A = Ioi p`: unbounded, contradiction
    exfalso
    have h1 : max (p + 1) v ∈ A :=
      hp ▸ mem_Ioi.mpr (lt_of_lt_of_le (lt_add_one p) (le_max_left _ _))
    exact absurd (mem_Iio.mp (hA h1)) (not_lt.mpr (le_max_right _ _))
  · -- `A = univ`: unbounded, contradiction
    exfalso
    have h1 : v ∈ A := h.symm ▸ mem_univ v
    exact lt_irrefl v (hA h1)
