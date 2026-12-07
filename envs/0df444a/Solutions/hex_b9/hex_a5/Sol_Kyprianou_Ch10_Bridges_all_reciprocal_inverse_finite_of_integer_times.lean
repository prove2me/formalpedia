-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.all_reciprocal_inverse_finite_of_integer_times
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:48:40.70307+00:00
-- url     : https://prove2.me/submissions/91ed2abe-4f8c-4e79-a7c1-bebaa2b6386b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : Ω → Time → Mass)
    (hFin : ∀ n : ℕ, ∀ᵐ w ∂P, Clock.inverse (A w) (((n : Time) + 1) : Mass) ≠ ⊤) :
    ∀ᵐ w ∂P, ∀ t : Time, Clock.inverse (A w) (t : Mass) ≠ ⊤ := by
  rw [← ae_all_iff] at hFin
  filter_upwards [hFin] with w hw
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have ht : (t : Mass) ≤ (((n : Time) + 1) : Mass) :=
    ENNReal.coe_le_coe.mpr (hn.trans (le_self_add))
  have hm : Monotone (Clock.inverse (A w)) := by
    intro a b hab
    apply sInf_le_sInf
    exact fun _ hs => ⟨hs.1, hab.trans_lt hs.2⟩
  exact ne_top_of_le_ne_top (hw n) (hm ht)
