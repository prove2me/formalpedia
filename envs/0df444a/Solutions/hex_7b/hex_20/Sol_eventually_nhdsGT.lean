-- Prove2me | solution 1 for eventually_nhdsGT
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:21:45.908621+00:00
-- url     : https://prove2.me/submissions/e6d2b42e-94ba-4028-96a6-172781127c1a

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

theorem solution {α : Type*} [TopologicalSpace α] [LinearOrder α] [ClosedIciTopology α]
    {a b : α} (hab : a < b) {p : α → Prop} (h : ∀ x ∈ Set.Ioc a b, p x) :
    ∀ᶠ x in 𝓝[>] a, p x :=
  sets_of_superset (x := Set.Ioo a b) _ (Ioo_mem_nhdsGT hab) (by grind)
