-- Prove2me | solution 1 for BSUMConv.SUM.limit_point_minimizes
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:12:33.80194+00:00
-- url     : https://prove2.me/submissions/3c64891e-c3a9-4784-b76e-d0c2e711df20

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_0d.hex_57.Def_TsengBCD_Stationary_Setting
import Definitions.hex_a5.hex_2b.Def_BSUMConv_SUM_Setting

set_option autoImplicit false

open BSUMConv.SUM Filter Topology

theorem solution {m : ℕ} (Xset : Set (EuclideanSpace ℝ (Fin m)))
    (hclosed : IsClosed Xset)
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA1 : AssumptionA1 Xset f u) (hA2 : AssumptionA2 Xset f u)
    (hA4 : AssumptionA4 Xset u)
    (x : ℕ → EuclideanSpace ℝ (Fin m)) (hx : IsSUMRun Xset u x)
    (z : EuclideanSpace ℝ (Fin m)) (hz : MapClusterPt z atTop x) :
    z ∈ Xset ∧ ∀ y ∈ Xset, u z z ≤ u y z := by
  have feasible : ∀ r, x r ∈ Xset := by
    intro r
    cases r with
    | zero => exact hx.1
    | succ r => exact (hx.2 r).1
  have hanti : Antitone (fun r => f (x r)) := by
    apply antitone_nat_of_succ_le
    intro r
    exact (hA2 _ (feasible _) _ (feasible _)).trans
      (((hx.2 r).2 _ (feasible r)).trans_eq (hA1 _ (feasible r)))
  obtain ⟨φ, hφ, hlim⟩ := hz.tendsto_subseq
  have hzX : z ∈ Xset :=
    hclosed.mem_of_tendsto hlim (Eventually.of_forall fun j => feasible (φ j))
  have hcont : ContinuousOn (Function.uncurry u) (Xset ×ˢ Xset) := hA4
  have hdiag : Tendsto (fun j => u (x (φ j)) (x (φ j))) atTop (𝓝 (u z z)) := by
    have hpair : Tendsto (fun j : ℕ => (x (φ j), x (φ j))) atTop
        (𝓝[Xset ×ˢ Xset] (z, z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim.prodMk_nhds hlim,
        Eventually.of_forall fun j => ⟨feasible (φ j), feasible (φ j)⟩⟩
    exact (hcont (z, z) ⟨hzX, hzX⟩).tendsto.comp hpair
  refine ⟨hzX, ?_⟩
  intro y hy
  have hright : Tendsto (fun j => u y (x (φ j))) atTop (𝓝 (u y z)) := by
    have hpair : Tendsto (fun j : ℕ => (y, x (φ j))) atTop
        (𝓝[Xset ×ˢ Xset] (y, z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hlim,
        Eventually.of_forall fun j => ⟨hy, feasible (φ j)⟩⟩
    exact (hcont (y, z) ⟨hy, hzX⟩).tendsto.comp hpair
  apply le_of_tendsto_of_tendsto' (hdiag.comp (tendsto_add_atTop_nat 1)) hright
  intro j
  change u (x (φ (j + 1))) (x (φ (j + 1))) ≤ u y (x (φ j))
  rw [hA1 _ (feasible _)]
  have hindex : φ j + 1 ≤ φ (j + 1) := Nat.succ_le_of_lt (hφ (Nat.lt_succ_self j))
  exact (hanti hindex).trans
    ((hA2 _ (feasible _) _ (feasible _)).trans ((hx.2 (φ j)).2 y hy))
