-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.exists_minimizer_at_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:15:11.928053+00:00
-- url     : https://prove2.me/submissions/f86d14d7-d991-4e74-9cef-a9f2ffc0a54c

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
import Theorems.hex_ec.hex_18.Thm_V7_Stage3BelowTwoS3F_minimizerSet_isClosed
import Theorems.hex_ac.hex_00.Thm_V7_Stage3BelowTwoS3F_lpNorm_eq_transport_dist
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg


set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (inst : PositiveInstance p d x0)
    (hp : 1 < p) :
    ∃ xstar : Point d, xstar ∈ MinimizerSet inst.oracle ∧
      lpNorm p (xstar - x0) = inst.R := by
  let e : Point d ≃ₜ LpSpace p d :=
    (PiLp.homeomorph (ENNReal.ofReal p) (fun _ : Fin d => ℝ)).symm
  let S : Set (LpSpace p d) := e '' MinimizerSet inst.oracle
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let _ : ProperSpace (LpSpace p d) := FiniteDimensional.proper ℝ (LpSpace p d)
  have hSclosed : IsClosed S := e.isClosedMap _ (minimizerSet_isClosed inst)
  have hSne : S.Nonempty := inst.minimizerNonempty.image e
  obtain ⟨z, hzS, hz⟩ := hSclosed.exists_infDist_eq_dist hSne (e x0)
  rcases hzS with ⟨xstar, hxstar, rfl⟩
  refine ⟨xstar, hxstar, ?_⟩
  let distances : Set ℝ :=
    (fun x : Point d => lpNorm p (x - x0)) '' MinimizerSet inst.oracle
  have hnonempty : distances.Nonempty := inst.minimizerNonempty.image _
  have hbelow : BddBelow distances := ⟨0, by
    intro r hr
    rcases hr with ⟨x, hx, rfl⟩
    exact O3.lpNorm_nonneg p (x - x0)⟩
  have hle : lpNorm p (xstar - x0) ≤ sInf distances := by
    apply le_csInf hnonempty
    intro r hr
    rcases hr with ⟨x, hx, rfl⟩
    have hxS : e x ∈ S := ⟨x, hx, rfl⟩
    change lpNorm p (xstar - x0) ≤ lpNorm p (x - x0)
    rw [lpNorm_eq_transport_dist p hp.le, lpNorm_eq_transport_dist p hp.le]
    change dist (e xstar) (e x0) ≤ dist (e x) (e x0)
    rw [dist_comm (e xstar) (e x0), dist_comm (e x) (e x0)]
    calc
      dist (e x0) (e xstar) = Metric.infDist (e x0) S := hz.symm
      _ ≤ dist (e x0) (e x) := Metric.infDist_le_dist_of_mem hxS
  have hge : sInf distances ≤ lpNorm p (xstar - x0) :=
    csInf_le hbelow ⟨xstar, hxstar, rfl⟩
  change lpNorm p (xstar - x0) = sInf distances
  exact le_antisymm hle hge
end V7.Stage3BelowTwoS3F
