-- Prove2me | solution 1 for DiskNice.contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:15:19.047031+00:00
-- url     : https://prove2.me/submissions/725ba59d-e17d-407b-8df4-aac5bee4c6fc

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution (hw : DiskNice w) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ContDiffAt ℝ 2 w z := by
  obtain ⟨O, hO, hDO, hwO, -⟩ := hw
  exact hwO.contDiffAt (hO.mem_nhds (hDO hz))
end DiskNice
