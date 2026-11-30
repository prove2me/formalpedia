-- Prove2me | solution 1 for DiskNice.continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:41:06.605135+00:00
-- url     : https://prove2.me/submissions/c2359b2c-1ad5-4033-a29e-695dd6307a26

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution (hw : DiskNice w) : ContinuousOn w (closedBall 0 1) := by
  obtain ⟨O, hO, hDO, hwO, -⟩ := hw
  exact hwO.continuousOn.mono hDO
end DiskNice
