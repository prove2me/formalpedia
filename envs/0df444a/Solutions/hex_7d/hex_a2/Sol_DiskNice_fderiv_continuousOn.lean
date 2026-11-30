-- Prove2me | solution 1 for DiskNice.fderiv_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:28.502366+00:00
-- url     : https://prove2.me/submissions/6ab5e62a-8c54-4ed1-8fd0-48202867ce6c

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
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
theorem _root_.solution (hw : DiskNice w) :
    ContinuousOn (fderiv ℝ w) (closedBall 0 1) := by
  obtain ⟨O, hO, hDO, hwO, -⟩ := hw
  exact (hwO.continuousOn_fderiv_of_isOpen hO (by norm_num)).mono hDO
end DiskNice
