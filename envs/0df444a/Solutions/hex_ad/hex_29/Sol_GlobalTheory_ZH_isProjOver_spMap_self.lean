-- Prove2me | solution 1 for GlobalTheory.ZH.isProjOver_spMap_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:44:36.006841+00:00
-- url     : https://prove2.me/submissions/84701f12-4a0b-40dd-a85b-903c6baee8f9

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_bf.hex_0c.Thm_P2M_GlobalTheory_ProjSpace_chart__str_475cb27b7b18
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
namespace GlobalTheory.ZH
theorem _root_.solution (o : Type) [CommRing o] : IsProjOver (spMap (algebraMap o o)) := by
  have hid : spMap (algebraMap o o) = 𝟙 _ := Spec.map_id _
  have h : (spMap (MvPolynomial.eval fun _ => 0) ≫ GlobalTheory.ProjSpace.chartι o 0 0) ≫ PSpace.str o 0 = 𝟙 _ := by
    rw [Category.assoc, GlobalTheory.ProjSpace.chartι_str, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hid]
    exact congrArg (fun φ => spMap φ) (RingHom.ext fun a => MvPolynomial.eval_C a)
  have := isProper_str o 0
  have : IsClosedImmersion ((spMap (MvPolynomial.eval fun _ => 0) ≫ GlobalTheory.ProjSpace.chartι o 0 0) ≫ PSpace.str o 0) := by
    rw [h]
    infer_instance
  exact ⟨0, _, IsClosedImmersion.of_comp _ (PSpace.str o 0), h.trans hid.symm⟩
end GlobalTheory.ZH
