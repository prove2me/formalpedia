-- Prove2me | solution 1 for GlobalTheory.CommonField.multipliers_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:28.999469+00:00
-- url     : https://prove2.me/submissions/612313f0-31f3-47a6-be91-3b204c7ef9b6

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivativeClosure
import Definitions.hex_b8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivBaseChange
import Definitions.hex_81.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllipticCurveLatticeBaseChangeStable
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivDescendsToNumberField
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHoms
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.CommonField
namespace GlobalTheory.CommonField
theorem _root_.solution (L L' : PeriodPair) : (multipliers L L').FG := by

  have hω : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  have hle : (multipliers L L').map (LinearMap.mulRight ℤ L.ω₁) ≤ L'.lattice := by
    rintro _ ⟨α, hα, rfl⟩
    exact hα _ L.ω₁_mem_lattice
  have hfg : L'.lattice.FG := Submodule.fg_span (Set.toFinite _)
  exact Submodule.fg_of_fg_map_injective _ (mul_left_injective₀ hω) (hfg.of_le hle)
end GlobalTheory.CommonField
