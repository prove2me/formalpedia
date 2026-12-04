-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.deriv_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:39.020636+00:00
-- url     : https://prove2.me/submissions/33247d0d-eb67-4ec2-b9b9-9560437ac600

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_ed.hex_12.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_analyticAt_ptX_ptY
import Theorems.hex_84.hex_82.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_equation_ptX_ptY
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
namespace GroundTheory.Global.Elliptic
namespace IsAnalyticUniformization
theorem _root_.solution (hg : IsAnalyticUniformization L.lattice g) {z : ℂ}
    (hz : z ∉ L.lattice) : ∀ᶠ w in 𝓝 z, 2 * ptY (g w) * deriv (fun v ↦ ptY (g v)) w =
      (3 * ptX (g w) ^ 2 + (weierstrassCurve L').a₄) * deriv (fun v ↦ ptX (g v)) w := by
  have hO := L.isClosed_lattice.isOpen_compl
  filter_upwards [hO.mem_nhds hz] with w (hw : w ∉ L.lattice)
  obtain ⟨hX, hY⟩ := hg.analyticAt_ptX_ptY hw
  have e : (fun v ↦ ptX (g v) * ptX (g v) * ptX (g v) + (weierstrassCurve L').a₄ * ptX (g v) +
      (weierstrassCurve L').a₆) =ᶠ[𝓝 w] fun v ↦ ptY (g v) * ptY (g v) := by
    filter_upwards [hO.mem_nhds hw] with v (hv : v ∉ L.lattice)
    have := hg.equation_ptX_ptY hv
    linear_combination -this
  have hX' := hX.differentiableAt.hasDerivAt
  have hY' := hY.differentiableAt.hasDerivAt
  have h1 := hY'.mul hY'
  have h2 := (((hX'.mul hX').mul hX').add (hX'.const_mul (weierstrassCurve L').a₄)).add_const
    (weierstrassCurve L').a₆
  have := h1.unique (h2.congr_of_eventuallyEq e.symm)
  simp only [Pi.mul_apply] at this
  linear_combination this
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
