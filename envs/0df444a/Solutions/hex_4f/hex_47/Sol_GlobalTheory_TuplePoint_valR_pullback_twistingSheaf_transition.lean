-- Prove2me | solution 1 for GlobalTheory.TuplePoint.valR_pullback_twistingSheaf_transition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:49:26.638262+00:00
-- url     : https://prove2.me/submissions/fb592b6f-5d0d-4fd7-a033-47b4adfcda51

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_bc.hex_ec.Thm_GlobalTheory_TuplePoint_point_str
import Theorems.hex_0d.hex_b9.Thm_GlobalTheory_TuplePoint_le_point_preimage_iff
import Theorems.hex_01.hex_61.Thm_GlobalTheory_TuplePoint_valR_point_ratio
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_TuplePoint_valR_linComb_g
import Theorems.hex_1a.hex_a7.Thm_GlobalTheory_ProjSpace_O1_g_eq_ratioUnit_chart_inf
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_62.hex_bb.Thm_GlobalTheory_ProjSpace_resG_ratioOn
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


attribute [reassoc] GlobalTheory.TuplePoint.point_str

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
variable {r M : ℕ}
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}
namespace GlobalTheory.TuplePoint
theorem _root_.solution {η : Sp L ⟶ X} {π : X ⟶ PSpace o r} (hπ : η ≫ π = point o t ht)
    (i j : PUnit → Fin (r + 1))
    (h : ⊤ ≤ η ⁻¹ᵁ (((O1 o r).pull π).U i ⊓ ((O1 o r).pull π).U j)) :
    valR η (((O1 o r).pull π).U i ⊓ ((O1 o r).pull π).U j) (((O1 o r).pull π).g i j).val =
      t (j PUnit.unit) / t (i PUnit.unit) := by
  have hU : ⊤ ≤ (η ≫ π) ⁻¹ᵁ (chart o r (i PUnit.unit) ⊓ chart o r (j PUnit.unit)) :=
    le_preimage_comp η π (le_inf (inf_le_left.trans (LB.wchart_le (O1 o r) (fun _ => π) i PUnit.unit))
      (inf_le_right.trans (LB.wchart_le (O1 o r) (fun _ => π) j PUnit.unit))) h
  have hi : t (i PUnit.unit) ≠ 0 := by
    have key := le_preimage_mono (η ≫ π) inf_le_left hU
    rw [hπ, le_point_preimage_iff] at key
    exact key
  refine (valR_linComb_g η (O1 o r) π 1 i j h).trans ?_
  show valR (η ≫ π) (chart o r (i PUnit.unit) ⊓ chart o r (j PUnit.unit)) _ ^ _ = _
  simp only [zpow_one]
  rw [O1_g_eq_ratioUnit_chart_inf, val_ratioUnit, ← resG_ratioOn (hi := le_rfl) inf_le_left,
    valR_res (η ≫ π) inf_le_left hU, hπ, valR_point_ratio hi]
end GlobalTheory.TuplePoint
