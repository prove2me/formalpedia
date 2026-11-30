-- Prove2me | solution 1 for GlobalTheory.TuplePoint.eq_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:55:31.735422+00:00
-- url     : https://prove2.me/submissions/e3c6edbf-19a5-41b4-9ec8-9dd37176c8c7

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_99.hex_e9.Thm_GlobalTheory_TuplePoint_valMap_injective
import Theorems.hex_bc.hex_ec.Thm_GlobalTheory_TuplePoint_point_str
import Theorems.hex_0d.hex_b9.Thm_GlobalTheory_TuplePoint_le_point_preimage_iff
import Theorems.hex_01.hex_61.Thm_GlobalTheory_TuplePoint_valR_point_ratio
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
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
theorem _root_.solution {x : Sp L ⟶ PSpace o r} (hx : x ≫ PSpace.str o r = spMap (algebraMap o L))
    {i : Fin (r + 1)} (hi : t i ≠ 0) (h : ⊤ ≤ x ⁻¹ᵁ chart o r i)
    (hv : ∀ j, valR x (chart o r i) (ratio o r i j) = t j / t i) : x = point o t ht := by
  refine ProjSpace.hom_ext (hx.trans point_str.symm) fun _ =>
    ⟨⊤, by simp, i, h, (le_point_preimage_iff i).mpr hi, fun j => ?_⟩
  have h1 : ⊤ ≤ (𝟙 (Sp L)) ⁻¹ᵁ (⊤ : (Sp L).Opens) := le_preimage_top _
  apply valMap_injective (𝟙 (Sp L)) h1
  rw [← valR_eq, ← valR_eq, pullRatio, pullRatio, valR_appLE (𝟙 _) x h h1,
    valR_appLE (𝟙 _) (point o t ht) _ h1, Category.id_comp, Category.id_comp, hv j,
    valR_point_ratio hi]
end GlobalTheory.TuplePoint
