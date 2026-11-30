-- Prove2me | solution 1 for GlobalTheory.TuplePoint.valR_pullRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:55:08.564662+00:00
-- url     : https://prove2.me/submissions/7a4e6120-a8b9-4066-9410-39171618730d

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_01.hex_61.Thm_GlobalTheory_TuplePoint_valR_point_ratio
import Theorems.hex_e2.hex_ef.Thm_GlobalTheory_TuplePoint_ne_zero_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
variable {η : Sp L ⟶ X} {π : X ⟶ PSpace o r} (hπ : η ≫ π = point o t ht)
include hπ
namespace GlobalTheory.TuplePoint
theorem _root_.solution {W : X.Opens} (hW : ⊤ ≤ η ⁻¹ᵁ W) {i : Fin (r + 1)}
    (hi : W ≤ π ⁻¹ᵁ chart o r i) (j : Fin (r + 1)) :
    valR η W (pullRatio π W i hi j) = t j / t i := by
  rw [pullRatio, valR_appLE η π hi hW, hπ, valR_point_ratio (ne_zero_of_le hπ hW hi)]
end GlobalTheory.TuplePoint
