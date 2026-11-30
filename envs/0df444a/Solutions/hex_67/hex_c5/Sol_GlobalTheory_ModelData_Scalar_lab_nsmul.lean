-- Prove2me | solution 1 for GlobalTheory.ModelData.Scalar.lab_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:48:08.901113+00:00
-- url     : https://prove2.me/submissions/94e0b4ed-0617-4e5b-ace5-3805a68a0dbe

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_59.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationSeriesTermsNestStatement
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsSeriesScalarIndependentOfLeve
import Theorems.hex_be.hex_e2.Thm_GlobalTheory_ModelData_Scalar_qEq_mul_right
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.ModelData GlobalTheory.ModelData.Scalar
variable {O : Type} [CommRing O] {N : NumD O} {La : Type} [AddCommGroup La] {EF : LinearMap.BilinForm ℤ La}
  {ζ : ℕ → Oˣ} {lab : ∀ k : ℕ, La → N.QT k}
namespace GlobalTheory.ModelData.Scalar
theorem _root_.solution (h : Labels N EF ζ lab) {k : ℕ} (hk : 0 < k) (a : La) (i : ℕ) :
    N.QEq (lab k a ^ i) (lab k (i • a)) := by
  induction i with
  | zero =>
    have e := qEq_mul_right N (h.1 k hk 0 0) (lab k 0)⁻¹
    rw [add_zero, mul_inv_cancel_right, mul_inv_cancel] at e
    rw [pow_zero, zero_nsmul]
    exact (N.qEq_equivalence k).symm e
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact (N.qEq_equivalence k).trans (qEq_mul_right N ih _) (h.1 k hk _ _)
end GlobalTheory.ModelData.Scalar
