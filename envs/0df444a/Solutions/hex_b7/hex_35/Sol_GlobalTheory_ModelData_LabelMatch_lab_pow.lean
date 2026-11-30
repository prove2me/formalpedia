-- Prove2me | solution 1 for GlobalTheory.ModelData.LabelMatch.lab_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:56:16.658955+00:00
-- url     : https://prove2.me/submissions/370425ec-1c83-46ef-9e06-f70fb6f00326

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsProportionalSeriesMatchTorsio
import Theorems.hex_1e.hex_ab.Thm_GlobalTheory_ModelData_LabelMatch_qEq_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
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
open GlobalTheory GlobalTheory.ModelData GlobalTheory.ModelData.LabelMatch
variable {O : Type} [CommRing O] {N : NumD O}
variable {La : Type} [AddCommGroup La] {EF : LinearMap.BilinForm ℤ La} {ζ : ℕ → Oˣ} {lab : ∀ k : ℕ, La → N.QT k}
namespace GlobalTheory.ModelData.LabelMatch
theorem _root_.solution (H : Labels N EF ζ lab) {k : ℕ} (hk : 0 < k) (x : La) (m : ℕ) :
    N.QEq (lab k x ^ (m + 1)) (lab k ((m + 1) • x)) := by
  have E := N.qEq_equivalence k
  induction m with
  | zero => rw [zero_add, pow_one, one_smul]; exact E.refl _
  | succ m ih =>
    rw [pow_succ, succ_nsmul x (m + 1)]
    exact E.trans (qEq_mul ih (E.refl _)) (H.1 k hk _ _)
end GlobalTheory.ModelData.LabelMatch
