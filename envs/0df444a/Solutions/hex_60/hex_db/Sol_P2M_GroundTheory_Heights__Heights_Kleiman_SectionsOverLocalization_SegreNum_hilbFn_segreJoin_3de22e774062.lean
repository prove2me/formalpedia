-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_segreJoin_3de22e774062
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:56:57.567977+00:00
-- url     : https://prove2.me/submissions/d3bcac45-3b59-40e3-a870-59f1eeb2f9b2

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Theorems.hex_a2.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_eq_9ad28e93b7b7
import Theorems.hex_dc.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_segreJoin_e4310e2396de

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
theorem _root_.solution (y : (Σ k, ι k) → Ω) (D : Unit ⊕ K → ℤ) (hD : ∀ j, 0 ≤ D j) :
    NumbersDVR.hilbFn (mIdealOver F (segreJoin y)) D = NumbersDVR.hilbFn (mIdealOver F y) (shiftDeg D) := by
  rw [hilbFn_eq _ _ hD, hilbFn_eq y (shiftDeg D) (fun k => add_nonneg (hD _) (hD _))]
  have h1 : (fun j => (D j).toNat) =
      Sum.elim (fun _ => (D (Sum.inl ())).toNat) (fun k => (D (Sum.inr k)).toNat) := by
    funext j
    rcases j with u | k
    · cases u
      rfl
    · rfl
  have h2 : (fun k => (shiftDeg D k).toNat) = fun k => (D (Sum.inr k)).toNat + (D (Sum.inl ())).toNat := by
    funext k
    exact Int.toNat_add (hD _) (hD _)
  rw [h1, h2, vals_segreJoin]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
