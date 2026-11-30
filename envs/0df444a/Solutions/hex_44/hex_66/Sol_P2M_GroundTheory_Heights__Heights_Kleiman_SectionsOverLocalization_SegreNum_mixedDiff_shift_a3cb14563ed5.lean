-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mixedDiff_shift_a3cb14563ed5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:44:13.879901+00:00
-- url     : https://prove2.me/submissions/880bad03-796a-45dd-bb64-59afc3a49424

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {K : Type}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
theorem _root_.solution {n : ℕ} (μs : Fin n → K → ℤ) (h : (K → ℤ) → ℤ) :
    NumbersDVR.mixedDiff (fun j => IndefiniteRowSideFullHecke.Kleiman2.pullDeg (K₁ := Unit) (μs j)) (fun D => h (shiftDeg D)) =
      fun D => NumbersDVR.mixedDiff μs h (shiftDeg D) := by
  unfold NumbersDVR.mixedDiff
  have hl : List.ofFn (fun j => IndefiniteRowSideFullHecke.Kleiman2.pullDeg (K₁ := Unit) (μs j)) =
      (List.ofFn μs).map (IndefiniteRowSideFullHecke.Kleiman2.pullDeg (K₁ := Unit)) := by
    rw [List.map_ofFn]
    rfl
  rw [hl]
  generalize List.ofFn μs = l
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih]
    funext D
    simp only [NumbersDVR.diffStep]
    have hs : shiftDeg (D - IndefiniteRowSideFullHecke.Kleiman2.pullDeg b) = shiftDeg D - b := by
      funext k
      simp only [shiftDeg, Pi.sub_apply, IndefiniteRowSideFullHecke.Kleiman2.pullDeg, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
      ring
    rw [hs]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
