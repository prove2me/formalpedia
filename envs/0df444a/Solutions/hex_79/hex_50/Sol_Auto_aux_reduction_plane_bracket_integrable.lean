-- Prove2me | solution 1 for Auto.aux_reduction_plane_bracket_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:52:51.358019+00:00
-- url     : https://prove2.me/submissions/57375f2c-4e42-493c-8d2c-7c1790a8ec5f

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_e7.hex_ab.Thm_Auto_aux_WContinuousLinearEquiv_apply
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_c5.hex_ea.Thm_Auto_aux_measurePreserving_WOne


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) :
    Integrable (fun v : RealPlane =>
      scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W q.orientation v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W q.orientation v).2)) := by
  let f : ℝ → ℝ := fun x => scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) x
  let g : ℝ → ℝ := fun x => scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) x
  let F : RealPlane → ℝ := fun v => f v.1 * g v.2
  have hleft : 0 < q.left j := (q.left_spaced j).1
  have hright : 0 < q.right j := (q.right_spaced j).1
  have hf : Integrable f :=
    aux_integrable_scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) (by norm_num) hleft
  have hg : Integrable g :=
    aux_integrable_scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) (by norm_num) hright
  have hF : Integrable F := by
    simpa only [F, Measure.volume_eq_prod] using hf.mul_prod hg
  have horientation : q.orientation = 0 ∨ q.orientation = 1 := by omega
  rcases horientation with hu | hu
  · rw [hu]
    simpa [F, f, g, W] using hF
  · rw [hu]
    have hcomp : Integrable (F ∘ aux_WOneContinuousLinearEquiv) :=
      (aux_measurePreserving_WOne.integrable_comp hF.aestronglyMeasurable).mpr hF
    convert hcomp using 1
    funext v
    change f ((W 1 v).1) * g ((W 1 v).2) =
      f ((aux_WContinuousLinearEquiv 1 v).1) * g ((aux_WContinuousLinearEquiv 1 v).2)
    rw [aux_WContinuousLinearEquiv_apply]
end Auto
