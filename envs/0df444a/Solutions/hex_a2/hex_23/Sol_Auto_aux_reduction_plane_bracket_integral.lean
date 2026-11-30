-- Prove2me | solution 1 for Auto.aux_reduction_plane_bracket_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:52:35.121877+00:00
-- url     : https://prove2.me/submissions/7de4ce14-3c83-4d53-9dce-4ce93cad0960

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_e7.hex_ab.Thm_Auto_aux_WContinuousLinearEquiv_apply
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_04.hex_65.Thm_Auto_aux_integral_scaledBracketBumpReal_eq
public import Theorems.hex_c5.hex_ea.Thm_Auto_aux_measurePreserving_WOne
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg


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
    (∫ v : RealPlane,
      scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W q.orientation v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W q.orientation v).2)) = 16 := by
  let f : ℝ → ℝ := fun x => scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) x
  let g : ℝ → ℝ := fun x => scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) x
  let F : RealPlane → ℝ := fun v => f v.1 * g v.2
  have hleft : 0 < q.left j := (q.left_spaced j).1
  have hright : 0 < q.right j := (q.right_spaced j).1
  have hf : Integrable f := by
    exact aux_integrable_scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) (by norm_num) hleft
  have hg : Integrable g := by
    exact aux_integrable_scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) (by norm_num) hright
  have hintf : (∫ x : ℝ, f x) = 4 := by
    calc
      (∫ x : ℝ, f x) = 2 / ((3 / 2 : ℝ) - 1) := by
        simpa [f, aux_scaledBracketBumpReal_neg] using
          (aux_integral_scaledBracketBumpReal_eq (3 / 2 : ℝ) (q.left j) 0
            (by norm_num) hleft)
      _ = 4 := by norm_num
  have hintg : (∫ x : ℝ, g x) = 4 := by
    calc
      (∫ x : ℝ, g x) = 2 / ((3 / 2 : ℝ) - 1) := by
        simpa [g, aux_scaledBracketBumpReal_neg] using
          (aux_integral_scaledBracketBumpReal_eq (3 / 2 : ℝ) (q.right j) 0
            (by norm_num) hright)
      _ = 4 := by norm_num
  have hFint : (∫ v : RealPlane, F v) = 16 := by
    calc
      (∫ v : RealPlane, F v) = (∫ x : ℝ, f x) * ∫ y : ℝ, g y := by
        simpa only [F, Measure.volume_eq_prod] using integral_prod_mul f g
      _ = 16 := by rw [hintf, hintg]; norm_num
  have horientation : q.orientation = 0 ∨ q.orientation = 1 := by omega
  rcases horientation with hu | hu
  · rw [hu]
    simpa [F, f, g, W] using hFint
  · rw [hu]
    have hchange : (∫ v : RealPlane, F (aux_WOneContinuousLinearEquiv v)) =
        ∫ v : RealPlane, F v :=
      aux_measurePreserving_WOne.integral_comp
        aux_WOneContinuousLinearEquiv.toHomeomorph.measurableEmbedding F
    calc
      (∫ v : RealPlane,
        scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W 1 v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W 1 v).2)) =
          ∫ v : RealPlane, F (aux_WOneContinuousLinearEquiv v) := by
            apply integral_congr_ae
            filter_upwards [] with v
            change f ((W 1 v).1) * g ((W 1 v).2) =
              f ((aux_WContinuousLinearEquiv 1 v).1) *
                g ((aux_WContinuousLinearEquiv 1 v).2)
            rw [aux_WContinuousLinearEquiv_apply]
      _ = ∫ v : RealPlane, F v := hchange
      _ = 16 := hFint
end Auto
