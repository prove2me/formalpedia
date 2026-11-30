-- Prove2me | solution 1 for Auto.aux_reduction_kernel_l1_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:54:34.309636+00:00
-- url     : https://prove2.me/submissions/70de1701-5364-4730-b1b3-287affe0002b

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a2.hex_23.Thm_Auto_aux_reduction_plane_bracket_integral
public import Theorems.hex_79.hex_50.Thm_Auto_aux_reduction_plane_bracket_integrable
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (j : ℤ) :
    (∫ v : RealPlane, ‖D.kernel j v‖) ≤ 80 := by
  let F : ReductionScaleTriple D.a → RealPlane → ℝ := fun q v =>
    scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W q.orientation v).1) *
      scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W q.orientation v).2)
  let S : RealPlane → ℝ := fun v => ∑ q ∈ D.triples, F q v
  have hF (q : ReductionScaleTriple D.a) (_hq : q ∈ D.triples) : Integrable (F q) := by
    simpa [F] using aux_reduction_plane_bracket_integrable D q j
  have hS : Integrable S := by
    dsimp [S]
    exact integrable_finsetSum D.triples hF
  have hkernel : Integrable (fun v : RealPlane => ‖D.kernel j v‖) :=
    (aux_memW0_integrable_of_addHaar (D.kernel_memW0 j)).norm
  have hmono : (∫ v : RealPlane, ‖D.kernel j v‖) ≤ ∫ v : RealPlane, S v := by
    apply integral_mono hkernel hS
    intro v
    simpa [S, F, Real.norm_eq_abs] using D.kernel_decay j v
  calc
    (∫ v : RealPlane, ‖D.kernel j v‖) ≤ ∫ v : RealPlane, S v := hmono
    _ = ∑ q ∈ D.triples, (16 : ℝ) := by
      rw [show (∫ v : RealPlane, S v) = ∑ q ∈ D.triples, ∫ v : RealPlane, F q v by
        dsimp [S]
        exact integral_finsetSum D.triples hF]
      apply Finset.sum_congr rfl
      intro q hq
      simpa [F] using aux_reduction_plane_bracket_integral D q j
    _ = (D.triples.card : ℝ) * 16 := by simp
    _ ≤ 80 := by
      have hcard : (D.triples.card : ℝ) ≤ 5 := by exact_mod_cast D.triples_card
      nlinarith
end Auto
