-- Prove2me | solution 1 for Auto.aux_formPosFiber_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:03.854828+00:00
-- url     : https://prove2.me/submissions/be052c06-4e72-490f-af20-7ab14570fc3b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (x : RealVector (d + 1)) :
    Auto.aux_bounded (aux_formPosFiber d F x) := by
  classical
  constructor
  · unfold aux_formPosFiber
    apply Finset.measurable_fun_prod Finset.univ
    intro i _
    apply (F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)).continuous.measurable.comp
    apply Continuous.measurable
    apply continuous_pi
    intro j
    by_cases hj : j.1 < 1
    · have hfun : (fun a : ℝ =>
          concatVector (d + 1) 1 (by omega)
            (fun _ : Fin 1 =>
              a - Auto.coordinateSum x)
            (eraseVector i x) j) =
          fun a : ℝ => a - Auto.coordinateSum x := by
          funext a
          simp [concatVector, hj]
      rw [hfun]
      exact continuous_id.sub continuous_const
    · simpa [concatVector, hj] using (continuous_const : Continuous fun _ : ℝ =>
        eraseVector i x ⟨j.1 - 1, by omega⟩)
  · apply (isBounded_iff_forall_norm_le (s := Set.range (aux_formPosFiber d F x))).mpr
    let C : ℝ := ∏ i : Fin (d + 1),
      SchwartzMap.seminorm ℝ 0 0 (F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i))
    refine ⟨C, ?_⟩
    rintro z ⟨r, rfl⟩
    unfold aux_formPosFiber
    calc
      ‖∏ i : Fin (d + 1),
          F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
            (concatVector (d + 1) 1 (by omega)
              (fun _ : Fin 1 =>
                r - Auto.coordinateSum x)
              (eraseVector i x))‖ ≤
          ∏ i : Fin (d + 1),
            ‖F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
              (concatVector (d + 1) 1 (by omega)
                (fun _ : Fin 1 =>
                  r - Auto.coordinateSum x)
                (eraseVector i x))‖ := Finset.norm_prod_le _ _
      _ ≤ C := by
        dsimp [C]
        apply Finset.prod_le_prod
        · intro i _
          exact norm_nonneg (F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
            (concatVector (d + 1) 1 (by omega)
              (fun _ : Fin 1 =>
                r - Auto.coordinateSum x)
              (eraseVector i x)))
        · intro i _
          exact
            (F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)).norm_le_seminorm ℝ _
end Auto
