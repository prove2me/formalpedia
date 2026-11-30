-- Prove2me | solution 1 for Auto.aux_mToK_tensorSquareExtension_eq_positivity_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:02:49.349216+00:00
-- url     : https://prove2.me/submissions/87b24be5-f20a-4df8-a1d1-f0579fc82bd3

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_68.hex_ea.Thm_Auto_mToK_integrand_memW0
public import Theorems.hex_ff.hex_17.Thm_Auto_aux_memW0_tensorSquareExtensionSucc
public import Theorems.hex_b8.hex_9c.Thm_Auto_aux_measurePreserving_lastFibreEquiv
public import Theorems.hex_e6.hex_ae.Thm_Auto_aux_mToKPoint_erase_last
public import Theorems.hex_c0.hex_df.Thm_Auto_aux_mToKPoint_at_last
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (tildeM : MKernel (d + 1)) (htildeM : MemW0 tildeM)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    mToK (d + 1 + 1) (by omega)
      (tensorSquareExtension (d + 1 + 1) (by omega) (Fin.last (d + 1)) tildeM phi) =
      positivityKernel (d + 1) (mToK (d + 1) (by omega) tildeM) phi
        (Fin.last (d + 1)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector d)) :=
    isAddHaarMeasure_volume_pi (Fin d)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (d + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (d + 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (d + 1 + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (d + 1 + 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector d × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (d + 1) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : NormedSpace ℝ (RealVector (d + 1)) := Pi.normedSpace
  have hM : MemW0
      (tensorSquareExtension (d + 1 + 1) (by omega) (Fin.last (d + 1)) tildeM phi) := by
    have hErase (x : RealVector (d + 1 + 1)) :
        aux_eraseVector (d + 1 + 1) (by omega) (Fin.last (d + 1)) x =
          eraseVector (Fin.last (d + 1)) x := by
      funext a
      simp [aux_eraseVector, eraseVector]
    have h := aux_memW0_tensorSquareExtensionSucc (d + 1) (Fin.last (d + 1))
      tildeM htildeM phi hphi
    change MemW0 (fun y : RealVector (d + 1 + 1) × RealVector (d + 1 + 1) =>
      tildeM (aux_eraseVector (d + 1 + 1) (by omega) (Fin.last (d + 1)) y.1,
        aux_eraseVector (d + 1 + 1) (by omega) (Fin.last (d + 1)) y.2) *
        tensorSquare phi (y.1 (Fin.last (d + 1)), y.2 (Fin.last (d + 1))))
    simpa only [hErase] using h
  funext z
  let e := aux_lastFibreEquiv d z.2
  have hE : MeasurePreserving e
      (volume : Measure (RealVector (d + 1)))
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d))) :=
    aux_measurePreserving_lastFibreEquiv d z.2
  have hEinv := hE.symm e
  let A : RealVector (d + 1) → ℝ := fun p =>
    tensorSquareExtension (d + 1 + 1) (by omega) (Fin.last (d + 1)) tildeM phi
      (mToKPoint (d + 1 + 1) (by omega) z p)
  have hA : Integrable A := by
    have hW := mToK_integrand_memW0 (d + 1 + 1) (d + 1 + 1) (by omega) le_rfl
      (tensorSquareExtension (d + 1 + 1) (by omega) (Fin.last (d + 1)) tildeM phi) hM z
    have hInt := aux_memW0_integrable_of_addHaar
      (E := RealVector (d + 1)) (K := ℝ) hW
    simpa [A] using hInt
  let B : ℝ × RealVector d → ℝ := A ∘ e.symm
  have hB : Integrable B := by
    exact hEinv.integrable_comp_of_integrable hA
  have hB_eq (q : ℝ) (r : RealVector d) :
      B (q, r) =
        tildeM (mToKPoint (d + 1) (by omega)
          (eraseVector (Fin.last (d + 1)) z.1, z.2 - q) r) *
          phi (z.1 (Fin.last (d + 1)) + q) * phi q := by
    change tensorSquareExtension (d + 1 + 1) (by omega) (Fin.last (d + 1)) tildeM phi
      (mToKPoint (d + 1 + 1) (by omega) z (e.symm (q, r))) = _
    have hErase (x : RealVector (d + 1 + 1)) :
        aux_eraseVector (d + 1 + 1) (by omega) (Fin.last (d + 1)) x =
          eraseVector (Fin.last (d + 1)) x := by
      funext a
      simp [aux_eraseVector, eraseVector]
    have herase :
        (eraseVector (Fin.last (d + 1))
            (mToKPoint (d + 1 + 1) (by omega) z (e.symm (q, r))).1,
          eraseVector (Fin.last (d + 1))
            (mToKPoint (d + 1 + 1) (by omega) z (e.symm (q, r))).2) =
          mToKPoint (d + 1) (by omega)
            (eraseVector (Fin.last (d + 1)) z.1, z.2 - q) r := by
      simpa [e] using aux_mToKPoint_erase_last d z q r
    have hat :
        ((mToKPoint (d + 1 + 1) (by omega) z (e.symm (q, r))).1 (Fin.last (d + 1)),
          (mToKPoint (d + 1 + 1) (by omega) z (e.symm (q, r))).2 (Fin.last (d + 1))) =
          (z.1 (Fin.last (d + 1)) + q, q) := by
      simpa [e] using aux_mToKPoint_at_last d z q r
    unfold tensorSquareExtension tensorSquare
    simp only [hErase]
    rw [mul_assoc]
    congr 1
    · exact congrArg tildeM herase
    · exact congrArg (fun y : ℝ × ℝ => phi y.1 * phi y.2) hat
  have hFubini :
      (∫ q : ℝ, ∫ r : RealVector d, B (q, r)) = ∫ qr : ℝ × RealVector d, B qr := by
    simpa only [Measure.volume_eq_prod] using (integral_prod B hB).symm
  change (∫ p : RealVector (d + 1), A p) = ∫ q : ℝ,
    (∫ r : RealVector d,
      tildeM (mToKPoint (d + 1) (by omega)
        (eraseVector (Fin.last (d + 1)) z.1, z.2 - q) r)) *
        phi (z.1 (Fin.last (d + 1)) + q) * phi q
  calc
    (∫ p : RealVector (d + 1), A p) = ∫ p : RealVector (d + 1), B (e p) := by
      apply integral_congr_ae
      filter_upwards [] with p
      change A p = A (e.symm (e p))
      exact (congrArg A (e.left_inv p)).symm
    _ = ∫ qr : ℝ × RealVector d, B qr := hE.integral_comp' B
    _ = ∫ q : ℝ, ∫ r : RealVector d, B (q, r) := hFubini.symm
    _ = ∫ q : ℝ,
        (∫ r : RealVector d,
          tildeM (mToKPoint (d + 1) (by omega)
            (eraseVector (Fin.last (d + 1)) z.1, z.2 - q) r)) *
            phi (z.1 (Fin.last (d + 1)) + q) * phi q := by
      apply integral_congr_ae
      filter_upwards [] with q
      calc
        (∫ r : RealVector d, B (q, r)) = ∫ r : RealVector d,
            tildeM (mToKPoint (d + 1) (by omega)
              (eraseVector (Fin.last (d + 1)) z.1, z.2 - q) r) *
              phi (z.1 (Fin.last (d + 1)) + q) * phi q := by
          apply integral_congr_ae
          filter_upwards [] with r
          exact hB_eq q r
        _ = (∫ r : RealVector d,
            tildeM (mToKPoint (d + 1) (by omega)
              (eraseVector (Fin.last (d + 1)) z.1, z.2 - q) r)) *
              phi (z.1 (Fin.last (d + 1)) + q) * phi q := by
          rw [integral_mul_const, integral_mul_const]
end Auto
