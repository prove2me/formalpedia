-- Prove2me | solution 1 for Auto.aux_formPos_tensorSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:57.177368+00:00
-- url     : https://prove2.me/submissions/287fd17f-7c33-4b1a-89cc-9d238049f6a4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_bf.hex_3c.Thm_Auto_formPos
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (psi : ℝ → ℝ)
    (hpsi : MemW0 psi) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    0 ≤ prismForm n 1 (by omega) hn
      (fun u ↦ psi (u.1 0) * psi (u.2 0)) (fun i x ↦ F i x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector 1)) :=
    isAddHaarMeasure_volume_pi (Fin 1)
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector 1 × RealVector 1)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let e : RealVector 1 ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)
  let E : (RealVector 1 × RealVector 1) ≃L[ℝ] (ℝ × ℝ) := e.prodCongr e
  have htensor : MemW0 (tensorSquare psi) := aux_memW0_tensorSquare psi hpsi
  have hPsi : MemW0 (fun u : RealVector 1 × RealVector 1 => psi (u.1 0) * psi (u.2 0)) := by
    have hraw := aux_memW0_comp_continuousLinearEquiv htensor E
    convert hraw using 1
    funext u
    simp [E, e, tensorSquare]
  apply formPos hn _ hPsi ?_ F
  intro g _
  let e1 : RealVector 1 ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  let E1 : (RealVector 1 × RealVector 1) ≃ᵐ (ℝ × ℝ) := e1.prodCongr e1
  have he1 : MeasurePreserving e1 volume volume := by
    simpa [e1] using volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
  have hE1 : MeasurePreserving E1 volume volume := by
    change MeasurePreserving (Prod.map e1 e1) volume volume
    simpa only [Measure.volume_eq_prod] using he1.prod he1
  let a : ℝ → ℝ := fun r => g r * psi r
  calc
    (∫ u : RealVector 1 × RealVector 1,
        g (u.1 0) * g (u.2 0) * (psi (u.1 0) * psi (u.2 0))) =
        ∫ u : RealVector 1 × RealVector 1, a ((E1 u).1) * a ((E1 u).2) := by
          apply integral_congr_ae
          filter_upwards [] with u
          rw [show E1 u = (u.1 0, u.2 0) by rfl]
          dsimp [a]
          ring
    _ = ∫ q : ℝ × ℝ, a q.1 * a q.2 :=
      hE1.integral_comp' (fun q : ℝ × ℝ => a q.1 * a q.2)
    _ = (∫ r : ℝ, a r) ^ 2 := by
      rw [show (∫ q : ℝ × ℝ, a q.1 * a q.2) =
          (∫ r : ℝ, a r) * ∫ r : ℝ, a r by
            simpa only [Measure.volume_eq_prod] using integral_prod_mul a a]
      ring
    _ ≥ 0 := sq_nonneg _
end Auto
