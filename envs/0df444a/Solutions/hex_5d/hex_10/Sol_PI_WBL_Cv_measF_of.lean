-- Prove2me | solution 1 for PI.WBL.Cv.measF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:53:25.385307+00:00
-- url     : https://prove2.me/submissions/e4987246-5e9c-4b23-bbe6-0c60ca753df9

import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Theorems.hex_3b.hex_11.Thm_PI_WBL_Cv_measurable_minvM
import Theorems.hex_5e.hex_b5.Thm_PI_WBL_Cv_triple_matrix_product_continuous
import Theorems.hex_75.hex_5a.Thm_PI_WBL_Cv_piInv_aesm
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ}
namespace PI.WBL.Cv
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [FiniteDimensional ℂ Wp] {π : Mx k r → (Wp →L[ℂ] Wp)} {μW μN : Measure (Mt k r)} [SigmaFinite μW]
    [SFinite μN]
    (hWr : ∀ h ∈ UWset k r z, MeasurePreserving (fun x : Mt k r => fun i j => (Matrix.of x * h) i j) μW μW)
    (hWi : MeasurePreserving (fun x : Mt k r => fun i j => (Matrix.of x)⁻¹ i j) μW μW)
    (hW0 : μW {x | Matrix.of x ∉ UWset k r z} = 0) (hN0 : μN {x | Matrix.of x ∉ Nset k r} = 0)
    (hNc : ∀ h ∈ UWset k r z, ∀ m ∈ Nset k r,
      MeasurePreserving (fun x : Mt k r => fun i j => (h⁻¹ * Matrix.of x * h * m) i j) μN μN)
    (hNi : ∀ h ∈ UWset k r z,
      MeasurePreserving (fun x : Mt k r => fun i j => (h * (Matrix.of x)⁻¹ * h⁻¹) i j) μN μN)
    (hπc : ∀ x : Wp, ContinuousOn (fun g => π g x) (UWset k r z)) : MeasF z π μW μN := by
  refine ⟨?_, ?_, ?_, piInv_aesm hπc hW0⟩
  · have h1 : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z :=
      Measure.quasiMeasurePreserving_fst.ae (ae_iff.mpr hW0)
    have h2 : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.2 ∈ Nset k r :=
      Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr hN0)
    filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, hp2⟩
  · intro h hh m hm
    exact (hWr h hh).prod (hNc h hh m hm)
  · have hgm : Measurable (Function.uncurry fun (x : Mt k r) (y : Mt k r) =>
        (fun i j => (Matrix.of x * (Matrix.of y)⁻¹ * (Matrix.of x)⁻¹) i j : Mt k r)) := by
      have e : (Function.uncurry fun (x : Mt k r) (y : Mt k r) =>
          (fun i j => (Matrix.of x * (Matrix.of y)⁻¹ * (Matrix.of x)⁻¹) i j : Mt k r)) =
          tripleMatrixProduct ∘ (fun p : Mt k r × Mt k r => (p.1, minvM p.2, minvM p.1)) := by
        funext p
        rfl
      rw [e]
      exact triple_matrix_product_continuous.measurable.comp (measurable_fst.prodMk
        ((measurable_minvM.comp measurable_snd).prodMk (measurable_minvM.comp measurable_fst)))
    have hg : ∀ᵐ x ∂μW, Measure.map (fun (y : Mt k r) =>
        (fun i j => (Matrix.of x * (Matrix.of y)⁻¹ * (Matrix.of x)⁻¹) i j : Mt k r)) μN = μN := by
      filter_upwards [ae_iff.mpr hW0] with x hx
      exact (hNi _ hx).map_eq
    exact hWi.skew_product hgm hg
end PI.WBL.Cv
