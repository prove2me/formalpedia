-- Prove2me | solution 1 for GlobalTheory.PerVol.volume_per_image_Icc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:20.368483+00:00
-- url     : https://prove2.me/submissions/d69198b1-ac4f-4dce-af51-d4efcc91520b

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary
import Theorems.hex_4a.hex_3e.Thm_GlobalTheory_PerVol_reIm_mp
import Theorems.hex_be.hex_a0.Thm_GlobalTheory_PerVol_reIm_injective
import Theorems.hex_6f.hex_21.Thm_GlobalTheory_PerVol_reIm_per
import Theorems.hex_29.hex_85.Thm_GlobalTheory_PerVol_det_perMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
noncomputable section
open GlobalTheory GlobalTheory.PerVol
namespace GlobalTheory.PerVol
theorem _root_.solution {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) :
    volume (per τ0 '' Set.Icc (0 : Fl g) 1) = ENNReal.ofReal |(τ0.map Complex.im).det| := by
  set L : Fl g →ₗ[ℝ] Fl g := Matrix.toLin' (perMat τ0)
  have hset : per τ0 '' Set.Icc (0 : Fl g) 1 = reIm ⁻¹' (L '' Set.Icc (0 : Fl g) 1) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (reIm_per τ0 x).symm⟩
    · rintro ⟨x, hx, hxz⟩
      refine ⟨x, hx, reIm_injective ?_⟩
      rw [reIm_per]
      exact hxz
  have hmeas : MeasurableSet (L '' Set.Icc (0 : Fl g) 1) :=
    (isCompact_Icc.image (LinearMap.continuous_of_finiteDimensional L)).measurableSet
  rw [hset, reIm_mp.measure_preimage hmeas.nullMeasurableSet,
    MeasureTheory.Measure.addHaar_image_linearMap, Real.volume_Icc_pi]
  simp [L, LinearMap.det_toLin', det_perMat]
end GlobalTheory.PerVol
