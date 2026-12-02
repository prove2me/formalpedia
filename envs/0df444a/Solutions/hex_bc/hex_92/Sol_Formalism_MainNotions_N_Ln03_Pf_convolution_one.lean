-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.convolution_one
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:35:59.524425+00:00
-- url     : https://prove2.me/submissions/69c58c3d-9427-4d5f-90ec-761910a15fe2

import Definitions.hex_7f.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CvZeroTerm
import Definitions.hex_ff.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PrimitiveRootPowPrime
import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (g : ℤ → M) (k : ℤ) :
    ConvolutionAlt.cv (1 : PowerSeries R) g k = g k  := by
  unfold Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv
  rw [finsum_eq_single _ 0 (fun j hj => by simp [PowerSeries.coeff_one, hj])]
  simp

