-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuDecomp.uni_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:43.652373+00:00
-- url     : https://prove2.me/submissions/696c275c-bfb8-4e6b-ab2b-bf3941be1bbc

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_1f.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DecompositionOfIwasawaLeviCartan
import Theorems.hex_1e.hex_77.Thm_GlobalTheory_CompanionTheory_BmuDecomp_iso_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.Bmu
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuDecomp
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.BmuDecomp
theorem _root_.solution {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) :
    (P * Q)ᴴ * (P * Q) = 1 := by
  have := iso_mul (A := 1) (B := 1) (C := 1) (P := P) (Q := Q) (by simpa using hP) (by simpa using hQ)
  simpa only [Matrix.mul_one] using this
end GlobalTheory.CompanionTheory.BmuDecomp
