-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuDsDer.dR_dW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:26.697443+00:00
-- url     : https://prove2.me/submissions/11e9ecd6-7b43-4d85-961c-d84a459c1a41

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_81.hex_dd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DerivedSeriesDerivation
import Theorems.hex_1d.hex_b3.Thm_GlobalTheory_CompanionTheory_BmuDsDer_dR_dL
import Theorems.hex_8e.hex_03.Thm_GlobalTheory_CompanionTheory_BmuDsDer_contDiff_mulR
import Theorems.hex_39.hex_d9.Thm_GlobalTheory_CompanionTheory_BmuDsDer_contDiff_dW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuDsDer
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
namespace GlobalTheory.CompanionTheory.BmuDsDer
theorem _root_.solution {b : Mat n → Mat n} (hb : ContDiff ℝ ∞ b) {Φ : Mat n × Mat n → H} (hΦ : ContDiff ℝ ∞ Φ) :
    ∀ W, dR b (dW W Φ) = dW W (dR b Φ) := by
  intro W
  induction W with
  | nil => rfl
  | cons Y W ih =>
    show dR b (dL (fun g => g * Y) (dW W Φ)) = dL (fun g => g * Y) (dW W (dR b Φ))
    rw [dR_dL (contDiff_mulR Y) hb (contDiff_dW hΦ W), ih]
end GlobalTheory.CompanionTheory.BmuDsDer
