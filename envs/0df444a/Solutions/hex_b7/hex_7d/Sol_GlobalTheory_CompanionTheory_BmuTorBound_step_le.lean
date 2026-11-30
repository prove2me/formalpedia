-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuTorBound.step_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:32:45.122902+00:00
-- url     : https://prove2.me/submissions/5ec91c55-c08e-4157-8680-83ffe48d570f

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_4d.hex_2d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TorBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix CompanionTheory.Bmu Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuTorBound
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.BmuTorBound
theorem _root_.solution (k r : ℕ) (d : Fin (2 * r + k + 1) → ℝ) (M : ℝ) (hd : IsTor k r d) (hM : 1 ≤ M)
    (ha : ∀ a : Fin r, d (eI k r a) ≤ M * d (nxt k r a)) (j : ℕ) (hj : j + 1 < 2 * r + k + 1) :
    d ⟨j, by omega⟩ ≤ M * d ⟨j + 1, hj⟩ := by
  obtain ⟨hpos, hpair, hmid, hf⟩ := hd
  by_cases h1 : j < r
  · exact ha ⟨j, h1⟩
  by_cases h2 : r + k ≤ j
  · have hlt : 2 * r + k - j - 1 < r := by omega
    have h := ha ⟨2 * r + k - j - 1, hlt⟩
    have p1 := hpair ⟨j, by omega⟩ (nxt k r ⟨2 * r + k - j - 1, hlt⟩) (Or.inr h2) (by simp only [nxt]; omega)
    have p2 := hpair ⟨j + 1, hj⟩ (eI k r ⟨2 * r + k - j - 1, hlt⟩) (Or.inr (by simp only; omega))
      (by simp only [eI]; omega)
    have q1 := hpos ⟨j, by omega⟩
    have q2 := hpos ⟨j + 1, hj⟩
    generalize d ⟨j, by omega⟩ = x at *
    generalize d ⟨j + 1, hj⟩ = y at *
    generalize d (nxt k r ⟨2 * r + k - j - 1, hlt⟩) = u at *
    generalize d (eI k r ⟨2 * r + k - j - 1, hlt⟩) = v at *
    calc x = x * y * v := by rw [mul_assoc, p2, mul_one]
      _ ≤ x * y * (M * u) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = M * y * (x * u) := by ring
      _ = M * y := by rw [p1, mul_one]
  have a1 : d ⟨j, by omega⟩ ≤ 1 := by
    by_cases h3 : j = r
    · have : (⟨j, by omega⟩ : Fin (2 * r + k + 1)) = wI k r 0 := Fin.ext (by simp [wI, h3])
      rw [this]; exact hf
    · exact (hmid _ (by simp only [outer]; omega)).le
  have a2 : 1 ≤ d ⟨j + 1, hj⟩ := by
    by_cases h3 : j + 1 = r + k
    · have p := hpair ⟨j + 1, hj⟩ (wI k r 0) (Or.inr (by simp only; omega)) (by simp [wI]; omega)
      have q := hpos ⟨j + 1, hj⟩
      nlinarith
    · exact (hmid _ (by simp only [outer]; omega)).ge
  nlinarith
end GlobalTheory.CompanionTheory.BmuTorBound
