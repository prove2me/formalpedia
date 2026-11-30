-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_mem_openCone_scale_65e5127d5489
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:36.841208+00:00
-- url     : https://prove2.me/submissions/e1be947e-7dfb-40ae-b276-01c46f88464e

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution {r : ℕ} {v : Fin r → F} {N : ℕ} (hN : 0 < N) {u : Fin r → F} (hu : ∀ i, u i = (N : F) * v i) {x : F} :
    x ∈ openCone u ↔ x ∈ openCone v := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i => t i * N, fun i => mul_pos (ht i) hNq, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [hu]
    push_cast
    ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i => t i / N, fun i => div_pos (ht i) hNq, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [hu]
    push_cast
    field_simp
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
