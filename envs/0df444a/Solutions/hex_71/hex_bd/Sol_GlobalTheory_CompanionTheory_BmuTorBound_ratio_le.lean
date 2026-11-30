-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuTorBound.ratio_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:08:34.934047+00:00
-- url     : https://prove2.me/submissions/ed63c2ba-b2a3-401a-920c-fc352cf3d8d5

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_4d.hex_2d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TorBound
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_CompanionTheory_BmuTorBound_step_le
import Theorems.hex_6e.hex_8f.Thm_GlobalTheory_CompanionTheory_BmuTorBound_chain_le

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
    (ha : ∀ a : Fin r, d (eI k r a) ≤ M * d (nxt k r a)) (i j : Fin (2 * r + k + 1)) (h : ¬ up k r i j) :
    d j ≤ M ^ (2 * r + k + 1) * d i := by
  by_cases hij : i < j
  · have hi : ¬ outer k r i := fun h' => h ⟨hij, Or.inl h'⟩
    have hj : ¬ outer k r j := fun h' => h ⟨hij, Or.inr h'⟩
    rw [hd.2.2.1 i hi, hd.2.2.1 j hj, mul_one]
    exact one_le_pow₀ hM
  · have hji : j.val ≤ i.val := by
      have := not_lt.mp hij
      exact this
    have hc := chain_le d M hM (step_le k r d M hd hM ha) j.val (i.val - j.val) (by have := i.2; omega)
    have e : (⟨j.val + (i.val - j.val), by have := i.2; omega⟩ : Fin (2 * r + k + 1)) = i :=
      Fin.ext (by simp only; omega)
    rw [e] at hc
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ (hd.1 i).le)
    exact pow_le_pow_right₀ hM (by have := i.2; omega)
end GlobalTheory.CompanionTheory.BmuTorBound
