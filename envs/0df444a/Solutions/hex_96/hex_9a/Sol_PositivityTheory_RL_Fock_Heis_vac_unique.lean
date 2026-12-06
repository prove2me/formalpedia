-- Prove2me | solution 1 for PositivityTheory.RL.Fock.Heis.vac_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:17:22.825992+00:00
-- url     : https://prove2.me/submissions/a592c67f-eefb-4811-b42d-fa9704349607

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_b0.hex_6e.Thm_PositivityTheory_RL_Fock_Heis_exists_vac
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L) [FiniteDimensional ℝ V]
variable {H}
variable (H)
theorem solution {f g : 𝓢(V, ℂ)} (hf : H.Vac f) (hg : H.Vac g) (h0 : g ≠ 0) : ∃ z : ℂ, f = z • g := by
  obtain ⟨G, -, -, h⟩ := H.exists_vac
  obtain ⟨a, rfl⟩ := h f hf
  obtain ⟨b, rfl⟩ := h g hg
  have hb : b ≠ 0 := fun e => h0 (by rw [e, zero_smul])
  exact ⟨a / b, by rw [smul_smul, div_mul_cancel₀ _ hb]⟩
