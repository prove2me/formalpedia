-- Prove2me | solution 1 for GlobalTheory.CountSteps.step_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:11:45.41113+00:00
-- url     : https://prove2.me/submissions/8a106e0d-cf64-4ec5-b8a1-536bc8d18d14

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Theorems.hex_e3.hex_45.Thm_Formalism_HN_hnStep_spec
import Theorems.hex_43.hex_d1.Thm_Formalism_HN_muChar
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory GlobalTheory.CountSteps
variable {R V E : Type} [Ring R] [AddCommGroup V] [Module R V] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ρ : V →+ E} {L : Submodule R V}
namespace GlobalTheory.CountSteps
theorem _root_.solution (hL : IsLat ρ L) (h0 : L ≠ ⊥) (θ : ℝ) : hnStep ρ L θ = ⊥ ↔ muMax ρ L < θ := by
  obtain ⟨hsat, hmin, hcont, -⟩ := hnStep_spec R V E ρ L hL θ
  obtain ⟨hsub, -, -, hrk0, -, -, -, -⟩ := satBasic R V E ρ L hL
  obtain ⟨hmaxL, -, ⟨N, hNsat, hN0, hNslope⟩, -, -⟩ := muChar R V E ρ L hL h0
  have hdegL : ∀ S : Submodule R V, S ≤ L → deg ρ S ≤ muMax ρ L * rk ρ S := (hmaxL _).1 le_rfl
  constructor
  · intro hbot
    by_contra hcon
    push Not at hcon

    have hNL : N ≤ L := hNsat.1
    obtain ⟨-, hminN, -, -, -⟩ := muChar R V E ρ N (hsub N hNL) hN0
    have hrkpos : (0 : ℝ) < rk ρ N := by
      have : rk ρ N ≠ 0 := fun h => hN0 ((hrk0 N hNL).1 h)
      exact_mod_cast Nat.pos_of_ne_zero this
    have hdegN : deg ρ N = muMax ρ L * rk ρ N := by
      have e : slope ρ N = deg ρ N / rk ρ N := rfl
      rw [e, div_eq_iff hrkpos.ne'] at hNslope
      exact hNslope
    have hmm : muMax ρ L ≤ muMin ρ N := (hminN _).2 fun S hS => by
      have := hdegL S (hS.trans hNL)
      rw [mul_sub, ← hdegN]
      linarith
    have hle := hcont N hNL hN0 (hcon.trans hmm)
    rw [hbot] at hle
    exact hN0 (le_bot_iff.mp hle)
  · intro hlt
    by_contra hne
    have hH := hmin hne
    have hHL : hnStep ρ L θ ≤ L := hsat.1
    obtain ⟨hmaxH, -, -, hm1, hm2⟩ := muChar R V E ρ _ (hsub _ hHL) hne
    have : muMax ρ (hnStep ρ L θ) ≤ muMax ρ L :=
      (hmaxH _).2 fun S hS => hdegL S (hS.trans hHL)
    linarith
end GlobalTheory.CountSteps
