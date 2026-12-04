-- Prove2me | solution 1 for GlobalTheory.T.mem_vanishing_ideal_iff_kills_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:09:06.544898+00:00
-- url     : https://prove2.me/submissions/8d50a378-a093-4d30-a23a-8c6c83ae084c

import Mathlib
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_c8.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsFormStatement
import Theorems.hex_d7.hex_eb.Thm_GlobalTheory_CompanionTheory_GE_mem_vanIdeal_iff_killsForm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}} (φ : Y ⟶ PSpace R N) (n : ℕ)
    (f : MvPolynomial (Fin (N + 1)) R) (hf : f.IsHomogeneous n), f ∈ vanIdeal φ ↔ KillsForm φ n f hf := by
  first | exact @GlobalTheory.CompanionTheory.GE.mem_vanIdeal_iff_killsForm | exact GlobalTheory.CompanionTheory.GE.mem_vanIdeal_iff_killsForm | (intros; apply GlobalTheory.CompanionTheory.GE.mem_vanIdeal_iff_killsForm <;> assumption)
end _root_.GlobalTheory.T
