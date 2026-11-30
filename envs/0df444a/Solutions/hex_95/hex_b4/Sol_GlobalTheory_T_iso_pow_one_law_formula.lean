-- Prove2me | solution 1 for GlobalTheory.T.iso_pow_one_law_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:36:46.773303+00:00
-- url     : https://prove2.me/submissions/3fa28f58-3e0f-49f6-86eb-65419659390a

import Mathlib
import Definitions.hex_e1.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsoPowOneLawFormula
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_78.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsoPowOneLawFormulaStatement
import Theorems.hex_c0.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Conj_iso_pow_one_law


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (B₂ : FB R d O) (φ ψ : Pt R 1 d) (lam : PS R 2 d) (n : ℕ), IsIso B B₂ φ ψ lam → pow1 B₂ n * ev (n := 2) ![comp1 (B₂.A.act (n : O)) (pt R d 0), pt R d 1] lam = lam ^ n * ev (n := 2) ![comp1 φ (pt R d 0), comp1 φ (pt R d 1)] (pow1 B n) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Conj.iso_pow_one_law | exact GlobalTheory.CompanionTheory.Ar.Conj.iso_pow_one_law | (intros; apply GlobalTheory.CompanionTheory.Ar.Conj.iso_pow_one_law <;> assumption)
end _root_.GlobalTheory.T
