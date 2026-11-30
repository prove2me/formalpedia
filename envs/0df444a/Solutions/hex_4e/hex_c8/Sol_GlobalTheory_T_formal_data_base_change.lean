-- Prove2me | solution 1 for GlobalTheory.T.formal_data_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:15:33.275264+00:00
-- url     : https://prove2.me/submissions/b4defe11-bbc5-4691-a3b7-8d6640389fa6

import Mathlib
import Definitions.hex_8d.hex_de.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalDataBaseChange
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_9d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalDataBaseChangeStatement
import Theorems.hex_02.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_Conj_map_mats_baseChange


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
theorem _root_.solution : ∀ (R R₂ : Type) [CommRing R] [CommRing R₂] (f : R →+* R₂) (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (B₂ : FB R₂ d O), IsMapOf f B B₂ → (∀ a, rho B₂ a = (rho B a).map f ∧ bil (B₂.ad a) 1 1 = (bil (B.ad a) 1 1).map f) ∧ bil B₂.sy 1 1 = (bil B.sy 1 1).map f ∧ ∀ p, hw B₂ p = (hw B p).map f ∧ am B₂ p = (am B p).map f := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Conj.map_mats_baseChange | exact GlobalTheory.CompanionTheory.Ar.Conj.map_mats_baseChange | (intros; apply GlobalTheory.CompanionTheory.Ar.Conj.map_mats_baseChange <;> assumption)
end _root_.GlobalTheory.T
