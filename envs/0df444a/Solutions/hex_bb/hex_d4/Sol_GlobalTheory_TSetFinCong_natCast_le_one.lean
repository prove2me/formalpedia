-- Prove2me | solution 1 for GlobalTheory.TSetFinCong.natCast_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:53:01.481547+00:00
-- url     : https://prove2.me/submissions/4b7d691f-30e8-4e37-8cd7-9e31040213a6

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteImageHeckeSetSplitPlaceCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
noncomputable section
open GlobalTheory GlobalTheory.TSetFinCong
namespace GlobalTheory.TSetFinCong
theorem _root_.solution {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (N : ℕ) :
    Valued.v (N : v.adicCompletion F) ≤ 1 := by
  induction N with
  | zero => simp
  | succ m ih =>
    push_cast
    exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))
end GlobalTheory.TSetFinCong
