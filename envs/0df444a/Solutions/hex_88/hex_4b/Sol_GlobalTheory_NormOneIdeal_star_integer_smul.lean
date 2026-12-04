-- Prove2me | solution 1 for GlobalTheory.NormOneIdeal.star_integer_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:24:29.848386+00:00
-- url     : https://prove2.me/submissions/355caafa-0b2b-4fa2-abfb-98b38136659e

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open GlobalTheory GlobalTheory.NormOneIdeal
namespace GlobalTheory.NormOneIdeal
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] (a : 𝓞 E) :
    ∃ b : 𝓞 E, (b : E) = star (a : E) := by
  refine ⟨⟨star (a : E), ?_⟩, rfl⟩
  have h : IsIntegral ℤ (a : E) := a.isIntegral_coe
  exact h.map (starRingEnd E).toIntAlgHom
end GlobalTheory.NormOneIdeal
