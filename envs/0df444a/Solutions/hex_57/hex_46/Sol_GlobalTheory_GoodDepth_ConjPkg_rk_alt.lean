-- Prove2me | solution 1 for GlobalTheory.GoodDepth.ConjPkg.rk_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:06:26.027084+00:00
-- url     : https://prove2.me/submissions/944ffcd5-5707-4658-af68-f321165e1c18

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
open GlobalTheory GlobalTheory.GoodDepth GlobalTheory.GoodDepth.ConjPkg
namespace GlobalTheory.GoodDepth.ConjPkg
theorem _root_.solution {C : Type} [Field C] {V : VF C} {I J : Fin 2 → Type} [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
    (X : RowData C V 2 I J) (h : X.Alt) : X.big 0 0 ∧ X.rkF 0 0 = X.n + X.j ∧ X.rkF 0 1 = X.j' := by
  have h0 : X.big 0 0 := (h.2 0).2 (by decide)
  have h1 : ¬ X.big 0 1 := fun hb => absurd ((h.2 1).1 hb) (by decide)
  exact ⟨h0, X.rk_big 0 0 h0, X.rk_small 0 1 h1⟩
end GlobalTheory.GoodDepth.ConjPkg
