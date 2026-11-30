-- Prove2me | solution 1 for GlobalTheory.FullRankTest.fullRk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:18:48.607137+00:00
-- url     : https://prove2.me/submissions/42e966c3-704f-41e9-8c9c-a96b0ac86821

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Theorems.hex_93.hex_2b.Thm_GlobalTheory_FullRankTest_clause_two
import Theorems.hex_c9.hex_cc.Thm_GlobalTheory_FullRankTest_span_A_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.FullRankTest
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace GlobalTheory.FullRankTest
theorem _root_.solution (E : ExpDat Y) (i : X.Tw) (j : ℕ) (b : Bool) :
    FullRk Y E i j b (SgJ Y E i j b) ↔
      V0 Y i j b ≤ Submodule.span (FractionRing (X.O i)) (eTh Y i j b (SgJ Y E i j b) : Set (Y.Fm i j b)) := by
  unfold FullRk eTh
  rw [← span_A_eq]
  refine ⟨fun h => h.2.2.ge, fun h => ⟨subset_rfl, clause_two Y E i j b subset_rfl,
    le_antisymm (Submodule.span_le.2 (clause_two Y E i j b subset_rfl)) h⟩⟩
end GlobalTheory.FullRankTest
