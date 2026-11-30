-- Prove2me | solution 1 for OAI.Problem346.firstLabel_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T17:42:52.485607+00:00
-- url     : https://prove2.me/submissions/e74cb7a2-f210-4fa8-9356-8b3cc134b756

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/FoulkesHowe/FirstCounts.lean:L100-L122
-- (upload_full_project.md Phase 4): solution for node OAI.Problem346.firstLabel_step. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_54.hex_e1.Def_FoulkesHowe
import Definitions.hex_b5.hex_6f.Def_OAI_RepresentationTheory_FoulkesHowe_Model
import Definitions.hex_a4.hex_38.Def_OAI_RepresentationTheory_FoulkesHowe_DegreeOne
import Definitions.hex_ee.hex_a2.Def_OAI_RepresentationTheory_FoulkesHowe_Functoriality
import Definitions.hex_01.hex_76.Def_OAI_RepresentationTheory_FoulkesHowe_LinearCase
import Definitions.hex_05.hex_48.Def_OAI_RepresentationTheory_FoulkesHowe_PermanentPairing
import Definitions.hex_d3.hex_9a.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricLift
import Definitions.hex_51.hex_30.Def_OAI_RepresentationTheory_FoulkesHowe_AlgebraEvaluation
import Definitions.hex_20.hex_be.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricDual
import Definitions.hex_42.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_TensorPresentation
import Definitions.hex_04.hex_d9.Def_OAI_RepresentationTheory_FoulkesHowe_FiniteDimension
import Definitions.hex_66.hex_4a.Def_OAI_RepresentationTheory_FoulkesHowe_MonomialMultilinear
import Definitions.hex_4c.hex_0e.Def_OAI_RepresentationTheory_FoulkesHowe_Spanning
import Definitions.hex_f9.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Actions
import Definitions.hex_e5.hex_3e.Def_OAI_RepresentationTheory_FoulkesHowe_Naturality
import Definitions.hex_9a.hex_6a.Def_OAI_RepresentationTheory_FoulkesHowe_DualEmbedding
import Definitions.hex_21.hex_9c.Def_OAI_RepresentationTheory_FoulkesHowe_PairingConstruction
import Definitions.hex_53.hex_67.Def_OAI_RepresentationTheory_FoulkesHowe_FoulkesMultilinear
import Definitions.hex_a7.hex_a8.Def_OAI_RepresentationTheory_FoulkesHowe_CanonicalMap
import Definitions.hex_21.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Multiplication
import Definitions.hex_b0.hex_26.Def_OAI_RepresentationTheory_FoulkesHowe_VanishingInduction
import Definitions.hex_b5.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_DiagonalCoefficient
import Definitions.hex_cc.hex_74.Def_OAI_RepresentationTheory_FoulkesHowe_FirstLabels
import Definitions.hex_a4.hex_82.Def_OAI_RepresentationTheory_FoulkesHowe_FlattenedForm
import Definitions.hex_e2.hex_d4.Def_OAI_RepresentationTheory_FoulkesHowe_MultilinearPolynomial
import Definitions.hex_d0.hex_5a.Def_OAI_RepresentationTheory_FoulkesHowe_BlockWeight
import Definitions.hex_c9.hex_f1.Def_OAI_RepresentationTheory_FoulkesHowe_FirstPolynomial
import Definitions.hex_cd.hex_c5.Def_OAI_RepresentationTheory_FoulkesHowe_PolynomialShift
import Definitions.hex_35.hex_eb.Def_OAI_RepresentationTheory_FoulkesHowe_FirstCounts

-- ---- from OAI.RepresentationTheory.FoulkesHowe.FirstCounts ----
namespace OAI

open scoped BigOperators

namespace Problem346

theorem firstLabel_step (r m k : ℕ) (hk : k < m) :
    firstLabel r m (k + 1) = Function.update (firstLabel r m k)
      (0, ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_add_left m r)⟩) (some (some ⟨k, hk⟩)) := by
  classical
  funext p
  rcases p with ⟨i, j⟩
  by_cases hi : i = 0
  · subst i
    by_cases hj : j.val = k
    · have hjeq : j = (⟨k, Nat.lt_of_lt_of_le hk (Nat.le_add_left m r)⟩ : Fin (r + m)) := Fin.ext hj
      rw [hjeq]
      simp [firstLabel, hk]
    · have hp : ((0 : Fin (r + 1)), j) ≠ (0, (⟨k, Nat.lt_of_lt_of_le hk (Nat.le_add_left m r)⟩ : Fin (r + m))) := by
        intro h
        exact hj (congrArg (fun p : Fin (r + 1) × Fin (r + m) => p.2.val) h)
      rw [Function.update_of_ne hp]
      have hlt : j.val < k + 1 ↔ j.val < k := by omega
      simp only [firstLabel_zero, hlt]
  · have hp : (i, j) ≠ (0, (⟨k, Nat.lt_of_lt_of_le hk (Nat.le_add_left m r)⟩ : Fin (r + m))) := by
      intro h
      exact hi (congrArg Prod.fst h)
    rw [Function.update_of_ne hp]
    simp [firstLabel, hi]

end Problem346

end OAI

-- ---- platform node ----
open OAI OAI.Problem346
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.Problem346.firstLabel_step := @_root_.OAI.Problem346.firstLabel_step
