-- Prove2me | solution 1 for OAI.Problem346.multilinear_agreement_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T17:15:08.248121+00:00
-- url     : https://prove2.me/submissions/e5250562-4029-446c-8a6d-513f265ce878

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/FoulkesHowe/SpanningAgreement.lean:L11-L59
-- (upload_full_project.md Phase 4): solution for node OAI.Problem346.multilinear_agreement_of_basis. The node keeps its source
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

-- ---- from OAI.RepresentationTheory.FoulkesHowe.SpanningAgreement ----
namespace OAI

noncomputable section
open scoped BigOperators
open Module

namespace Problem346

/-- Equality on chosen basis generators extends to all generator tuples when each
coordinate of the generator function has a linear extension. -/
theorem multilinear_agreement_of_basis
    {R I W : Type*} [Field R] [Fintype I] [DecidableEq I]
    {M X K : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [AddCommGroup W] [Module R W]
    (s : ∀ i, X i → M i) (B : ∀ i, Basis (K i) R (M i))
    (t : ∀ i, K i → X i) (ht : ∀ i k, s i (t i k) = B i k)
    (F : (∀ i, X i) → W) (G : MultilinearMap R M W)
    (hlinear : ∀ x : ∀ i, X i, ∀ i,
      ∃ L : M i →ₗ[R] W, ∀ y, L (s i y) = F (Function.update x i y))
    (hbase : ∀ k : ∀ i, K i, F (fun i => t i (k i)) = G (fun i => B i (k i))) :
    ∀ x : ∀ i, X i, F x = G (fun i => s i (x i)) := by
  classical
  have aux : ∀ (S : Finset I) (x : ∀ i, X i),
      (∀ i, i ∉ S → ∃ k, x i = t i k) → F x = G (fun i => s i (x i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      choose k hk using fun i => hx i (Finset.notMem_empty i)
      have he : x = fun i => t i (k i) := funext hk
      rw [he, hbase]
      simp only [ht]
    | @insert i S hi ih =>
      intro x hx
      obtain ⟨L, hL⟩ := hlinear x i
      have heq : L = G.toLinearMap (fun j => s j (x j)) i := by
        apply (B i).ext
        intro k
        rw [← ht i k, hL]
        rw [ih (Function.update x i (t i k))]
        · simp only [MultilinearMap.toLinearMap_apply]
          congr 1
          funext j
          by_cases hji : j = i
          · subst j
            simp [ht]
          · simp [Function.update_of_ne hji]
        · intro j hj
          by_cases hji : j = i
          · subst j
            exact ⟨k, by simp⟩
          · obtain ⟨l, hl⟩ := hx j (by simp [hji, hj])
            exact ⟨l, by simpa [Function.update_of_ne hji] using hl⟩
      have h := congrArg (fun L : M i →ₗ[R] W => L (s i (x i))) heq
      simpa only [hL, Function.update_eq_self, MultilinearMap.toLinearMap_apply] using h
  intro x
  exact aux Finset.univ x (by simp)

end Problem346

end

end OAI

-- ---- platform node ----
open OAI OAI.Problem346
open scoped BigOperators
open Module


theorem solution : type_of% @_root_.OAI.Problem346.multilinear_agreement_of_basis := @_root_.OAI.Problem346.multilinear_agreement_of_basis
