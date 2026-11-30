-- Prove2me | solution 1 for CommThresholdPR.StrongConverse.threshold_basic_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:37:58.859683+00:00
-- url     : https://prove2.me/submissions/6c317a37-df71-4b93-b463-326ac40d8748

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto

-- ===== inlined module Basic =====

/-! # CT.Basic — elementary facts used by the final assembly (owner: fork PROTO)
Published on the platform as child theorem `CommThresholdPR.StrongConverse.threshold_basic_facts`. -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution (g : TotalRelation X Y A B) (μ : PMF (X × Y))
    (R : ℝ) (hR : 0 ≤ R) (hbelow : R < informationComplexity g μ 0) :
    1 ≤ logOutput A B ∧ errorAtRate g μ R ≤ 1 := by
  classical
  obtain ⟨a0⟩ := (inferInstance : Nonempty A)
  obtain ⟨b0⟩ := (inferInstance : Nonempty B)
  set π0 := (DecisionTree.leaf (fun _ : X => a0) (fun _ : Y => b0) : DecisionTree X Y A B).protocol
  have hinfo0 : π0.info μ = 0 :=
    info_eq_zero_of_cost_eq_zero π0 (leaf_protocol_cost _ _) μ
  constructor
  · by_contra hlt
    push Not at hlt
    have hcard : Fintype.card A * Fintype.card B < 2 := by
      by_contra hge
      push Not at hge
      have h2 : (2 : ℝ) ≤ ((Fintype.card A * Fintype.card B : ℕ) : ℝ) := by exact_mod_cast hge
      have : (1 : ℝ) ≤ logOutput A B := by
        unfold logOutput
        rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
      linarith
    have hA : Fintype.card A = 1 := by
      have := Fintype.card_pos (α := A); have := Fintype.card_pos (α := B)
      nlinarith
    have hB : Fintype.card B = 1 := by
      have := Fintype.card_pos (α := A); have := Fintype.card_pos (α := B)
      nlinarith
    have hsA : ∀ a : A, a = a0 := fun a => Fintype.card_le_one_iff.1 hA.le a a0
    have hsB : ∀ b : B, b = b0 := fun b => Fintype.card_le_one_iff.1 hB.le b b0
    have herr : protocolError g μ π0 = 0 := by
      rw [leaf_protocol_error, prob_eq_one_of_forall]
      · ring
      · intro xy _
        obtain ⟨a, b, hab⟩ := g.total xy.1 xy.2
        rw [hsA a, hsB b] at hab; exact hab
    have hIC : informationComplexity g μ 0 ≤ 0 := by
      unfold informationComplexity operationalInf
      split_ifs with h
      · exact csInf_le h.2 ⟨π0, herr.le, hinfo0.symm⟩
      · exact le_rfl
    linarith
  · unfold errorAtRate operationalInf
    split_ifs with h
    · exact (csInf_le h.2 ⟨π0, hinfo0.le.trans hR, rfl⟩).trans (protocolError_le_one _ _ _)
    · exact zero_le_one

