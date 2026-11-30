-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_patterns_rademacher_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:16:00.903649+00:00
-- url     : https://prove2.me/submissions/92035014-e254-4afe-9837-3b493fd28a4e

import Mathlib
import Definitions.hex_d2.hex_88.Def_FoundationsML_MultiClass_ThresholdTree
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Theorems.hex_10.hex_7a.Thm_FoundationsML_MultiClass_binary_class_rademacher_le_sqrt_log_patterns

open FoundationsML.MultiClass

namespace TTRAux

variable {m d : ℕ}

/-- discretized threshold: the sample point with the largest coordinate value `≤ a`, if any -/
noncomputable def q (S : Fin m → (Fin d → ℝ)) (i : Fin d) (a : ℝ) : Option (Fin m) := by
  classical
  exact if h : ((Finset.univ : Finset (Fin m)).filter (fun j => S j i ≤ a)).Nonempty then
    some (Classical.choose (Finset.exists_max_image _ (fun j => S j i) h)) else none

lemma q_spec (S : Fin m → (Fin d → ℝ)) (i : Fin d) (a : ℝ) (j : Fin m) :
    S j i ≤ a ↔ (match q S i a with | none => False | some k => S j i ≤ S k i) := by
  classical
  unfold q
  split_ifs with h
  · have hc := Classical.choose_spec (Finset.exists_max_image _ (fun j => S j i) h)
    set k := Classical.choose (Finset.exists_max_image _ (fun j => S j i) h)
    have hk : S k i ≤ a := by simpa using hc.1
    simp only
    constructor
    · intro hj; exact hc.2 j (by simpa using hj)
    · intro hj; exact hj.trans hk
  · simp only [iff_false]
    intro hj; exact h ⟨j, by simpa using hj⟩

noncomputable def disc (S : Fin m → (Fin d → ℝ)) :
    ThresholdTree d Bool → List (Bool ⊕ (Fin d × Option (Fin m)))
  | .leaf b => [Sum.inl b]
  | .node i a l r => Sum.inr (i, q S i a) :: (disc S l ++ disc S r)

lemma disc_length (S : Fin m → (Fin d → ℝ)) (t : ThresholdTree d Bool) :
    (disc S t).length + 1 = 2 * t.leafPaths.length := by
  induction t with
  | leaf b => simp [disc, ThresholdTree.leafPaths]
  | node i a l r ihl ihr =>
    simp only [disc, ThresholdTree.leafPaths, List.length_cons, List.length_append,
      List.length_map]
    omega

lemma disc_prefix (S : Fin m → (Fin d → ℝ)) (t : ThresholdTree d Bool) :
    ∀ (t' : ThresholdTree d Bool) (l l' : List (Bool ⊕ (Fin d × Option (Fin m)))),
      disc S t ++ l = disc S t' ++ l' →
      (∀ j, t.predict (S j) = t'.predict (S j)) ∧ l = l' := by
  induction t with
  | leaf b =>
    intro t' l l' h
    cases t' with
    | leaf b' =>
      simp only [disc, List.cons_append, List.nil_append, List.cons.injEq, Sum.inl.injEq] at h
      exact ⟨fun j => by simp [ThresholdTree.predict, h.1], h.2⟩
    | node i' a' l1 r1 => simp [disc] at h
  | node i a l r ihl ihr =>
    intro t' l0 l0' h
    cases t' with
    | leaf b' => simp [disc] at h
    | node i' a' l1 r1 =>
      simp only [disc, List.cons_append, List.cons.injEq, List.append_assoc, Sum.inr.injEq,
        Prod.mk.injEq] at h
      obtain ⟨⟨hi, hq⟩, h2⟩ := h
      obtain ⟨hl, h3⟩ := ihl l1 _ _ h2
      obtain ⟨hr, h4⟩ := ihr r1 _ _ h3
      refine ⟨fun j => ?_, h4⟩
      subst hi
      have hiff : S j i ≤ a ↔ S j i ≤ a' := by
        rw [q_spec S i a j, q_spec S i a' j, hq]
      simp only [ThresholdTree.predict]
      by_cases hja : S j i ≤ a
      · rw [if_pos hja, if_pos (hiff.1 hja)]; exact hr j
      · rw [if_neg hja, if_neg (fun h' => hja (hiff.2 h'))]; exact hl j

end TTRAux

open TTRAux in
open Finset in
theorem solution {m d n : ℕ} (hm : 0 < m) (S : Fin m → (Fin d → ℝ)) :
    let H : Set ((Fin d → ℝ) → ℝ) := {g | ∃ t : ThresholdTree d Bool,
      t.leafPaths.length ≤ n + 1 ∧ g = fun x => if t.predict x then (1 : ℝ) else -1}
    (∃ P : Finset (Fin m → ℝ), P.card ≤ (d * (m + 1) + 3) ^ (2 * n + 1) ∧
      (∀ g ∈ H, (fun i => g (S i)) ∈ P) ∧ ∀ v ∈ P, ∀ i, v i = 1 ∨ v i = -1) ∧
    EmpiricalRademacherComplexity H S ≤
      Real.sqrt (2 * (2 * n + 1) * Real.log (d * (m + 1) + 3) / m) := by
  classical
  intro H
  set T : Finset (Fin m → Bool) := univ.filter (fun v => ∃ t : ThresholdTree d Bool,
    t.leafPaths.length ≤ n + 1 ∧ v = fun j => t.predict (S j)) with hT
  set P : Finset (Fin m → ℝ) := T.image (fun v => fun i => if v i then (1 : ℝ) else -1) with hP
  -- counting the patterns
  have hTcard : T.card ≤ (d * (m + 1) + 3) ^ (2 * n + 1) := by
    have hex : ∀ v : T, ∃ t : ThresholdTree d Bool,
        t.leafPaths.length ≤ n + 1 ∧ v.1 = fun j => t.predict (S j) := by
      rintro ⟨v, hv⟩; simpa [hT] using hv
    choose tr htr hv using hex
    let f : T → (Fin (2 * n + 1) → Option (Bool ⊕ (Fin d × Option (Fin m)))) :=
      fun v k => (disc S (tr v))[k.val]?
    have hf : Function.Injective f := by
      intro v1 v2 h12
      have hlen : ∀ v, (disc S (tr v)).length ≤ 2 * n + 1 := by
        intro v; have := disc_length S (tr v); have := htr v; omega
      have henc : disc S (tr v1) = disc S (tr v2) := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < 2 * n + 1
        · exact congrFun h12 ⟨i, hi⟩
        · have l1 := hlen v1; have l2 := hlen v2
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      have hpred := (disc_prefix S (tr v1) (tr v2) [] [] (by simpa using henc)).1
      apply Subtype.ext
      rw [hv v1, hv v2]; funext j; exact hpred j
    have := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_option, Fintype.card_sum,
      Fintype.card_bool, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin] at this
    calc T.card ≤ (2 + d * (m + 1) + 1) ^ (2 * n + 1) := this
      _ = (d * (m + 1) + 3) ^ (2 * n + 1) := by ring_nf
  have hPcard : P.card ≤ (d * (m + 1) + 3) ^ (2 * n + 1) := card_image_le.trans hTcard
  have hmem : ∀ g ∈ H, (fun i => g (S i)) ∈ P := by
    rintro g ⟨t, ht, rfl⟩
    rw [hP, mem_image]
    exact ⟨fun j => t.predict (S j), by simp only [hT, mem_filter, mem_univ, true_and]; exact ⟨t, ht, rfl⟩, rfl⟩
  have hpm : ∀ v ∈ P, ∀ i, v i = 1 ∨ v i = -1 := by
    intro v hv i
    rw [hP, mem_image] at hv
    obtain ⟨w, _, rfl⟩ := hv
    by_cases hw : w i <;> simp [hw]
  refine ⟨⟨P, hPcard, hmem, hpm⟩, ?_⟩
  have hHne : H.Nonempty := ⟨_, ThresholdTree.leaf true, by simp [ThresholdTree.leafPaths], rfl⟩
  have hmas := binary_class_rademacher_le_sqrt_log_patterns hm H hHne S P hmem hpm
  refine hmas.trans (Real.sqrt_le_sqrt ?_)
  have hPpos : (0 : ℝ) < P.card := by
    obtain ⟨g, hg⟩ := hHne
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem g hg⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  apply div_le_div_of_nonneg_right _ hmR.le
  have hlog : Real.log P.card ≤ (2 * n + 1) * Real.log (d * (m + 1) + 3) := by
    have : ((2 * n + 1 : ℕ) : ℝ) = 2 * n + 1 := by push_cast; ring
    rw [← this, ← Real.log_pow]
    apply Real.log_le_log hPpos
    exact_mod_cast hPcard
  nlinarith
