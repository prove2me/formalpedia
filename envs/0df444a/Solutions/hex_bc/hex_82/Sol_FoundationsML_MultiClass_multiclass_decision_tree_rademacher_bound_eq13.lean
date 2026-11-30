-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_decision_tree_rademacher_bound_eq13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:09.583214+00:00
-- url     : https://prove2.me/submissions/f41f358f-5484-401c-9c37-54982789dadc

import Mathlib
import Definitions.hex_d2.hex_88.Def_FoundationsML_MultiClass_ThresholdTree
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Theorems.hex_10.hex_7a.Thm_FoundationsML_MultiClass_binary_class_rademacher_le_sqrt_log_patterns

open FoundationsML.MultiClass

namespace KT13Aux

variable {m d : ℕ} {Y : Type}

/-- discretized threshold: the sample point with the largest coordinate value `≤ a`, if any -/
noncomputable def q (xs : Fin m → (Fin d → ℝ)) (i : Fin d) (a : ℝ) : Option (Fin m) := by
  classical
  exact if h : ((Finset.univ : Finset (Fin m)).filter (fun j => xs j i ≤ a)).Nonempty then
    some (Classical.choose (Finset.exists_max_image _ (fun j => xs j i) h)) else none

lemma q_spec (xs : Fin m → (Fin d → ℝ)) (i : Fin d) (a : ℝ) (j : Fin m) :
    xs j i ≤ a ↔ (match q xs i a with | none => False | some k => xs j i ≤ xs k i) := by
  classical
  unfold q
  split_ifs with h
  · have hc := Classical.choose_spec (Finset.exists_max_image _ (fun j => xs j i) h)
    set k := Classical.choose (Finset.exists_max_image _ (fun j => xs j i) h)
    have hk : xs k i ≤ a := by simpa using hc.1
    simp only
    constructor
    · intro hj; exact hc.2 j (by simpa using hj)
    · intro hj; exact hj.trans hk
  · simp only [iff_false]
    intro hj; exact h ⟨j, by simpa using hj⟩

/-- discretized label: the first sample index carrying label `y`, if any -/
noncomputable def lab (ys : Fin m → Y) (y : Y) : Option (Fin m) := by
  classical
  exact if h : ∃ k, ys k = y then some (Classical.choose h) else none

lemma lab_spec (ys : Fin m → Y) (y y' : Y) (h : lab ys y = lab ys y') (j : Fin m) :
    (y = ys j ↔ y' = ys j) := by
  classical
  by_cases h1 : ∃ k, ys k = y <;> by_cases h2 : ∃ k, ys k = y'
  · have e : lab ys y = some (Classical.choose h1) := by simp [lab, h1]
    have e' : lab ys y' = some (Classical.choose h2) := by simp [lab, h2]
    rw [e, e'] at h
    have := Option.some.inj h
    have hy := Classical.choose_spec h1
    have hy' := Classical.choose_spec h2
    rw [this] at hy
    have hyy : y = y' := hy.symm.trans hy'
    rw [hyy]
  · have e : lab ys y = some (Classical.choose h1) := by simp [lab, h1]
    have e' : lab ys y' = none := by simp [lab, h2]
    rw [e, e'] at h; exact absurd h (by simp)
  · have e : lab ys y = none := by simp [lab, h1]
    have e' : lab ys y' = some (Classical.choose h2) := by simp [lab, h2]
    rw [e, e'] at h; exact absurd h (by simp)
  · push Not at h1 h2
    constructor
    · intro e; exact absurd e.symm (h1 j)
    · intro e; exact absurd e.symm (h2 j)

noncomputable def code (xs : Fin m → (Fin d → ℝ)) (ys : Fin m → Y) :
    ThresholdTree d Y → List (Option (Fin m) ⊕ (Fin d × Option (Fin m)))
  | .leaf y => [Sum.inl (lab ys y)]
  | .node i a l r => Sum.inr (i, q xs i a) :: (code xs ys l ++ code xs ys r)

lemma code_length (xs : Fin m → (Fin d → ℝ)) (ys : Fin m → Y) (t : ThresholdTree d Y) :
    (code xs ys t).length + 1 = 2 * t.leafPaths.length := by
  induction t with
  | leaf b => simp [code, ThresholdTree.leafPaths]
  | node i a l r ihl ihr =>
    simp only [code, ThresholdTree.leafPaths, List.length_cons, List.length_append,
      List.length_map]
    omega

lemma code_prefix (xs : Fin m → (Fin d → ℝ)) (ys : Fin m → Y) (t : ThresholdTree d Y) :
    ∀ (t' : ThresholdTree d Y) (l l' : List (Option (Fin m) ⊕ (Fin d × Option (Fin m)))),
      code xs ys t ++ l = code xs ys t' ++ l' →
      (∀ j, (t.predict (xs j) = ys j ↔ t'.predict (xs j) = ys j)) ∧ l = l' := by
  induction t with
  | leaf b =>
    intro t' l l' h
    cases t' with
    | leaf b' =>
      simp only [code, List.cons_append, List.nil_append, List.cons.injEq, Sum.inl.injEq] at h
      exact ⟨fun j => by simp only [ThresholdTree.predict]; exact lab_spec ys b b' h.1 j, h.2⟩
    | node i' a' l1 r1 => simp [code] at h
  | node i a l r ihl ihr =>
    intro t' l0 l0' h
    cases t' with
    | leaf b' => simp [code] at h
    | node i' a' l1 r1 =>
      simp only [code, List.cons_append, List.cons.injEq, List.append_assoc, Sum.inr.injEq,
        Prod.mk.injEq] at h
      obtain ⟨⟨hi, hq⟩, h2⟩ := h
      obtain ⟨hl, h3⟩ := ihl l1 _ _ h2
      obtain ⟨hr, h4⟩ := ihr r1 _ _ h3
      refine ⟨fun j => ?_, h4⟩
      subst hi
      have hiff : xs j i ≤ a ↔ xs j i ≤ a' := by
        rw [q_spec xs i a j, q_spec xs i a' j, hq]
      simp only [ThresholdTree.predict]
      by_cases hja : xs j i ≤ a
      · rw [if_pos hja, if_pos (hiff.1 hja)]; exact hr j
      · rw [if_neg hja, if_neg (fun h' => hja (hiff.2 h'))]; exact hl j

/-- vertex lemma: leaf distributions can be replaced by one-hot labels -/
lemma vertex [Fintype Y] [Nonempty Y] [DecidableEq Y] (xs : Fin m → (Fin d → ℝ))
    (ys : Fin m → Y) (t : ThresholdTree d (Y → ℝ)) : ∀ (w : Fin m → ℝ),
    (∀ k, w k ≠ 0 → (∀ y, 0 ≤ t.predict (xs k) y) ∧ ∑ y, t.predict (xs k) y = 1) →
    ∃ t' : ThresholdTree d Y, t'.leafPaths.length = t.leafPaths.length ∧
      ∑ k, w k * t.predict (xs k) (ys k) ≤
        ∑ k, w k * (if t'.predict (xs k) = ys k then (1 : ℝ) else 0) := by
  induction t with
  | leaf c =>
    intro w hw
    simp only [ThresholdTree.predict] at hw ⊢
    obtain ⟨ys0, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun y => ∑ k, if ys k = y then w k else 0) Finset.univ_nonempty
    refine ⟨ThresholdTree.leaf ys0, by simp [ThresholdTree.leafPaths], ?_⟩
    simp only [ThresholdTree.predict]
    by_cases h0 : ∃ k, w k ≠ 0
    · obtain ⟨k0, hk0⟩ := h0
      obtain ⟨hc0, hc1⟩ := hw k0 hk0
      have e1 : ∑ k, w k * c (ys k) = ∑ y, c y * ∑ k, (if ys k = y then w k else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single (ys k)]
        · simp; ring
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      rw [e1]
      refine (Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hmax y (Finset.mem_univ _)) (hc0 y)).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, hc1, one_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : ys k = ys0
      · simp [h]
      · have h' : ¬ ys0 = ys k := fun e => h e.symm
        simp [h, h']
    · push Not at h0
      simp [h0]
  | node i a l r ihl ihr =>
    intro w hw
    obtain ⟨r', hr'len, hr'⟩ := ihr (fun k => if xs k i ≤ a then w k else 0) (by
      intro k hk
      by_cases hle : xs k i ≤ a
      · rw [if_pos hle] at hk
        have h := hw k hk
        simp only [ThresholdTree.predict, if_pos hle] at h
        exact h
      · rw [if_neg hle] at hk; exact absurd rfl hk)
    obtain ⟨l', hl'len, hl'⟩ := ihl (fun k => if xs k i ≤ a then 0 else w k) (by
      intro k hk
      by_cases hle : xs k i ≤ a
      · rw [if_pos hle] at hk; exact absurd rfl hk
      · rw [if_neg hle] at hk
        have h := hw k hk
        simp only [ThresholdTree.predict, if_neg hle] at h
        exact h)
    refine ⟨ThresholdTree.node i a l' r', ?_, ?_⟩
    · simp only [ThresholdTree.leafPaths, List.length_append, List.length_map]
      omega
    · have e1 : ∑ k, w k * (ThresholdTree.node i a l r).predict (xs k) (ys k) =
          ∑ k, (if xs k i ≤ a then w k else 0) * r.predict (xs k) (ys k) +
          ∑ k, (if xs k i ≤ a then 0 else w k) * l.predict (xs k) (ys k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hle : xs k i ≤ a <;> simp [ThresholdTree.predict, hle]
      have e2 : ∑ k, w k * (if (ThresholdTree.node i a l' r').predict (xs k) = ys k
            then (1 : ℝ) else 0) =
          ∑ k, (if xs k i ≤ a then w k else 0) *
            (if r'.predict (xs k) = ys k then (1 : ℝ) else 0) +
          ∑ k, (if xs k i ≤ a then 0 else w k) *
            (if l'.predict (xs k) = ys k then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hle : xs k i ≤ a <;> simp [ThresholdTree.predict, hle]
      rw [e1, e2]
      exact add_le_add hr' hl'

lemma sum_sg_zero (i : Fin m) : ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    Function.Involutive.toPerm (fun σ : Fin m → Bool => fun j => !σ j)
      (by intro σ; funext j; simp)
  have h := e.sum_comp (fun σ => if σ i then (1 : ℝ) else -1)
  have h2 : ∑ σ : Fin m → Bool, (if (e σ) i then (1 : ℝ) else -1) =
      -∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have he : (e σ) i = !σ i := rfl
    rw [he]
    cases σ i <;> simp
  linarith

lemma log_ineq (d m : ℕ) (hm : 0 < m) :
    Real.log (((d + 1) * (m + 1) + 1 : ℕ) : ℝ) ≤
      4 * (Real.log (d + 2) / Real.log 2) * Real.log (m + 1) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : Real.log 2 ≤ Real.log (d + 2) :=
    Real.log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
  have hb : Real.log 2 ≤ Real.log (m + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hL : Real.log (((d + 1) * (m + 1) + 1 : ℕ) : ℝ) ≤ Real.log (d + 2) + Real.log (m + 1) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    push_cast
    have : (0 : ℝ) ≤ d := by positivity
    nlinarith
  have key : Real.log 2 * (Real.log (d + 2) + Real.log (m + 1)) ≤
      4 * Real.log (d + 2) * Real.log (m + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (hc.le.trans hb),
      mul_le_mul_of_nonneg_left hb (hc.le.trans ha)]
  have : Real.log (d + 2) + Real.log (m + 1) ≤
      4 * (Real.log (d + 2) / Real.log 2) * Real.log (m + 1) := by
    rw [show 4 * (Real.log (d + 2) / Real.log 2) * Real.log (m + 1) =
      (4 * Real.log (d + 2) * Real.log (m + 1)) / Real.log 2 by ring]
    rw [le_div_iff₀ hc]; linarith
  linarith

end KT13Aux

open KT13Aux in
open Finset in
theorem solution {Y : Type} [Fintype Y] [Nonempty Y] {m d n : ℕ} (hm : 0 < m)
    (S : Fin m → (Fin d → ℝ) × Y) :
    let Tn : Set ((Fin d → ℝ) × Y → ℝ) := {g | ∃ t : ThresholdTree d (Y → ℝ),
      t.leafPaths.length ≤ n + 1 ∧ (∀ x, (∀ y, 0 ≤ t.predict x y) ∧ ∑ y, t.predict x y = 1) ∧
      g = fun z => t.predict z.1 z.2}
    EmpiricalRademacherComplexity Tn S ≤
      Real.sqrt ((4 * n + 2) * Real.logb 2 (d + 2) * Real.log (m + 1) / m) := by
  classical
  intro Tn
  set xs : Fin m → (Fin d → ℝ) := fun k => (S k).1 with hxs
  set ys : Fin m → Y := fun k => (S k).2 with hys
  set H : Set ((Fin d → ℝ) × Y → ℝ) := {g | ∃ t : ThresholdTree d Y,
    t.leafPaths.length ≤ n + 1 ∧ g = fun z => if t.predict z.1 = z.2 then (1 : ℝ) else -1} with hH
  -- pattern count for the one-hot class
  set T : Finset (Fin m → Bool) := univ.filter (fun v => ∃ t : ThresholdTree d Y,
    t.leafPaths.length ≤ n + 1 ∧ v = fun j => decide (t.predict (xs j) = ys j)) with hT
  set P : Finset (Fin m → ℝ) := T.image (fun v => fun i => if v i then (1 : ℝ) else -1) with hP
  have hTcard : T.card ≤ ((d + 1) * (m + 1) + 1) ^ (2 * n + 1) := by
    have hex : ∀ v : T, ∃ t : ThresholdTree d Y,
        t.leafPaths.length ≤ n + 1 ∧ v.1 = fun j => decide (t.predict (xs j) = ys j) := by
      rintro ⟨v, hv⟩; simpa [hT] using hv
    choose tr htr hv using hex
    let f : T → (Fin (2 * n + 1) → Option (Option (Fin m) ⊕ (Fin d × Option (Fin m)))) :=
      fun v k => (code xs ys (tr v))[k.val]?
    have hf : Function.Injective f := by
      intro v1 v2 h12
      have hlen : ∀ v, (code xs ys (tr v)).length ≤ 2 * n + 1 := by
        intro v; have := code_length xs ys (tr v); have := htr v; omega
      have henc : code xs ys (tr v1) = code xs ys (tr v2) := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < 2 * n + 1
        · exact congrFun h12 ⟨i, hi⟩
        · have l1 := hlen v1; have l2 := hlen v2
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      have hpred := (code_prefix xs ys (tr v1) (tr v2) [] [] (by simpa using henc)).1
      apply Subtype.ext
      rw [hv v1, hv v2]; funext j; exact decide_eq_decide.2 (hpred j)
    have := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_option, Fintype.card_sum,
      Fintype.card_option, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin] at this
    calc T.card ≤ (m + 1 + d * (m + 1) + 1) ^ (2 * n + 1) := this
      _ = ((d + 1) * (m + 1) + 1) ^ (2 * n + 1) := by ring_nf
  have hPcard : P.card ≤ ((d + 1) * (m + 1) + 1) ^ (2 * n + 1) := card_image_le.trans hTcard
  have hmem : ∀ g ∈ H, (fun i => g (S i)) ∈ P := by
    rintro g ⟨t, ht, rfl⟩
    rw [hP, mem_image]
    refine ⟨fun j => decide (t.predict (xs j) = ys j), ?_, ?_⟩
    · simp only [hT, mem_filter, mem_univ, true_and]; exact ⟨t, ht, rfl⟩
    · funext j; simp [hxs, hys]
  have hpm : ∀ v ∈ P, ∀ i, v i = 1 ∨ v i = -1 := by
    intro v hv i
    rw [hP, mem_image] at hv
    obtain ⟨w, _, rfl⟩ := hv
    by_cases hw : w i <;> simp [hw]
  obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
  have hHne : H.Nonempty := ⟨_, ThresholdTree.leaf y0, by simp [ThresholdTree.leafPaths], rfl⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmas := binary_class_rademacher_le_sqrt_log_patterns hm H hHne S P hmem hpm
  have hPpos : (0 : ℝ) < P.card := by
    obtain ⟨g, hg⟩ := hHne
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem g hg⟩
  -- per-sign comparison
  have hTnne : Tn.Nonempty := ⟨_, ThresholdTree.leaf (fun y => if y = y0 then 1 else 0),
    by simp [ThresholdTree.leafPaths], fun x => ⟨fun y => by
      simp only [ThresholdTree.predict]; split_ifs <;> norm_num,
      by simp [ThresholdTree.predict]⟩, rfl⟩
  have hsig : ∀ σ : Fin m → Bool,
      sSup ((fun g : (Fin d → ℝ) × Y → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' Tn) ≤
      1 / 2 * sSup ((fun g : (Fin d → ℝ) × Y → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' H) +
      1 / (2 * m) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) := by
    intro σ
    have hBbdd : BddAbove ((fun g : (Fin d → ℝ) × Y → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' H) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨g, ⟨t, -, rfl⟩, rfl⟩
      have h1 : ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) *
          (if t.predict (S i).1 = (S i).2 then (1 : ℝ) else -1) ≤ ∑ _i : Fin m, (1 : ℝ) :=
        sum_le_sum fun i _ => by split_ifs <;> norm_num
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
      calc (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) *
            (if t.predict (S i).1 = (S i).2 then (1 : ℝ) else -1)
          ≤ (1 / (m : ℝ)) * m := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := by field_simp
    apply csSup_le (hTnne.image _)
    rintro _ ⟨g, ⟨t, htlen, htd, rfl⟩, rfl⟩
    obtain ⟨t', ht'len, hle⟩ := vertex xs ys t
      (fun k => (1 / (m : ℝ)) * (if σ k then (1 : ℝ) else -1)) (fun k _ => htd (xs k))
    have hB : (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) *
        (fun z : (Fin d → ℝ) × Y => if t'.predict z.1 = z.2 then (1 : ℝ) else -1) (S i) ∈
        ((fun g : (Fin d → ℝ) × Y → ℝ =>
          (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' H) :=
      ⟨_, ⟨t', by omega, rfl⟩, rfl⟩
    have hsup := le_csSup hBbdd hB
    calc (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) *
          (fun z : (Fin d → ℝ) × Y => t.predict z.1 z.2) (S i)
        = ∑ k, (1 / (m : ℝ)) * (if σ k then (1 : ℝ) else -1) * t.predict (xs k) (ys k) := by
          rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; simp only [hxs, hys]; ring
      _ ≤ ∑ k, (1 / (m : ℝ)) * (if σ k then (1 : ℝ) else -1) *
          (if t'.predict (xs k) = ys k then (1 : ℝ) else 0) := hle
      _ = 1 / 2 * ((1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) *
            (fun z : (Fin d → ℝ) × Y => if t'.predict z.1 = z.2 then (1 : ℝ) else -1) (S i)) +
          1 / (2 * m) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) := by
          rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_
          simp only [hxs, hys]
          split_ifs <;> field_simp <;> ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsup (by norm_num)) le_rfl
  -- averaging over the signs
  have hhalf : EmpiricalRademacherComplexity Tn S ≤ 1 / 2 * EmpiricalRademacherComplexity H S := by
    unfold EmpiricalRademacherComplexity
    have h2 := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Fin m → Bool))) => hsig σ
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm] at h2
    simp only [sum_sg_zero, sum_const_zero, mul_zero, add_zero] at h2
    have h2m : (0 : ℝ) < 1 / 2 ^ m := by positivity
    calc 1 / 2 ^ m * ∑ σ : Fin m → Bool, sSup ((fun g : (Fin d → ℝ) × Y → ℝ =>
          (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' Tn)
        ≤ 1 / 2 ^ m * (1 / 2 * ∑ σ : Fin m → Bool, sSup ((fun g : (Fin d → ℝ) × Y → ℝ =>
          (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' H)) :=
          mul_le_mul_of_nonneg_left h2 h2m.le
      _ = _ := by ring
  -- final arithmetic
  have hlogP : Real.log P.card ≤ (2 * n + 1) * Real.log (((d + 1) * (m + 1) + 1 : ℕ) : ℝ) := by
    have : ((2 * n + 1 : ℕ) : ℝ) = 2 * n + 1 := by push_cast; ring
    rw [← this, ← Real.log_pow]
    apply Real.log_le_log hPpos
    exact_mod_cast hPcard
  have hL := log_ineq d m hm
  refine hhalf.trans ((mul_le_mul_of_nonneg_left hmas (by norm_num)).trans ?_)
  have hX : 0 ≤ 2 * Real.log P.card / m := by
    have hP0 : 0 < P.card := by exact_mod_cast hPpos
    have hP1 : (1 : ℝ) ≤ P.card := by exact_mod_cast hP0
    have : 0 ≤ Real.log P.card := Real.log_nonneg hP1
    positivity
  rw [show (1 : ℝ) / 2 * Real.sqrt (2 * Real.log P.card / m) =
      Real.sqrt (2 * Real.log P.card / m / 4) by
    rw [Real.sqrt_div hX, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring]
  apply Real.sqrt_le_sqrt
  rw [Real.logb]
  rw [div_div, div_le_div_iff₀ (by positivity) hmR]
  have hn : (0 : ℝ) ≤ 2 * n + 1 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hL hn
  nlinarith [hlogP, h3]
