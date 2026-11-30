-- Prove2me | solution 1 for TestingEstimation.Dense.label_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:47:58.000407+00:00
-- url     : https://prove2.me/submissions/6860b412-7782-40a7-b495-530143169396

import Definitions.hex_a6.hex_1f.Def_TestingEstimation_Dense_Labels
import Theorems.hex_11.hex_ac.Thm_TestingEstimation_Dense_clipped_boosting

open TestingEstimation.Dense

namespace FCLabel

noncomputable def testOf {a n : ℕ} (f : Rule (a+2)) (G : Graph n) :
    Option (Graph a × (Fin n → Color a)) → PairFunction n
  | none => fun e => 1 - 2 * bit (G e)
  | some p => derivativeTest f p.1 p.2

lemma mem_tests {a n : ℕ} (f : Rule (a+2)) (G : Graph n) (A : PairFunction n) :
    A ∈ tests f G ↔ ∃ c, A = testOf f G c := by
  unfold tests
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨p, hp⟩)
    · exact ⟨none, h⟩
    · exact ⟨some p, hp.symm⟩
  · rintro ⟨c, rfl⟩
    cases c with
    | none => left; rfl
    | some p => right; exact ⟨p, rfl⟩

lemma ruleValue_mem {s : ℕ} (f : Rule s) (J : Graph s) :
    0 ≤ ruleValue f J ∧ ruleValue f J ≤ 1 := by
  unfold ruleValue
  have := f.bounds J
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

lemma derivative_mem {a : ℕ} (f : Rule (a+2)) (b : Graph a) (x y : Fin a → Bool) :
    -1 ≤ derivative f b x y ∧ derivative f b x y ≤ 1 := by
  unfold derivative
  have h1 := ruleValue_mem f (gadget true b x y)
  have h2 := ruleValue_mem f (gadget false b x y)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma kernel_mem {a : ℕ} (f : Rule (a+2)) (b : Graph a) (ω ω' : Color a) :
    -1 ≤ kernel f b ω ω' ∧ kernel f b ω ω' ≤ 1 := by
  rcases ω with _ | ⟨x, y⟩ <;> rcases ω' with _ | ⟨x', y'⟩
  · simp [kernel]
  · simp [kernel]
  · simp [kernel]
  · simp only [kernel]
    have h1 := derivative_mem f b x y'
    have h2 := derivative_mem f b x' y
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma bit_mem (g : Bool) : bit g = 0 ∨ bit g = 1 := by
  unfold bit; split_ifs <;> simp

lemma tests_bounded {a n : ℕ} (f : Rule (a+2)) (G : Graph n) :
    ∀ A ∈ tests f G, ∀ e, -1 ≤ A e ∧ A e ≤ 1 := by
  intro A hA e
  obtain ⟨c, rfl⟩ := (mem_tests f G A).1 hA
  cases c with
  | none =>
    simp only [testOf]
    rcases bit_mem (G e) with h | h <;> rw [h] <;> norm_num
  | some p =>
    simp only [testOf, derivativeTest]
    exact kernel_mem f p.1 (p.2 e.val.1) (p.2 e.val.2)

def sym {a n : ℕ} (σ : Bool) : Option (Graph a × (Fin n → Color a)) → Symbol a
  | none => Sum.inr (Sum.inl σ)
  | some p => Sum.inr (Sum.inr (σ, p.1))

def col {a n : ℕ} : Option (Graph a × (Fin n → Color a)) → Fin n → Color a
  | none => fun _ => none
  | some p => p.2

lemma increment_eq {a n : ℕ} (f : Rule (a+2)) (G : Graph n) (σ : Bool)
    (c : Option (Graph a × (Fin n → Color a))) (e : Edge n) :
    increment f (G e) (sym σ c) (col c e.val.1) (col c e.val.2) = sign σ * testOf f G c e := by
  cases c with
  | none => rfl
  | some p => rfl

lemma sum_extend (t L : ℕ) (htL : t ≤ L) (F : Fin t → ℝ) :
    ∑ l : Fin L, (if h : (l:ℕ) < t then F ⟨l, h⟩ else 0) = ∑ j, F j := by
  let g : ℕ → ℝ := fun i => if h : i < t then F ⟨i, h⟩ else 0
  have h1 : ∑ l : Fin L, (if h : (l:ℕ) < t then F ⟨l, h⟩ else 0) = ∑ i ∈ Finset.range L, g i :=
    Fin.sum_univ_eq_sum_range g L
  have h2 : ∑ j : Fin t, F j = ∑ i ∈ Finset.range t, g i := by
    rw [← Fin.sum_univ_eq_sum_range g t]
    apply Finset.sum_congr rfl
    intro j _
    simp [g, j.isLt]
  rw [h1, h2, ← Finset.sum_range_add_sum_Ico g htL]
  have : ∑ i ∈ Finset.Ico t L, g i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Ico] at hi
    simp [g, not_lt.mpr hi.1]
  rw [this, add_zero]

lemma weighted_val {n : ℕ} (G : Graph n) (e : Edge n) : ((weighted G e : UnitWeight) : ℝ) = bit (G e) := by
  unfold weighted bit; split_ifs <;> rfl

theorem main {a n : ℕ} (f : Rule (a+2)) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1)
    (G : Graph n) (H : WGraph n) :
    (∃ z : Fin n → Label a γ,
      correlation (tests f G) (values H - values (decoded f γ G z)) ≤ γ) ∧
    (∀ (z : Fin n → Label a γ) (e : Edge n),
      decoded f γ G z e = decoder f γ (G e) (z e.val.1) (z e.val.2)) ∧
    (∀ (G' : Graph n) (z z' : Fin n → Label a γ) (e : Edge n),
      G e = G' e → z e.val.1 = z' e.val.1 → z e.val.2 = z' e.val.2 →
      decoded f γ G z e = decoded f γ G' z' e) := by
  refine ⟨?_, fun z e => rfl, ?_⟩
  swap
  · intro G' z z' e h1 h2 h3
    unfold decoded
    rw [h1, h2, h3]
  have hne : (tests f G).Nonempty := ⟨testOf f G none, (mem_tests f G _).2 ⟨none, rfl⟩⟩
  obtain ⟨t, ht, B, hB, hcorr⟩ :=
    clipped_boosting (tests f G) hne (tests_bounded f G) (weighted G) H γ hγ hγ'
  have hsign : ∀ j, ∃ σ : Bool, ∃ c : Option (Graph a × (Fin n → Color a)),
      B j = fun e => sign σ * testOf f G c e := by
    intro j
    rcases hB j with h | h
    · obtain ⟨c, hc⟩ := (mem_tests f G _).1 h
      exact ⟨true, c, by rw [hc]; funext e; simp [sign]⟩
    · obtain ⟨c, hc⟩ := (mem_tests f G _).1 h
      refine ⟨false, c, ?_⟩
      funext e
      have := congrFun hc e
      simp only [Pi.neg_apply] at this
      simp only [sign, Bool.false_eq_true, if_false]
      linarith
  choose σ c hBc using hsign
  have htL : t ≤ ⌈(γ ^ 2)⁻¹⌉₊ := by
    have h1 : (t:ℝ) < ⌈(γ ^ 2)⁻¹⌉₊ := lt_of_lt_of_le ht (Nat.le_ceil _)
    exact_mod_cast h1.le
  let z : Fin n → Label a γ := fun v l =>
    if h : (l:ℕ) < t then (sym (σ ⟨l, h⟩) (c ⟨l, h⟩), col (c ⟨l, h⟩) v) else (Sum.inl (), none)
  have hdec : ∀ e, decoded f γ G z e = boosted (weighted G) γ B e := by
    intro e
    unfold decoded decoder
    have hsame : ¬ ∃ l, (z e.val.1 l).1 ≠ (z e.val.2 l).1 := by
      rintro ⟨l, hl⟩; apply hl; simp only [z]; split_ifs <;> rfl
    rw [if_neg hsame]
    show clip _ = clip (((weighted G e : UnitWeight) : ℝ) + γ * ∑ j, B j e)
    rw [weighted_val]
    congr 2
    rw [← sum_extend t _ htL (fun j => B j e)]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : (l:ℕ) < t
    · simp only [z, dif_pos h]; rw [increment_eq, hBc]
    · simp only [z, dif_neg h]; rfl
  refine ⟨z, ?_⟩
  have hv : values (decoded f γ G z) = values (boosted (weighted G) γ B) := by
    funext e; simp only [values]; rw [hdec e]
  rw [hv]; exact hcorr

end FCLabel

theorem solution {a n : ℕ} (hn : a+2 ≤ n) (f : Rule (a+2))
    (hf : SymmetricRule f) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1)
    (G : TestingEstimation.Dense.Graph n) (H : WGraph n) :
    (∃ z : Fin n → Label a γ,
      correlation (tests f G) (values H - values (decoded f γ G z)) ≤ γ) ∧
    (∀ (z : Fin n → Label a γ) (e : Edge n),
      decoded f γ G z e = decoder f γ (G e) (z e.val.1) (z e.val.2)) ∧
    (∀ (G' : TestingEstimation.Dense.Graph n) (z z' : Fin n → Label a γ) (e : Edge n),
      G e = G' e → z e.val.1 = z' e.val.1 → z e.val.2 = z' e.val.2 →
      decoded f γ G z e = decoded f γ G' z' e) :=
  FCLabel.main f γ hγ hγ' G H
