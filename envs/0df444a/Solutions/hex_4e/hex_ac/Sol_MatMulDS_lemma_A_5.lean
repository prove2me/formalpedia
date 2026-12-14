-- Prove2me | solution 1 for MatMulDS.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:16:32.807728+00:00
-- url     : https://prove2.me/submissions/6646c9b0-abe2-4e86-93c4-3ed2432f42c6

import Mathlib
import Definitions.hex_78.hex_be.Def_MatMulDS_Kkey

set_option autoImplicit false

open MatMulDS

set_option linter.unusedSectionVars false

namespace P2M_4eac3586

variable {I K J B P : Type} [Fintype I] [Fintype K] [Fintype J] [Fintype B] [Fintype P]
  [DecidableEq I] [DecidableEq K] [DecidableEq J] [DecidableEq B] [DecidableEq P]

theorem block_unique (T : BlockTensor I K J B) {x : I × J} {β β' : B}
    (h : x ∈ T.blockOutputs β) (h' : x ∈ T.blockOutputs β') : β = β' := by
  by_contra hne
  have hd := T.rows_disjoint β β' hne
  simp only [BlockTensor.blockOutputs, Finset.mem_product] at h h'
  exact Finset.disjoint_left.mp hd h.1 h'.1

theorem block_exists (T : BlockTensor I K J B) (o : T.Out) : ∃ β, o.1 ∈ T.blockOutputs β := by
  have := o.2
  simp only [BlockTensor.outputs, Finset.mem_biUnion, Finset.mem_univ, true_and] at this
  exact this

theorem sum_wt_rho (T : BlockTensor I K J B) (π : I × J → ℚ) (ρ : T.Out → P) (wt : P → ℝ)
    (hW2 : ∀ (β : B) (o o' : T.Out), o.1 ∈ T.blockOutputs β → o'.1 ∈ T.blockOutputs β →
      wt (ρ o) = wt (ρ o'))
    (L : ℕ) (o : Fin (2 * L) → T.Out) (hsel : IsSelected π L o) :
    ∑ ℓ, wt (ρ (o ℓ)) = 2 * (L : ℝ) * mu π ρ wt := by
  have hne : ∀ β, ∃ r : T.Out, r.1 ∈ T.blockOutputs β := fun β => by
    obtain ⟨r, hr⟩ := outsOf_nonempty T β
    refine ⟨r, ?_⟩
    simpa only [outsOf, Finset.mem_filter, Finset.mem_univ, true_and] using hr
  choose rep hrep using hne
  let w : B → ℝ := fun β => wt (ρ (rep β))
  have key : ∀ x : T.Out, wt (ρ x) = ∑ β, if x.1 ∈ T.blockOutputs β then w β else 0 := by
    intro x
    obtain ⟨β₀, h₀⟩ := block_exists T x
    rw [Finset.sum_eq_single β₀]
    · rw [if_pos h₀]
      exact hW2 β₀ x (rep β₀) h₀ (hrep β₀)
    · intro β _ hβ
      rw [if_neg]
      intro h
      exact hβ (block_unique T h h₀)
    · intro h
      exact absurd (Finset.mem_univ β₀) h
  have hcount : ∀ β, (((Finset.univ.filter fun ℓ : Fin (2 * L) =>
      (o ℓ).1 ∈ T.blockOutputs β).card : ℕ) : ℝ) = 2 * L * ((piBlock T π β : ℚ) : ℝ) := by
    intro β
    obtain ⟨h1, h2⟩ := hsel β
    have hsplit : (Finset.univ.filter fun ℓ : Fin (2 * L) => (o ℓ).1 ∈ T.blockOutputs β).card =
        (Finset.univ.filter fun ℓ : Fin (2 * L) =>
          (ℓ : ℕ) < L ∧ (o ℓ).1 ∈ T.blockOutputs β).card +
        (Finset.univ.filter fun ℓ : Fin (2 * L) =>
          L ≤ (ℓ : ℕ) ∧ (o ℓ).1 ∈ T.blockOutputs β).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h
          by_cases hl : (ℓ : ℕ) < L
          · exact Or.inl ⟨hl, h⟩
          · exact Or.inr ⟨by omega, h⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · rw [Finset.disjoint_filter]
        intro ℓ _ h h'
        omega
    have hq : (((Finset.univ.filter fun ℓ : Fin (2 * L) =>
        (o ℓ).1 ∈ T.blockOutputs β).card : ℕ) : ℚ) = 2 * L * piBlock T π β := by
      rw [hsplit, Nat.cast_add, h1, h2]
      ring
    have := congrArg (fun q : ℚ => (q : ℝ)) hq
    push_cast at this
    exact this
  have hblk : ∀ β, ∑ x : T.Out, (if x.1 ∈ T.blockOutputs β then (π x.1 : ℝ) else 0) =
      ((piBlock T π β : ℚ) : ℝ) := by
    intro β
    rw [← Finset.sum_filter]
    unfold piBlock
    rw [Rat.cast_sum]
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro y hy
      have hy' : y ∈ T.outputs := by
        simp only [BlockTensor.outputs, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨β, hy⟩
      exact ⟨⟨y, hy'⟩, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hy, rfl⟩
    · intro x _
      rfl
  have hmu : mu π ρ wt = ∑ β, w β * ((piBlock T π β : ℚ) : ℝ) := by
    unfold mu
    calc ∑ x : T.Out, (π x.1 : ℝ) * wt (ρ x)
        = ∑ x : T.Out, ∑ β, (if x.1 ∈ T.blockOutputs β then (π x.1 : ℝ) * w β else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [key x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          split_ifs <;> simp
      _ = ∑ β, ∑ x : T.Out, (if x.1 ∈ T.blockOutputs β then (π x.1 : ℝ) * w β else 0) :=
          Finset.sum_comm
      _ = ∑ β, w β * ((piBlock T π β : ℚ) : ℝ) := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← hblk β, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> simp [mul_comm]
  calc ∑ ℓ, wt (ρ (o ℓ))
      = ∑ ℓ, ∑ β, (if (o ℓ).1 ∈ T.blockOutputs β then w β else 0) :=
        Finset.sum_congr rfl fun ℓ _ => key (o ℓ)
    _ = ∑ β, ∑ ℓ, (if (o ℓ).1 ∈ T.blockOutputs β then w β else 0) := Finset.sum_comm
    _ = ∑ β, w β * (((Finset.univ.filter fun ℓ : Fin (2 * L) =>
          (o ℓ).1 ∈ T.blockOutputs β).card : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ β, w β * (2 * L * ((piBlock T π β : ℚ) : ℝ)) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hcount]
    _ = 2 * (L : ℝ) * mu π ρ wt := by
        rw [hmu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        ring

section main

variable {T : BlockTensor I K J B}

/-- The suffix sums of `aCoord`. -/
noncomputable def suf (ρ : T.Out → P) (wt : P → ℝ) {L : ℕ} (o : Fin (2 * L) → T.Out) (k : ℕ)
    (p : Str P L) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 * L) => k ≤ (ℓ : ℕ)), aCoord ρ wt o p ℓ

theorem si_eq (π : I × J → ℚ) (ρ : T.Out → P) (wt : P → ℝ) (η : ℝ) {L : ℕ}
    (o : Fin (2 * L) → T.Out) (p : Str P L) :
    suffixIndex π ρ wt η o p =
      Nat.findGreatest (fun k => threshold π ρ wt η L ≤ suf ρ wt o k p) (2 * L) := rfl

theorem suf_zero (ρ : T.Out → P) (wt : P → ℝ) {L : ℕ} (o : Fin (2 * L) → T.Out) (p : Str P L) :
    suf ρ wt o 0 p = ordOf ρ wt o p := by
  unfold suf ordOf
  rw [Finset.filter_true_of_mem]
  intro ℓ _
  exact Nat.zero_le _

theorem suf_congr (ρ : T.Out → P) (wt : P → ℝ) {L : ℕ} (o : Fin (2 * L) → T.Out)
    {p p' : Str P L} {s k : ℕ} (h : ∀ ℓ : Fin (2 * L), s ≤ (ℓ : ℕ) → p' ℓ = p ℓ) (hk : s ≤ k) :
    suf ρ wt o k p' = suf ρ wt o k p := by
  unfold suf
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  rw [Finset.mem_filter] at hℓ
  simp only [aCoord, h ℓ (le_trans hk hℓ.2)]

theorem ord_eq (ρ : T.Out → P) (wt : P → ℝ) {L : ℕ} (o : Fin (2 * L) → T.Out) (p : Str P L) :
    ordOf ρ wt o p = ∑ ℓ, wt (ρ (o ℓ)) - ∑ ℓ, wt (p ℓ) := by
  unfold ordOf aCoord
  rw [Finset.sum_sub_distrib]

theorem light_iff (π : I × J → ℚ) (ρ : T.Out → P) (wt : P → ℝ) (η : ℝ) {L : ℕ}
    (o : Fin (2 * L) → T.Out) (hsum : ∑ ℓ, wt (ρ (o ℓ)) = 2 * (L : ℝ) * mu π ρ wt)
    (p : Str P L) : IsLight wt η p ↔ threshold π ρ wt η L ≤ ordOf ρ wt o p := by
  unfold IsLight threshold
  rw [ord_eq, hsum]
  constructor <;> intro h <;> linarith

theorem si_le (π : I × J → ℚ) (ρ : T.Out → P) (wt : P → ℝ) (η : ℝ) {L : ℕ}
    (o : Fin (2 * L) → T.Out) (p : Str P L) : suffixIndex π ρ wt η o p ≤ 2 * L := by
  rw [si_eq]
  exact Nat.findGreatest_le _

theorem si_spec (π : I × J → ℚ) (ρ : T.Out → P) (wt : P → ℝ) (η : ℝ) {L : ℕ}
    (o : Fin (2 * L) → T.Out) (p : Str P L) (h : threshold π ρ wt η L ≤ ordOf ρ wt o p) :
    threshold π ρ wt η L ≤ suf ρ wt o (suffixIndex π ρ wt η o p) p := by
  rw [si_eq]
  apply Nat.findGreatest_spec (P := fun k => threshold π ρ wt η L ≤ suf ρ wt o k p)
    (Nat.zero_le _)
  show threshold π ρ wt η L ≤ suf ρ wt o 0 p
  rw [suf_zero]
  exact h

theorem si_congr (π : I × J → ℚ) (ρ : T.Out → P) (wt : P → ℝ) (η : ℝ) {L : ℕ}
    (o : Fin (2 * L) → T.Out) {p p' : Str P L} (hp : threshold π ρ wt η L ≤ ordOf ρ wt o p)
    (h : ∀ ℓ : Fin (2 * L), suffixIndex π ρ wt η o p ≤ (ℓ : ℕ) → p' ℓ = p ℓ) :
    suffixIndex π ρ wt η o p' = suffixIndex π ρ wt η o p := by
  have hspec := si_spec π ρ wt η o p hp
  have hle := si_le π ρ wt η o p
  rw [si_eq π ρ wt η o p', Nat.findGreatest_eq_iff]
  refine ⟨hle, fun _ => ?_, fun n hn hn2 => ?_⟩
  · show threshold π ρ wt η L ≤ suf ρ wt o (suffixIndex π ρ wt η o p) p'
    rw [suf_congr ρ wt o h le_rfl]
    exact hspec
  · show ¬ threshold π ρ wt η L ≤ suf ρ wt o n p'
    rw [suf_congr ρ wt o h hn.le]
    rw [si_eq] at hn
    exact Nat.findGreatest_is_greatest hn hn2

theorem light_of_le (π : I × J → ℚ) (ρ : T.Out → P) (wt : P → ℝ) (η : ℝ) {L : ℕ}
    (o : Fin (2 * L) → T.Out) (hsum : ∑ ℓ, wt (ρ (o ℓ)) = 2 * (L : ℝ) * mu π ρ wt)
    {p : Str P L} {s : ℕ} (hp : threshold π ρ wt η L ≤ suf ρ wt o s p) (r : Str P L)
    (h1 : ∀ ℓ : Fin (2 * L), (ℓ : ℕ) < s → wt (r ℓ) ≤ wt (ρ (o ℓ)))
    (h2 : ∀ ℓ : Fin (2 * L), s ≤ (ℓ : ℕ) → r ℓ = p ℓ) : IsLight wt η r := by
  unfold IsLight
  have hA : suf ρ wt o s p ≤ ∑ ℓ, (wt (ρ (o ℓ)) - wt (r ℓ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin (2 * L) => s ≤ (ℓ : ℕ))]
    have e1 : suf ρ wt o s p = ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 * L) => s ≤ (ℓ : ℕ)),
        (wt (ρ (o ℓ)) - wt (r ℓ)) := by
      unfold suf
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ
      simp only [aCoord, h2 ℓ hℓ.2]
    have e2 : 0 ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 * L) => ¬ s ≤ (ℓ : ℕ)),
        (wt (ρ (o ℓ)) - wt (r ℓ)) := by
      apply Finset.sum_nonneg
      intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ
      have := h1 ℓ (by omega)
      linarith
    linarith
  have hB : ∑ ℓ, (wt (ρ (o ℓ)) - wt (r ℓ)) = ∑ ℓ, wt (ρ (o ℓ)) - ∑ ℓ, wt (r ℓ) :=
    Finset.sum_sub_distrib _ _
  unfold threshold at hp
  linarith

theorem mem_boxOf (D : IdentityData I K J P) (π : I × J → ℚ) (ρ : T.Out → P) (wt : P → ℝ)
    (η : ℝ) {L : ℕ} (o : Fin (2 * L) → T.Out) (p r : Str P L) :
    r ∈ boxOf D π ρ wt η o p ↔ ∀ ℓ : Fin (2 * L),
      ((ℓ : ℕ) < suffixIndex π ρ wt η o p → r ℓ ∈ D.Prel (o ℓ).1) ∧
      (suffixIndex π ρ wt η o p ≤ (ℓ : ℕ) → r ℓ = p ℓ) := by
  simp only [boxOf, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_keyBox (D : IdentityData I K J P) (ρ : T.Out → P) {L : ℕ} (κ : Str P L) (k : ℕ)
    (r : Str P L) :
    r ∈ keyBox D ρ κ k ↔ ∀ ℓ : Fin (2 * L),
      ((ℓ : ℕ) < k → ∃ o' : T.Out, ρ o' = κ ℓ ∧ r ℓ ∈ D.Prel o'.1) ∧ (k ≤ (ℓ : ℕ) → r ℓ = κ ℓ) := by
  simp only [keyBox, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_Kkey (ρ : T.Out → P) (wt : P → ℝ) (η : ℝ) (L : ℕ) (x : Str P L × ℕ) :
    x ∈ Kkey ρ wt η L ↔ IsLight wt η x.1 ∧ x.2 < 2 * L + 1 ∧
      ∀ ℓ : Fin (2 * L), (ℓ : ℕ) < x.2 → ∃ o' : T.Out, ρ o' = x.1 ℓ := by
  simp only [Kkey, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    true_and]
  tauto

theorem mem_lightRelevant (D : IdentityData I K J P) (wt : P → ℝ) (η : ℝ) {L : ℕ}
    (o : Fin (2 * L) → T.Out) (p : Str P L) :
    p ∈ lightRelevant D wt η o ↔ IsRelevant D o p ∧ IsLight wt η p := by
  simp only [lightRelevant, relevantSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem box_eq_of_mem (D : IdentityData I K J P) (π : I × J → ℚ) (ρ : T.Out → P) (wt : P → ℝ)
    (η : ℝ) {L : ℕ} (o : Fin (2 * L) → T.Out) {p r : Str P L}
    (hp : threshold π ρ wt η L ≤ ordOf ρ wt o p) (hr : r ∈ boxOf D π ρ wt η o p) :
    boxOf D π ρ wt η o r = boxOf D π ρ wt η o p := by
  rw [mem_boxOf] at hr
  have hrp : ∀ ℓ : Fin (2 * L), suffixIndex π ρ wt η o p ≤ (ℓ : ℕ) → r ℓ = p ℓ :=
    fun ℓ hℓ => (hr ℓ).2 hℓ
  have hs := si_congr π ρ wt η o hp hrp
  ext r'
  rw [mem_boxOf, mem_boxOf, hs]
  constructor
  · intro h ℓ
    exact ⟨(h ℓ).1, fun hl => ((h ℓ).2 hl).trans (hrp ℓ hl)⟩
  · intro h ℓ
    exact ⟨(h ℓ).1, fun hl => ((h ℓ).2 hl).trans (hrp ℓ hl).symm⟩

end main

end P2M_4eac3586

open P2M_4eac3586

variable {I K J B P : Type} [Fintype I] [Fintype K] [Fintype J] [Fintype B] [Fintype P]
  [DecidableEq I] [DecidableEq K] [DecidableEq J] [DecidableEq B] [DecidableEq P]

theorem solution (F : Type) [Field F] (T : BlockTensor I K J B) (D : IdentityData I K J P)
    (hD : D.Computes T) (ρ : T.Out → P) (hρ : D.IsPrivateMap T ρ) (wt : P → ℝ)
    (hwt : D.IsCompatible T ρ wt) (π : I × J → ℚ) (hπ : IsBlockDistribution T π)
    (hlen : 0 < lenPi T π) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ mu π ρ wt)
    (L : ℕ) (hL : 1 ≤ L) (hadm : IsAdmissible T π L) (v : Str P L → F) :
    -- (i)
    (∀ o : Fin (2 * L) → T.Out, IsSelected π L o →
      (boxesOf D π ρ wt η o : Set (Finset (Str P L))).PairwiseDisjoint id ∧
      (boxesOf D π ρ wt η o).biUnion id = lightRelevant D wt η o ∧
      (∑ p ∈ relevantSet D o, v p =
        ∑ p ∈ heavyRelevant π D ρ wt η o, v p +
          ∑ b ∈ boxesOf D π ρ wt η o, ∑ p ∈ b, v p) ∧
      ∀ p ∈ lightRelevant D wt η o,
        (keyOf π ρ wt η o p, suffixIndex π ρ wt η o p) ∈ Kkey ρ wt η L ∧
        keyBox D ρ (keyOf π ρ wt η o p) (suffixIndex π ρ wt η o p) = boxOf D π ρ wt η o p) ∧
    -- (ii)
    (∀ (κ : Str P L) (k : ℕ), (κ, k) ∈ Kkey ρ wt η L →
      ∀ ℓ : Fin (2 * L), (ℓ : ℕ) + 1 = k → ∀ o' : T.Out, ρ o' = κ ℓ →
        keyBox D ρ κ k = (D.Prel o'.1).biUnion (fun p => keyBox D ρ (Function.update κ ℓ p) (k - 1)) ∧
        ((D.Prel o'.1 : Set P).PairwiseDisjoint fun p => keyBox D ρ (Function.update κ ℓ p) (k - 1)) ∧
        (∀ p ∈ D.Prel o'.1, (Function.update κ ℓ p, k - 1) ∈ Kkey ρ wt η L) ∧
        (∑ q ∈ keyBox D ρ κ k, v q =
          ∑ p ∈ D.Prel o'.1, ∑ q ∈ keyBox D ρ (Function.update κ ℓ p) (k - 1), v q) ∧
        (D.Prel o'.1).card ≤ Fintype.card P) ∧
    (∀ κ : Str P L, keyBox D ρ κ 0 = {κ}) := by
  refine ⟨fun o hsel => ?_, fun κ k hκ ℓ hℓ o' ho' => ?_, fun κ => ?_⟩
  · -- part (i)
    have hsum := sum_wt_rho T π ρ wt hwt.2.2 L o hsel
    have hthr : ∀ p, IsLight wt η p → threshold π ρ wt η L ≤ ordOf ρ wt o p :=
      fun p hp => (light_iff π ρ wt η o hsum p).mp hp
    have hsub : ∀ p ∈ lightRelevant D wt η o,
        boxOf D π ρ wt η o p ⊆ lightRelevant D wt η o := by
      intro p hp r hr
      rw [mem_lightRelevant] at hp ⊢
      rw [mem_boxOf] at hr
      have hspec := si_spec π ρ wt η o p (hthr p hp.2)
      refine ⟨fun ℓ => ?_, light_of_le π ρ wt η o hsum hspec r ?_ ?_⟩
      · by_cases hl : (ℓ : ℕ) < suffixIndex π ρ wt η o p
        · exact (hr ℓ).1 hl
        · rw [(hr ℓ).2 (not_lt.mp hl)]
          exact hp.1 ℓ
      · intro ℓ hl
        exact hwt.2.1 (o ℓ) (r ℓ) ((hr ℓ).1 hl)
      · intro ℓ hl
        exact (hr ℓ).2 hl
    have hself : ∀ p ∈ lightRelevant D wt η o, p ∈ boxOf D π ρ wt η o p := by
      intro p hp
      rw [mem_lightRelevant] at hp
      rw [mem_boxOf]
      intro ℓ
      exact ⟨fun _ => hp.1 ℓ, fun _ => rfl⟩
    have hpd : (boxesOf D π ρ wt η o : Set (Finset (Str P L))).PairwiseDisjoint id := by
      intro b₁ hb₁ b₂ hb₂ hne
      simp only [boxesOf, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb₁ hb₂
      obtain ⟨p₁, hp₁, rfl⟩ := hb₁
      obtain ⟨p₂, hp₂, rfl⟩ := hb₂
      show Disjoint (boxOf D π ρ wt η o p₁) (boxOf D π ρ wt η o p₂)
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      apply hne
      rw [← box_eq_of_mem D π ρ wt η o (hthr p₁ ((mem_lightRelevant D wt η o p₁).mp hp₁).2) hr1,
        box_eq_of_mem D π ρ wt η o (hthr p₂ ((mem_lightRelevant D wt η o p₂).mp hp₂).2) hr2]
    have hbu : (boxesOf D π ρ wt η o).biUnion id = lightRelevant D wt η o := by
      ext r
      simp only [Finset.mem_biUnion, boxesOf, Finset.mem_image, id]
      constructor
      · rintro ⟨b, ⟨p, hp, rfl⟩, hr⟩
        exact hsub p hp hr
      · intro hr
        exact ⟨_, ⟨r, hr, rfl⟩, hself r hr⟩
    have hsplit : ∑ p ∈ relevantSet D o, v p = ∑ p ∈ heavyRelevant π D ρ wt η o, v p +
        ∑ p ∈ lightRelevant D wt η o, v p := by
      have hl : lightRelevant D wt η o = (relevantSet D o).filter
          (fun p => ¬ ordOf ρ wt o p < threshold π ρ wt η L) := by
        classical
        unfold lightRelevant
        apply Finset.filter_congr
        intro p _
        rw [not_lt]
        exact light_iff π ρ wt η o hsum p
      rw [hl]
      unfold heavyRelevant
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    refine ⟨hpd, hbu, ?_, ?_⟩
    · rw [hsplit, ← hbu, Finset.sum_biUnion hpd]
      rfl
    · intro p hp
      have hpl := (mem_lightRelevant D wt η o p).mp hp
      have hspec := si_spec π ρ wt η o p (hthr p hpl.2)
      constructor
      · rw [mem_Kkey]
        refine ⟨light_of_le π ρ wt η o hsum hspec (keyOf π ρ wt η o p) ?_ ?_, ?_, ?_⟩
        · intro ℓ hl
          simp only [keyOf, if_pos hl, le_refl]
        · intro ℓ hl
          simp only [keyOf, if_neg (not_lt.mpr hl)]
        · have := si_le π ρ wt η o p
          show suffixIndex π ρ wt η o p < 2 * L + 1
          omega
        · intro ℓ hl
          exact ⟨o ℓ, by simp only [keyOf, if_pos hl]⟩
      · ext r
        rw [mem_keyBox, mem_boxOf]
        apply forall_congr'
        intro ℓ
        apply and_congr
        · apply imp_congr_right
          intro hl
          simp only [keyOf, if_pos hl]
          constructor
          · rintro ⟨o'', h1, h2⟩
            rw [hρ.1 h1] at h2
            exact h2
          · intro h
            exact ⟨o ℓ, rfl, h⟩
        · apply imp_congr_right
          intro hl
          simp only [keyOf, if_neg (not_lt.mpr hl)]
  · -- part (ii)
    have hK := (mem_Kkey ρ wt η L (κ, k)).mp hκ
    have hk1 : k - 1 = (ℓ : ℕ) := by omega
    have hbox : keyBox D ρ κ k =
        (D.Prel o'.1).biUnion (fun p => keyBox D ρ (Function.update κ ℓ p) (k - 1)) := by
      ext r
      rw [mem_keyBox, Finset.mem_biUnion]
      simp only [mem_keyBox, hk1]
      constructor
      · intro h
        have hrℓ : r ℓ ∈ D.Prel o'.1 := by
          obtain ⟨o'', h1, h2⟩ := (h ℓ).1 (by omega)
          rw [← ho'] at h1
          rwa [hρ.1 h1] at h2
        refine ⟨r ℓ, hrℓ, fun m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
        · have hne : m ≠ ℓ := fun h => by rw [h] at hm; exact lt_irrefl _ hm
          rw [Function.update_of_ne hne]
          exact (h m).1 (by omega)
        · by_cases hme : m = ℓ
          · subst hme
            simp
          · rw [Function.update_of_ne hme]
            have : (m : ℕ) ≠ ℓ := fun h => hme (Fin.ext h)
            exact (h m).2 (by omega)
      · rintro ⟨p, hp, h⟩ m
        refine ⟨fun hm => ?_, fun hm => ?_⟩
        · by_cases hme : m = ℓ
          · subst hme
            have := (h m).2 le_rfl
            rw [Function.update_self] at this
            exact ⟨o', ho', this ▸ hp⟩
          · have hm' : (m : ℕ) < ℓ := by
              have : (m : ℕ) ≠ ℓ := fun h => hme (Fin.ext h)
              omega
            have := (h m).1 hm'
            rwa [Function.update_of_ne hme] at this
        · have hme : m ≠ ℓ := fun h => by rw [h] at hm; omega
          have := (h m).2 (by omega)
          rwa [Function.update_of_ne hme] at this
    have hdisj : ((D.Prel o'.1 : Set P)).PairwiseDisjoint
        (fun p => keyBox D ρ (Function.update κ ℓ p) (k - 1)) := by
      intro p₁ _ p₂ _ hne
      show Disjoint (keyBox D ρ (Function.update κ ℓ p₁) (k - 1))
        (keyBox D ρ (Function.update κ ℓ p₂) (k - 1))
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rw [mem_keyBox] at hr1 hr2
      have e1 := (hr1 ℓ).2 (by omega)
      have e2 := (hr2 ℓ).2 (by omega)
      rw [Function.update_self] at e1 e2
      exact hne (e1.symm.trans e2)
    have hmem : ∀ p ∈ D.Prel o'.1, (Function.update κ ℓ p, k - 1) ∈ Kkey ρ wt η L := by
      intro p hp
      rw [mem_Kkey]
      refine ⟨?_, by simp only; omega, fun m hm => ?_⟩
      · unfold IsLight
        calc ∑ m, wt (Function.update κ ℓ p m) ≤ ∑ m, wt (κ m) := by
              apply Finset.sum_le_sum
              intro m _
              by_cases hme : m = ℓ
              · subst hme
                rw [Function.update_self, ← ho']
                exact hwt.2.1 o' p hp
              · rw [Function.update_of_ne hme]
          _ ≤ 2 * L * η := hK.1
      · simp only at hm
        have hme : m ≠ ℓ := fun h => by rw [h] at hm; omega
        simp only
        rw [Function.update_of_ne hme]
        exact hK.2.2 m (by omega)
    refine ⟨hbox, hdisj, hmem, ?_, Finset.card_le_univ _⟩
    rw [hbox, Finset.sum_biUnion hdisj]
  · -- part (iii)
    ext r
    rw [mem_keyBox, Finset.mem_singleton]
    constructor
    · intro h
      funext m
      exact (h m).2 (Nat.zero_le _)
    · rintro rfl m
      exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
