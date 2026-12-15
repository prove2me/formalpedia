-- Prove2me | solution 1 for CascadeCC.second_moment_sum
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:52:44.874488+00:00
-- url     : https://prove2.me/submissions/9eb6c186-8fd7-4c63-a83f-ce747854a5b6

import Mathlib
import Definitions.hex_d2.hex_a3.Def_CascadeCC_Analysis

open CascadeCC

namespace CascadeCCAux3

section PathLaw
variable {A O : Type*} [Fintype O]

/-- Expectation of a function of the list of the first `n` outcomes. -/
noncomputable def EL (P : A → O → ℝ) (π : List O → A) (n : ℕ) (f : List O → ℝ) : ℝ :=
  ∑ ω : Fin n → O, pathMass P π ω * f (List.ofFn ω)

lemma ofFn_snoc {n : ℕ} (ω : Fin n → O) (o : O) :
    List.ofFn (Fin.snoc ω o : Fin (n + 1) → O) = List.ofFn ω ++ [o] := by
  rw [List.ofFn_succ']
  simp

lemma pathMass_snoc (P : A → O → ℝ) (π : List O → A) {n : ℕ} (ω : Fin n → O) (o : O) :
    pathMass P π (Fin.snoc ω o : Fin (n + 1) → O) = pathMass P π ω * P (π (List.ofFn ω)) o := by
  unfold pathMass
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.snoc_castSucc]
    congr 2
    unfold pathPrefix
    rw [ofFn_snoc, List.take_append_of_le_length (by simp)]
    rfl
  · simp only [Fin.snoc_last]
    congr 2
    unfold pathPrefix
    rw [ofFn_snoc]
    simp

lemma EL_succ (P : A → O → ℝ) (π : List O → A) (n : ℕ) (f : List O → ℝ) :
    EL P π (n + 1) f = EL P π n (fun l => ∑ o, P (π l) o * f (l ++ [o])) := by
  unfold EL
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => O)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  have : (Fin.snocEquiv (fun _ : Fin (n + 1) => O)) (o, ω) = (Fin.snoc ω o : Fin (n + 1) → O) := rfl
  rw [this, pathMass_snoc, ofFn_snoc]
  ring

lemma EL_congr (P : A → O → ℝ) (π : List O → A) (n : ℕ) (f g : List O → ℝ)
    (h : ∀ l : List O, l.length = n → f l = g l) : EL P π n f = EL P π n g := by
  unfold EL
  apply Finset.sum_congr rfl
  intro ω _
  rw [h _ (by simp)]

lemma pathMass_nonneg (P : A → O → ℝ) (π : List O → A) (hP : ∀ l o, 0 ≤ P (π l) o) {n : ℕ}
    (ω : Fin n → O) : 0 ≤ pathMass P π ω :=
  Finset.prod_nonneg fun _ _ => hP _ _

lemma EL_mono (P : A → O → ℝ) (π : List O → A) (hP : ∀ l o, 0 ≤ P (π l) o) (n : ℕ)
    (f g : List O → ℝ) (h : ∀ l : List O, l.length = n → f l ≤ g l) :
    EL P π n f ≤ EL P π n g := by
  unfold EL
  apply Finset.sum_le_sum
  intro ω _
  exact mul_le_mul_of_nonneg_left (h _ (by simp)) (pathMass_nonneg P π hP ω)

lemma EL_const (P : A → O → ℝ) (π : List O → A) (hP1 : ∀ a, ∑ o, P a o = 1) (c : ℝ) :
    ∀ n : ℕ, EL P π n (fun _ => c) = c := by
  intro n
  induction n with
  | zero => simp [EL, pathMass]
  | succ n ih =>
    rw [EL_succ]
    rw [EL_congr P π n _ (fun _ => c)]
    · exact ih
    · intro l _; rw [← Finset.sum_mul, hP1, one_mul]

lemma EL_add_mul (P : A → O → ℝ) (π : List O → A) (n : ℕ) (f g : List O → ℝ) (c : ℝ) :
    EL P π n (fun l => f l + g l * c) = EL P π n f + EL P π n g * c := by
  unfold EL
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _; ring

lemma EL_take (P : A → O → ℝ) (π : List O → A) (hP1 : ∀ a, ∑ o, P a o = 1) (s : ℕ)
    (g : List O → ℝ) : ∀ n : ℕ, s ≤ n → EL P π n (fun l => g (l.take s)) = EL P π s g := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    apply EL_congr
    intro l hl
    rw [← hl, List.take_length]
  | succ n hn ih =>
    rw [EL_succ, ← ih]
    apply EL_congr
    intro l hl
    have : ∀ o, (l ++ [o]).take s = l.take s := fun o =>
      List.take_append_of_le_length (by omega)
    simp only [this]
    rw [← Finset.sum_mul, hP1, one_mul]

end PathLaw

variable {J : ℕ}

lemma arrival_zero (M : Instance J) (a : Fin J → ℝ) (h : 0 < J) :
    arrival M a ⟨0, h⟩ = M.lam := by
  unfold arrival
  have : (Finset.univ.filter (fun i : Fin J => i < ⟨0, h⟩)) = ∅ := by
    ext i; simp [Fin.lt_def]
  rw [this]; simp

lemma arrival_succ (M : Instance J) (a : Fin J → ℝ) (j : ℕ) (h : j + 1 < J) :
    arrival M a ⟨j + 1, h⟩ =
      arrival M a ⟨j, by omega⟩ * ((1 - a ⟨j, by omega⟩) * M.zeta ⟨j, by omega⟩) := by
  unfold arrival
  have : (Finset.univ.filter (fun i : Fin J => i < ⟨j + 1, h⟩)) =
      insert (⟨j, by omega⟩ : Fin J) (Finset.univ.filter (fun i : Fin J => i < ⟨j, by omega⟩)) := by
    ext i; simp [Fin.lt_def, Fin.ext_iff]; omega
  rw [this, Finset.prod_insert (by simp)]
  ring

lemma arrival_nonneg (M : Instance J) (a : Fin J → ℝ) (ha : ∀ j, a j ∈ Set.Icc 0 M.u) (j : Fin J) :
    0 ≤ arrival M a j := by
  unfold arrival
  apply mul_nonneg M.lam_mem.1
  apply Finset.prod_nonneg
  intro i _
  have := (ha i).2
  have := M.u_mem.2
  exact mul_nonneg (by linarith) (M.zeta_mem i).1.le

lemma sum_purchase_le (M : Instance J) (a : Fin J → ℝ) (ha : ∀ j, a j ∈ Set.Icc 0 M.u) :
    ∑ j, purchase M a j ≤ 1 := by
  have key : ∀ m : ℕ, m ≤ J →
      ∑ i ∈ Finset.range m, (if h : i < J then purchase M a ⟨i, h⟩ else 0) ≤
        M.lam - (if h : m < J then arrival M a ⟨m, h⟩ else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      by_cases h : 0 < J
      · simp [h, arrival_zero]
      · simp [h, M.lam_mem.1]
    | succ m ih =>
      intro hm
      have hmJ : m < J := by omega
      have ih' := ih hmJ.le
      rw [Finset.sum_range_succ]
      simp only [hmJ, dif_pos] at ih' ⊢
      have hσ := arrival_nonneg M a ha ⟨m, hmJ⟩
      have ham := ha ⟨m, hmJ⟩
      have hu := M.u_mem.2
      have hz := M.zeta_mem ⟨m, hmJ⟩
      have hnn : 0 ≤ arrival M a ⟨m, hmJ⟩ * (1 - a ⟨m, hmJ⟩) :=
        mul_nonneg hσ (by linarith [ham.2])
      by_cases h : m + 1 < J
      · simp only [h, dif_pos]
        rw [arrival_succ]
        unfold purchase at ih' ⊢
        have : arrival M a ⟨m, hmJ⟩ * ((1 - a ⟨m, hmJ⟩) * M.zeta ⟨m, hmJ⟩) ≤
            arrival M a ⟨m, hmJ⟩ * (1 - a ⟨m, hmJ⟩) := by
          nlinarith [mul_nonneg hnn (sub_nonneg.2 hz.2)]
        linarith
      · simp only [h, dif_neg, not_false_eq_true]
        unfold purchase at ih' ⊢
        linarith
  have := key J le_rfl
  simp only [lt_irrefl, dif_neg, not_false_eq_true, sub_zero] at this
  rw [Finset.sum_range] at this
  simp only [Fin.is_lt, dif_pos, Fin.eta] at this
  exact this.trans M.lam_mem.2

lemma appliedRate_mem (M : Instance J) (a : Fin J → ℝ) (s : CCState J) (j : Fin J) :
    appliedRate M a s j ∈ Set.Icc 0 M.u := by
  unfold appliedRate
  split_ifs with h
  · exact h.2
  · exact ⟨le_rfl, M.u_mem.1.le⟩

lemma outcomeProb_nonneg (M : Instance J) (a : Fin J → ℝ) (ha : ∀ j, a j ∈ Set.Icc 0 M.u)
    (o : Option (Fin J)) : 0 ≤ outcomeProb M a o := by
  cases o with
  | none => simp only [outcomeProb]; linarith [sum_purchase_le M a ha]
  | some j => simp only [outcomeProb]; exact mul_nonneg (arrival_nonneg M a ha j) (ha j).1

lemma outcomeProb_sum (M : Instance J) (a : Fin J → ℝ) : ∑ o, outcomeProb M a o = 1 := by
  rw [Fintype.sum_option]
  simp [outcomeProb]

lemma outcomeProb_ind (M : Instance J) (a : Fin J → ℝ) (j : Fin J) :
    ∑ o, outcomeProb M a o * (if o = some j then (1 : ℝ) else 0) = purchase M a j := by
  simp [outcomeProb]

lemma ccFold_append (M : Instance J) (N : ℕ) (a : Fin J → ℝ) (l : List (Option (Fin J)))
    (o : Option (Fin J)) : ∀ (t : ℕ) (s : CCState J),
    ccFold M N a t s (l ++ [o]) = ccStep M N a (t + l.length) (ccFold M N a t s l) o := by
  induction l with
  | nil => intro t s; simp [ccFold]
  | cons x l ih =>
    intro t s
    simp only [List.cons_append, ccFold, List.length_cons]
    rw [ih]
    congr 1
    omega

/-- The policy's kernel is a probability kernel. -/
noncomputable abbrev Pk (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) :
    (List (Option (Fin J)) → Option (Fin J) → ℝ) :=
  fun l o => outcomeProb M (ccPolicy M N Y a l) o

lemma moment_step (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (Y : Fin J → ℕ) (j : Fin J) (s : ℕ) :
    EL (outcomeProb M) (ccPolicy M N Y a) (s + 1)
        (fun l => ((ccState M N Y a l).corr j) ^ 2) ≤
      EL (outcomeProb M) (ccPolicy M N Y a) s (fun l => ((ccState M N Y a l).corr j) ^ 2) +
        1 / 4 * (((N : ℝ) - s - 1)⁻¹) ^ 2 := by
  rw [EL_succ]
  obtain ⟨q, hq⟩ : ∃ q : List (Option (Fin J)) → ℝ,
      ∀ l, q l = purchase M (appliedRate M a (ccState M N Y a l)) j := ⟨_, fun _ => rfl⟩
  have e : EL (outcomeProb M) (ccPolicy M N Y a) s
      (fun l => ∑ o, outcomeProb M (ccPolicy M N Y a l) o * ((ccState M N Y a (l ++ [o])).corr j) ^ 2) =
      EL (outcomeProb M) (ccPolicy M N Y a) s
        (fun l => ((ccState M N Y a l).corr j) ^ 2 + (q l * (1 - q l)) * (((N : ℝ) - s - 1)⁻¹) ^ 2) := by
    apply EL_congr
    intro l hl
    have hst : ∀ o, (ccState M N Y a (l ++ [o])).corr j = (ccState M N Y a l).corr j +
        ((if o = some j then (1 : ℝ) else 0) - q l) * ((N : ℝ) - s - 1)⁻¹ := by
      intro o
      unfold ccState
      rw [ccFold_append, zero_add, hl, hq]
      simp only [ccStep, div_eq_mul_inv, ccState]
    simp only [hst]
    have h0 := outcomeProb_sum M (ccPolicy M N Y a l)
    have h1 : ∑ o, outcomeProb M (ccPolicy M N Y a l) o * (if o = some j then (1 : ℝ) else 0) = q l := by
      rw [hq]; exact outcomeProb_ind M (ccPolicy M N Y a l) j
    set D := (ccState M N Y a l).corr j
    set c := ((N : ℝ) - s - 1)⁻¹
    have expand : ∀ o : Option (Fin J), outcomeProb M (ccPolicy M N Y a l) o *
        (D + ((if o = some j then (1 : ℝ) else 0) - q l) * c) ^ 2 =
        outcomeProb M (ccPolicy M N Y a l) o * (D - q l * c) ^ 2 +
        (outcomeProb M (ccPolicy M N Y a l) o * (if o = some j then (1 : ℝ) else 0)) *
          (2 * (D - q l * c) * c + c ^ 2) := by
      intro o
      by_cases ho : o = some j
      · simp only [ho, if_true]; ring
      · simp only [ho, if_false]; ring
    simp only [expand]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0, h1]
    ring
  rw [e, EL_add_mul]
  have hle : EL (outcomeProb M) (ccPolicy M N Y a) s (fun l => q l * (1 - q l)) ≤ 1 / 4 := by
    have hnn : ∀ (l : List (Option (Fin J))) (o : Option (Fin J)),
        0 ≤ outcomeProb M (ccPolicy M N Y a l) o := fun l o =>
      outcomeProb_nonneg M _ (fun i => appliedRate_mem M a (ccState M N Y a l) i) o
    have := EL_mono (outcomeProb M) (ccPolicy M N Y a) hnn s (fun l => q l * (1 - q l))
      (fun _ => 1 / 4) (fun l _ => by nlinarith [sq_nonneg (q l - 1 / 2)])
    rwa [EL_const _ _ (outcomeProb_sum M)] at this
  have := mul_le_mul_of_nonneg_right hle (sq_nonneg (((N : ℝ) - s - 1)⁻¹))
  linarith

end CascadeCCAux3

open CascadeCCAux3 in
theorem solution {J : ℕ} (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (hN : 1 ≤ N) (Y : Fin J → ℕ)
    (j : Fin J) :
    ∑ s ∈ Finset.range N, ccExpect M N Y a (fun ω => (delta M N Y a ω s j) ^ 2) ≤
      1 + Real.log N := by
  set m : ℕ → ℝ := fun s => EL (outcomeProb M) (ccPolicy M N Y a) s
    (fun l => ((ccState M N Y a l).corr j) ^ 2) with hm
  have hexp : ∀ s ∈ Finset.range N, ccExpect M N Y a (fun ω => (delta M N Y a ω s j) ^ 2) = m s := by
    intro s hs
    have hs' : s ≤ N := (Finset.mem_range.1 hs).le
    rw [hm]
    simp only
    rw [← EL_take (outcomeProb M) (ccPolicy M N Y a) (outcomeProb_sum M) s _ N hs']
    rfl
  rw [Finset.sum_congr rfl hexp]
  have hbound : ∀ s : ℕ, s < N → m s ≤ 1 / (2 * ((N : ℝ) - s)) - 1 / (2 * (N : ℝ)) := by
    intro s
    induction s with
    | zero =>
      intro _
      have : m 0 = 0 := by simp [hm, EL, ccState, ccFold]
      rw [this]; simp
    | succ s ih =>
      intro hs
      have ih' := ih (by omega)
      have hstep := moment_step M a N Y j s
      have hx : (1 : ℝ) ≤ (N : ℝ) - s - 1 := by
        have : ((s + 1 + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hs
        push_cast at this; linarith
      set x := (N : ℝ) - s - 1 with hxdef
      have e1 : (N : ℝ) - s = x + 1 := by rw [hxdef]; ring
      have e2 : (N : ℝ) - ((s + 1 : ℕ) : ℝ) = x := by rw [hxdef]; push_cast; ring
      rw [e2]
      rw [e1] at ih'
      have key : 1 / (2 * (x + 1)) + 1 / 4 * (x⁻¹) ^ 2 ≤ 1 / (2 * x) := by
        have hx0 : 0 < x := by linarith
        rw [show (1 : ℝ) / 4 * (x⁻¹) ^ 2 = 1 / (4 * x ^ 2) by field_simp,
          div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hx0 hx0, mul_pos (mul_pos hx0 hx0) hx0]
      have : m (s + 1) ≤ m s + 1 / 4 * (x⁻¹) ^ 2 := hstep
      linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc ∑ s ∈ Finset.range N, m s
      ≤ ∑ s ∈ Finset.range N, 1 / (2 * (((N - 1 - s : ℕ) : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro s hs
        have hs' := Finset.mem_range.1 hs
        have := hbound s hs'
        have e : ((N - 1 - s : ℕ) : ℝ) + 1 = (N : ℝ) - s := by
          have : N - 1 - s + 1 + s = N := by omega
          have h2 : ((N - 1 - s + 1 + s : ℕ) : ℝ) = N := by exact_mod_cast this
          push_cast at h2; linarith
        rw [e]
        have : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) := by positivity
        linarith
    _ = ∑ i ∈ Finset.range N, 1 / (2 * ((i : ℝ) + 1)) :=
        Finset.sum_range_reflect (fun i => 1 / (2 * ((i : ℝ) + 1))) N
    _ = ((harmonic N : ℚ) : ℝ) / 2 := by
        rw [harmonic]; push_cast; rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; field_simp
    _ ≤ (1 + Real.log N) / 2 := by
        have := harmonic_le_one_add_log N; linarith
    _ ≤ 1 + Real.log N := by
        have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
        linarith
