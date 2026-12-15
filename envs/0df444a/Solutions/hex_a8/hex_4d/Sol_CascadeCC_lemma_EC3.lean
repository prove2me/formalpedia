-- Prove2me | solution 1 for CascadeCC.lemma_EC3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:57:43.573975+00:00
-- url     : https://prove2.me/submissions/b59afa8c-d7a7-4462-beaf-f63346466edf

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


noncomputable def qf (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (j : Fin J)
    (l : List (Option (Fin J))) : ℝ :=
  purchase M (appliedRate M a (ccState M N Y a l)) j

lemma kernel_nonneg (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ)
    (l : List (Option (Fin J))) (o : Option (Fin J)) :
    0 ≤ outcomeProb M (ccPolicy M N Y a l) o :=
  outcomeProb_nonneg M _ (fun i => appliedRate_mem M a (ccState M N Y a l) i) o

lemma qf_mem (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (j : Fin J)
    (l : List (Option (Fin J))) : 0 ≤ qf M N Y a j l ∧ qf M N Y a j l ≤ 1 := by
  have hmem := fun i => appliedRate_mem M a (ccState M N Y a l) i
  have h0 : ∀ i, 0 ≤ purchase M (appliedRate M a (ccState M N Y a l)) i :=
    fun i => mul_nonneg (arrival_nonneg M _ hmem i) (hmem i).1
  refine ⟨h0 j, ?_⟩
  have := sum_purchase_le M _ hmem
  have h2 := Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ j)
  unfold qf; linarith

lemma step_id (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (Y : Fin J → ℕ) (j : Fin J)
    (l : List (Option (Fin J))) :
    ∑ o, outcomeProb M (ccPolicy M N Y a l) o * ((ccState M N Y a (l ++ [o])).corr j) ^ 2 =
      ((ccState M N Y a l).corr j) ^ 2 +
        (qf M N Y a j l * (1 - qf M N Y a j l)) * (((N : ℝ) - l.length - 1)⁻¹) ^ 2 := by
  have hst : ∀ o, (ccState M N Y a (l ++ [o])).corr j = (ccState M N Y a l).corr j +
      ((if o = some j then (1 : ℝ) else 0) - qf M N Y a j l) * ((N : ℝ) - l.length - 1)⁻¹ := by
    intro o
    unfold ccState qf
    rw [ccFold_append, zero_add]
    simp only [ccStep, div_eq_mul_inv, ccState]
  simp only [hst]
  have h0 := outcomeProb_sum M (ccPolicy M N Y a l)
  have h1 : ∑ o, outcomeProb M (ccPolicy M N Y a l) o * (if o = some j then (1 : ℝ) else 0) =
      qf M N Y a j l := outcomeProb_ind M (ccPolicy M N Y a l) j
  generalize qf M N Y a j l = q at *
  generalize (ccState M N Y a l).corr j = D at *
  generalize ((N : ℝ) - l.length - 1)⁻¹ = c at *
  have expand : ∀ o : Option (Fin J), outcomeProb M (ccPolicy M N Y a l) o *
      (D + ((if o = some j then (1 : ℝ) else 0) - q) * c) ^ 2 =
      outcomeProb M (ccPolicy M N Y a l) o * (D - q * c) ^ 2 +
      (outcomeProb M (ccPolicy M N Y a l) o * (if o = some j then (1 : ℝ) else 0)) *
        (2 * (D - q * c) * c + c ^ 2) := by
    intro o
    by_cases ho : o = some j
    · simp only [ho, if_true]; ring
    · simp only [ho, if_false]; ring
  simp only [expand]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0, h1]
  ring

lemma moment_step (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (Y : Fin J → ℕ) (j : Fin J) (s : ℕ) :
    EL (outcomeProb M) (ccPolicy M N Y a) (s + 1)
        (fun l => ((ccState M N Y a l).corr j) ^ 2) ≤
      EL (outcomeProb M) (ccPolicy M N Y a) s (fun l => ((ccState M N Y a l).corr j) ^ 2) +
        1 / 4 * (((N : ℝ) - s - 1)⁻¹) ^ 2 := by
  rw [EL_succ]
  have e : EL (outcomeProb M) (ccPolicy M N Y a) s
      (fun l => ∑ o, outcomeProb M (ccPolicy M N Y a l) o * ((ccState M N Y a (l ++ [o])).corr j) ^ 2) =
      EL (outcomeProb M) (ccPolicy M N Y a) s
        (fun l => ((ccState M N Y a l).corr j) ^ 2 +
          (qf M N Y a j l * (1 - qf M N Y a j l)) * (((N : ℝ) - s - 1)⁻¹) ^ 2) := by
    apply EL_congr
    intro l hl
    rw [step_id, hl]
  rw [e, EL_add_mul]
  have hle : EL (outcomeProb M) (ccPolicy M N Y a) s
      (fun l => qf M N Y a j l * (1 - qf M N Y a j l)) ≤ 1 / 4 := by
    have := EL_mono (outcomeProb M) (ccPolicy M N Y a) (kernel_nonneg M N Y a) s
      (fun l => qf M N Y a j l * (1 - qf M N Y a j l))
      (fun _ => 1 / 4) (fun l _ => by nlinarith [sq_nonneg (qf M N Y a j l - 1 / 2)])
    rwa [EL_const _ _ (outcomeProb_sum M)] at this
  have := mul_le_mul_of_nonneg_right hle (sq_nonneg (((N : ℝ) - s - 1)⁻¹))
  linarith

lemma ccExpect_prefix (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (Y : Fin J → ℕ) (s : ℕ) (hs : s ≤ N)
    (g : List (Option (Fin J)) → ℝ) :
    ccExpect M N Y a (fun ω => g (pathPrefix ω s)) = EL (outcomeProb M) (ccPolicy M N Y a) s g := by
  rw [← EL_take (outcomeProb M) (ccPolicy M N Y a) (outcomeProb_sum M) s _ N hs]
  rfl

lemma sms (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (hN : 1 ≤ N) (Y : Fin J → ℕ) (j : Fin J) :
    ∑ s ∈ Finset.range N, EL (outcomeProb M) (ccPolicy M N Y a) s
      (fun l => ((ccState M N Y a l).corr j) ^ 2) ≤ 1 + Real.log N := by
  set m : ℕ → ℝ := fun s => EL (outcomeProb M) (ccPolicy M N Y a) s
    (fun l => ((ccState M N Y a l).corr j) ^ 2) with hm
  show ∑ s ∈ Finset.range N, m s ≤ 1 + Real.log N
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


section Kolmogorov
variable {A O : Type*} [Fintype O]

lemma EL_nonneg (P : A → O → ℝ) (π : List O → A) (hP : ∀ l o, 0 ≤ P (π l) o) (n : ℕ)
    (f : List O → ℝ) (h : ∀ l : List O, l.length = n → 0 ≤ f l) : 0 ≤ EL P π n f := by
  unfold EL
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (pathMass_nonneg P π hP ω) (h _ (by simp))

lemma EL_finsum (P : A → O → ℝ) (π : List O → A) (n : ℕ) {ι : Type*} (S : Finset ι)
    (f : ι → List O → ℝ) :
    EL P π n (fun l => ∑ i ∈ S, f i l) = ∑ i ∈ S, EL P π n (f i) := by
  unfold EL
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.mul_sum]

lemma EL_const_mul (P : A → O → ℝ) (π : List O → A) (n : ℕ) (f : List O → ℝ) (c : ℝ) :
    EL P π n (fun l => c * f l) = c * EL P π n f := by
  unfold EL
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _; ring

end Kolmogorov

open scoped Classical in
noncomputable def hitF (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (φ : ℝ)
    (l : List (Option (Fin J))) : ℝ :=
  if φ ≤ ‖(ccState M N Y a l).corr‖ then 1 else 0

open scoped Classical in
noncomputable def UU (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (φ : ℝ)
    (l : List (Option (Fin J))) : ℝ :=
  if ∃ i, i ≤ l.length ∧ φ ≤ ‖(ccState M N Y a (l.take i)).corr‖ then 1 else 0

noncomputable def GG (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ)
    (l : List (Option (Fin J))) : ℝ :=
  ∑ j, ((ccState M N Y a l).corr j) ^ 2

lemma GG_nonneg (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ)
    (l : List (Option (Fin J))) : 0 ≤ GG M N Y a l :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma UU_mem (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (φ : ℝ)
    (l : List (Option (Fin J))) : 0 ≤ UU M N Y a φ l ∧ UU M N Y a φ l ≤ 1 := by
  unfold UU; split_ifs <;> simp

lemma hit_GG (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (φ : ℝ) (hφ : 0 < φ)
    (l : List (Option (Fin J))) : 0 ≤ hitF M N Y a φ l * (GG M N Y a l - φ ^ 2) := by
  unfold hitF
  split_ifs with h
  · rw [one_mul, sub_nonneg]
    by_contra hlt
    rw [not_le] at hlt
    have hr : Real.sqrt (GG M N Y a l) < φ := (Real.sqrt_lt' hφ).2 hlt
    have : ‖(ccState M N Y a l).corr‖ ≤ Real.sqrt (GG M N Y a l) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      rw [Real.norm_eq_abs]
      apply Real.abs_le_sqrt
      exact Finset.single_le_sum (f := fun j => ((ccState M N Y a l).corr j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    linarith
  · simp

lemma UU_append (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (φ : ℝ)
    (l : List (Option (Fin J))) (o : Option (Fin J)) :
    UU M N Y a φ (l ++ [o]) =
      UU M N Y a φ l + (1 - UU M N Y a φ l) * hitF M N Y a φ (l ++ [o]) := by
  have key : (∃ i, i ≤ (l ++ [o]).length ∧ φ ≤ ‖(ccState M N Y a ((l ++ [o]).take i)).corr‖) ↔
      ((∃ i, i ≤ l.length ∧ φ ≤ ‖(ccState M N Y a (l.take i)).corr‖) ∨
        φ ≤ ‖(ccState M N Y a (l ++ [o])).corr‖) := by
    constructor
    · rintro ⟨i, hi, h⟩
      by_cases hil : i ≤ l.length
      · left; refine ⟨i, hil, ?_⟩
        rwa [List.take_append_of_le_length hil] at h
      · right
        rwa [List.take_of_length_le (by simp at hi ⊢; omega)] at h
    · rintro (⟨i, hi, h⟩ | h)
      · refine ⟨i, by simp; omega, ?_⟩
        rwa [List.take_append_of_le_length hi]
      · refine ⟨(l ++ [o]).length, le_rfl, ?_⟩
        rwa [List.take_length]
  unfold UU hitF
  by_cases h1 : ∃ i, i ≤ l.length ∧ φ ≤ ‖(ccState M N Y a (l.take i)).corr‖
  · rw [if_pos (key.2 (Or.inl h1)), if_pos h1]; ring
  · by_cases h2 : φ ≤ ‖(ccState M N Y a (l ++ [o])).corr‖
    · rw [if_pos (key.2 (Or.inr h2)), if_neg h1, if_pos h2]; ring
    · rw [if_neg (fun h => (key.1 h).elim h1 h2), if_neg h1, if_neg h2]; ring

lemma GG_step (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (Y : Fin J → ℕ)
    (l : List (Option (Fin J))) :
    GG M N Y a l ≤ ∑ o, outcomeProb M (ccPolicy M N Y a l) o * GG M N Y a (l ++ [o]) := by
  unfold GG
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [step_id]
  have := qf_mem M N Y a j l
  have : 0 ≤ qf M N Y a j l * (1 - qf M N Y a j l) := mul_nonneg this.1 (by linarith)
  have := mul_nonneg this (sq_nonneg (((N : ℝ) - l.length - 1)⁻¹))
  linarith

lemma kolm (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (Y : Fin J → ℕ) (φ : ℝ) (hφ : 0 < φ) :
    ∀ s : ℕ, 0 ≤ EL (outcomeProb M) (ccPolicy M N Y a) s
      (fun l => UU M N Y a φ l * (GG M N Y a l - φ ^ 2)) := by
  intro s
  induction s with
  | zero =>
    apply EL_nonneg _ _ (kernel_nonneg M N Y a)
    intro l hl
    have : l = [] := List.length_eq_zero_iff.1 hl
    subst this
    have : UU M N Y a φ [] = 0 := by
      unfold UU
      rw [if_neg]
      rintro ⟨i, _, h⟩
      simp [ccState, ccFold] at h
      linarith
    rw [this]; simp
  | succ s ih =>
    rw [EL_succ]
    refine le_trans ih (EL_mono _ _ (kernel_nonneg M N Y a) s _ _ ?_)
    intro l _
    have hU := UU_mem M N Y a φ l
    have h0 := outcomeProb_sum M (ccPolicy M N Y a l)
    have t1 : ∀ o ∈ Finset.univ, outcomeProb M (ccPolicy M N Y a l) o *
        (UU M N Y a φ l * (GG M N Y a (l ++ [o]) - φ ^ 2)) ≤
        outcomeProb M (ccPolicy M N Y a l) o *
          (UU M N Y a φ (l ++ [o]) * (GG M N Y a (l ++ [o]) - φ ^ 2)) := by
      intro o _
      apply mul_le_mul_of_nonneg_left _ (kernel_nonneg M N Y a l o)
      rw [UU_append]
      have := mul_nonneg (sub_nonneg.2 hU.2) (hit_GG M N Y a φ hφ (l ++ [o]))
      nlinarith
    refine le_trans ?_ (Finset.sum_le_sum t1)
    have e : ∑ o, outcomeProb M (ccPolicy M N Y a l) o *
        (UU M N Y a φ l * (GG M N Y a (l ++ [o]) - φ ^ 2)) =
        UU M N Y a φ l * ((∑ o, outcomeProb M (ccPolicy M N Y a l) o * GG M N Y a (l ++ [o])) -
          φ ^ 2 * ∑ o, outcomeProb M (ccPolicy M N Y a l) o) := by
      have hh : ∀ o, outcomeProb M (ccPolicy M N Y a l) o *
          (UU M N Y a φ l * (GG M N Y a (l ++ [o]) - φ ^ 2)) =
          UU M N Y a φ l * (outcomeProb M (ccPolicy M N Y a l) o * GG M N Y a (l ++ [o])) -
            UU M N Y a φ l * φ ^ 2 * outcomeProb M (ccPolicy M N Y a l) o := by intro o; ring
      simp only [hh]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [e, h0]
    apply mul_le_mul_of_nonneg_left _ hU.1
    have := GG_step M a N Y l
    linarith

lemma maximal (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (Y : Fin J → ℕ) (φ : ℝ) (hφ : 0 < φ)
    (s : ℕ) :
    φ ^ 2 * EL (outcomeProb M) (ccPolicy M N Y a) s (UU M N Y a φ) ≤
      ∑ j, EL (outcomeProb M) (ccPolicy M N Y a) s (fun l => ((ccState M N Y a l).corr j) ^ 2) := by
  have h1 := kolm M a N Y φ hφ s
  rw [← EL_finsum, ← EL_const_mul]
  have h2 : EL (outcomeProb M) (ccPolicy M N Y a) s
      (fun l => UU M N Y a φ l * (GG M N Y a l - φ ^ 2)) ≤
      EL (outcomeProb M) (ccPolicy M N Y a) s
        (fun l => GG M N Y a l - φ ^ 2 * UU M N Y a φ l) := by
    apply EL_mono _ _ (kernel_nonneg M N Y a)
    intro l _
    have hU := UU_mem M N Y a φ l
    have hG := GG_nonneg M N Y a l
    nlinarith
  have h3 : EL (outcomeProb M) (ccPolicy M N Y a) s
        (fun l => GG M N Y a l - φ ^ 2 * UU M N Y a φ l) =
      EL (outcomeProb M) (ccPolicy M N Y a) s (fun l => GG M N Y a l) -
        EL (outcomeProb M) (ccPolicy M N Y a) s (fun l => φ ^ 2 * UU M N Y a φ l) := by
    unfold EL
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ω _; ring
  rw [h3] at h2
  have : (fun l => ∑ i, (ccState M N Y a l).corr i ^ 2) = fun l => GG M N Y a l := rfl
  rw [this]
  linarith

lemma tau_bound (M : Instance J) (a : Fin J → ℝ) (N : ℕ) (Y : Fin J → ℕ) (φ : ℝ)
    (ω : Fin N → Option (Fin J)) :
    (N : ℝ) - tau M N Y a φ ω ≤
      ∑ s ∈ Finset.range N, UU M N Y a φ (pathPrefix ω s) := by
  classical
  have hnn : ∀ s ∈ Finset.range N, 0 ≤ UU M N Y a φ (pathPrefix ω s) :=
    fun s _ => (UU_mem M N Y a φ _).1
  unfold tau
  split_ifs with h
  · set s0 := Nat.find h with hs0
    obtain ⟨hs0N, hhit⟩ := Nat.find_spec h
    have hone : ∀ s ∈ Finset.Ico s0 N, UU M N Y a φ (pathPrefix ω s) = 1 := by
      intro s hs
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hs
      unfold UU
      rw [if_pos]
      refine ⟨s0, ?_, ?_⟩
      · simp [pathPrefix]; omega
      · have : (pathPrefix ω s).take s0 = pathPrefix ω s0 := by
          unfold pathPrefix
          rw [List.take_take, min_eq_left h1]
        rw [this]; exact hhit
    have hsub : Finset.Ico s0 N ⊆ Finset.range N := by
      intro x hx; simp at hx ⊢; omega
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s hs _ => hnn s hs)
    rw [Finset.sum_congr rfl hone] at this
    simp at this
    have hc : ((N - s0 : ℕ) : ℝ) = (N : ℝ) - s0 := by
      rw [Nat.cast_sub hs0N.le]
    push_cast
    linarith
  · simp only [sub_self]
    exact Finset.sum_nonneg hnn

end CascadeCCAux3

open CascadeCCAux3 in
theorem solution {J : ℕ} (M : Instance J) (a : Fin J → ℝ) (φ : ℝ) (hφ : 0 < φ) :
    ∃ Ψ : ℝ, 0 < Ψ ∧ ∀ (N : ℕ) (Y : Fin J → ℕ), 1 ≤ N →
      ccExpect M N Y a (fun ω => (N : ℝ) - tau M N Y a φ ω) ≤ 1 + Ψ * Real.log N := by
  have hφ2 : 0 < φ ^ 2 := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := (J : ℝ) / φ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c * (1 + 1 / Real.log 2) + 1, by positivity, ?_⟩
  intro N Y hN
  -- the general bound
  have hgen : ccExpect M N Y a (fun ω => (N : ℝ) - tau M N Y a φ ω) ≤ c * (1 + Real.log N) := by
    have h1 : ccExpect M N Y a (fun ω => (N : ℝ) - tau M N Y a φ ω) ≤
        ccExpect M N Y a (fun ω => ∑ s ∈ Finset.range N, UU M N Y a φ (pathPrefix ω s)) := by
      unfold ccExpect pathExpect
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (tau_bound M a N Y φ ω)
        (pathMass_nonneg _ _ (kernel_nonneg M N Y a) ω)
    have h2 : ccExpect M N Y a (fun ω => ∑ s ∈ Finset.range N, UU M N Y a φ (pathPrefix ω s)) =
        ∑ s ∈ Finset.range N, EL (outcomeProb M) (ccPolicy M N Y a) s (UU M N Y a φ) := by
      have : ccExpect M N Y a (fun ω => ∑ s ∈ Finset.range N, UU M N Y a φ (pathPrefix ω s)) =
          ∑ s ∈ Finset.range N, ccExpect M N Y a (fun ω => UU M N Y a φ (pathPrefix ω s)) := by
        unfold ccExpect pathExpect
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ω _
        rw [Finset.mul_sum]
      rw [this]
      apply Finset.sum_congr rfl
      intro s hs
      exact ccExpect_prefix M a N Y s (Finset.mem_range.1 hs).le (UU M N Y a φ)
    have h3 : ∑ s ∈ Finset.range N, EL (outcomeProb M) (ccPolicy M N Y a) s (UU M N Y a φ) ≤
        ∑ s ∈ Finset.range N, (∑ j, EL (outcomeProb M) (ccPolicy M N Y a) s
          (fun l => ((ccState M N Y a l).corr j) ^ 2)) / φ ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      rw [le_div_iff₀ hφ2, mul_comm]
      exact maximal M a N Y φ hφ s
    have h4 : ∑ s ∈ Finset.range N, (∑ j, EL (outcomeProb M) (ccPolicy M N Y a) s
          (fun l => ((ccState M N Y a l).corr j) ^ 2)) / φ ^ 2 ≤ c * (1 + Real.log N) := by
      rw [← Finset.sum_div, Finset.sum_comm, hc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hφ2]
      calc ∑ j : Fin J, ∑ s ∈ Finset.range N, EL (outcomeProb M) (ccPolicy M N Y a) s
            (fun l => ((ccState M N Y a l).corr j) ^ 2)
          ≤ ∑ _j : Fin J, (1 + Real.log N) := Finset.sum_le_sum fun j _ => sms M a N hN Y j
        _ = (J : ℝ) * (1 + Real.log N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · have hN1 : N = 1 := by omega
    subst hN1
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
    have : ccExpect M 1 Y a (fun ω => ((1 : ℕ) : ℝ) - tau M 1 Y a φ ω) ≤
        ccExpect M 1 Y a (fun _ => 0) := by
      unfold ccExpect pathExpect
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (pathMass_nonneg _ _ (kernel_nonneg M 1 Y a) ω)
      have : 1 ≤ tau M 1 Y a φ ω := by
        unfold tau; split_ifs <;> omega
      have : (1 : ℝ) ≤ tau M 1 Y a φ ω := by exact_mod_cast this
      push_cast; linarith
    have h0 : ccExpect M 1 Y a (fun _ => 0) = 0 := by simp [ccExpect, pathExpect]
    simp only [Nat.cast_one] at this
    linarith
  · have hlog : Real.log 2 ≤ Real.log N :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
    have : c ≤ c * (1 / Real.log 2) * Real.log N := by
      have : 1 ≤ 1 / Real.log 2 * Real.log N := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hl2]; linarith
      nlinarith
    have hlogN : 0 ≤ Real.log N := by linarith
    nlinarith
