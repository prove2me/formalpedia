-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_max_class_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:56:21.480169+00:00
-- url     : https://prove2.me/submissions/36b7e012-d052-40fb-98b7-49b07a2461d8

import Mathlib
import Theorems.hex_34.hex_eb.Thm_FoundationsML_MultiClass_ledoux_talagrand_convex_contraction_comparison

open Finset FoundationsML.MultiClass

namespace KPL2Aux

/-- Rademacher sum of a vector `f` along signs `s` -/
def Z {n : ℕ} (s : Fin n → Bool) (f : Fin n → ℝ) : ℝ := ∑ i, (if s i then 1 else -1) * f i

def P (x : ℝ) : ℝ := max x 0

lemma P_mono : Monotone P := fun _ _ h => max_le_max h le_rfl
lemma P_convex : ConvexOn ℝ Set.univ P :=
  (convexOn_id convex_univ).sup (convexOn_const (0 : ℝ) convex_univ)
lemma P_add (x y : ℝ) : P (x + y) ≤ P x + P y := by
  simp only [P]; rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp only [max_le_iff] <;> constructor <;> (try simp [*]) <;>
    (try linarith [le_max_left x 0, le_max_right x 0, le_max_left y 0, le_max_right y 0])
lemma P_half (x : ℝ) : P (x / 2) = P x / 2 := by
  simp only [P]; rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_left (by linarith)]
  · rw [max_eq_right hx, max_eq_right (by linarith)]; simp
lemma P_nonneg (x : ℝ) : 0 ≤ P x := le_max_right _ _

/-- flipping all signs -/
def flipS {n : ℕ} (s : Fin n → Bool) : Fin n → Bool := fun i => !(s i)

lemma Z_add {n : ℕ} (s : Fin n → Bool) (f g : Fin n → ℝ) : Z s (f + g) = Z s f + Z s g := by
  simp only [Z, Pi.add_apply, mul_add, sum_add_distrib]
lemma Z_neg_signs {n : ℕ} (s : Fin n → Bool) (f : Fin n → ℝ) :
    Z (flipS s) f = Z s (-f) := by
  simp only [Z, Pi.neg_apply, flipS]; refine sum_congr rfl fun i _ => ?_; by_cases h : s i = true <;> simp [h]

/-- sums over sign vectors are invariant under the global flip -/
lemma sum_flipS {n : ℕ} (F : (Fin n → Bool) → ℝ) :
    ∑ s : Fin n → Bool, F (flipS s) = ∑ s : Fin n → Bool, F s := by
  have hinv : Function.Involutive (flipS (n := n)) := by
    intro s; funext i; simp [flipS]
  exact Fintype.sum_bijective _ hinv.bijective _ _ (fun _ => rfl)

/-- the pairwise step: `E (sup_{max(F₁,F₂)} Z)₊ ≤ E (sup_{F₁} Z)₊ + E (sup_{F₂} Z)₊` -/
lemma pair_step {n : ℕ} {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (F₁ : α → Fin n → ℝ) (F₂ : β → Fin n → ℝ) :
    ∑ s, P (univ.sup' univ_nonempty fun ab : α × β => Z s (fun i => max (F₁ ab.1 i) (F₂ ab.2 i))) ≤
      ∑ s, P (univ.sup' univ_nonempty fun a => Z s (F₁ a)) +
        ∑ s, P (univ.sup' univ_nonempty fun b => Z s (F₂ b)) := by
  set S1 : (Fin n → Bool) → ℝ := fun s => univ.sup' univ_nonempty fun a => Z s (F₁ a)
  set S2 : (Fin n → Bool) → ℝ := fun s => univ.sup' univ_nonempty fun b => Z s (F₂ b)
  set S3 : (Fin n → Bool) → ℝ := fun s => univ.sup' univ_nonempty
    fun ab : α × β => Z s (fun i => |F₁ ab.1 i - F₂ ab.2 i|)
  set S4 : (Fin n → Bool) → ℝ := fun s => univ.sup' univ_nonempty
    fun ab : α × β => Z s (fun i => F₁ ab.1 i - F₂ ab.2 i)
  set S5 : (Fin n → Bool) → ℝ := fun s => univ.sup' univ_nonempty fun b => Z s (-(F₂ b))
  -- pointwise decomposition
  have hpt : ∀ s, P (univ.sup' univ_nonempty fun ab : α × β =>
      Z s (fun i => max (F₁ ab.1 i) (F₂ ab.2 i))) ≤ P (S1 s) / 2 + P (S2 s) / 2 + P (S3 s) / 2 := by
    intro s
    have hle : (univ.sup' univ_nonempty fun ab : α × β =>
        Z s (fun i => max (F₁ ab.1 i) (F₂ ab.2 i))) ≤ (S1 s + S2 s + S3 s) / 2 := by
      refine sup'_le _ _ fun ab _ => ?_
      have e : (fun i => max (F₁ ab.1 i) (F₂ ab.2 i)) =
          fun i => (F₁ ab.1 i + F₂ ab.2 i + |F₁ ab.1 i - F₂ ab.2 i|) / 2 := by
        funext i; rcases le_total (F₁ ab.1 i) (F₂ ab.2 i) with h | h
        · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
        · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
      have hz : Z s (fun i => (F₁ ab.1 i + F₂ ab.2 i + |F₁ ab.1 i - F₂ ab.2 i|) / 2) =
          (Z s (F₁ ab.1) + Z s (F₂ ab.2) + Z s (fun i => |F₁ ab.1 i - F₂ ab.2 i|)) / 2 := by
        simp only [Z, mul_div_assoc', mul_add, ← sum_div, sum_add_distrib]
      rw [e, hz]
      have h1 : Z s (F₁ ab.1) ≤ S1 s := le_sup' (fun a => Z s (F₁ a)) (mem_univ ab.1)
      have h2 : Z s (F₂ ab.2) ≤ S2 s := le_sup' (fun b => Z s (F₂ b)) (mem_univ ab.2)
      have h3 : Z s (fun i => |F₁ ab.1 i - F₂ ab.2 i|) ≤ S3 s :=
        le_sup' (fun ab : α × β => Z s (fun i => |F₁ ab.1 i - F₂ ab.2 i|)) (mem_univ ab)
      linarith
    calc _ ≤ P ((S1 s + S2 s + S3 s) / 2) := P_mono hle
      _ = P (S1 s + S2 s + S3 s) / 2 := P_half _
      _ ≤ (P (S1 s) + P (S2 s) + P (S3 s)) / 2 := by
          have := P_add (S1 s + S2 s) (S3 s); have := P_add (S1 s) (S2 s); linarith
      _ = _ := by ring
  -- contraction step (Ledoux–Talagrand with G = (·)₊, φ = |·|)
  have hLT : ∑ s, P (S3 s) ≤ ∑ s, P (S4 s) := by
    have := ledoux_talagrand_convex_contraction_comparison (n := n)
      (fun ab : α × β => fun i => F₁ ab.1 i - F₂ ab.2 i) (fun _ x => |x|)
      (fun _ a b => abs_abs_sub_abs_le_abs_sub a b) (fun _ => abs_zero) P P_convex P_mono
    exact le_of_mul_le_mul_left this (by positivity)
  -- splitting the difference
  have h45 : ∀ s, P (S4 s) ≤ P (S1 s) + P (S5 s) := by
    intro s
    refine le_trans (P_mono ?_) (P_add _ _)
    refine sup'_le _ _ fun ab _ => ?_
    have e : Z s (fun i => F₁ ab.1 i - F₂ ab.2 i) = Z s (F₁ ab.1) + Z s (-(F₂ ab.2)) := by
      simp only [Z, Pi.neg_apply, ← sum_add_distrib]; refine sum_congr rfl fun i _ => by ring
    rw [e]
    exact add_le_add (le_sup' (fun a => Z s (F₁ a)) (mem_univ ab.1))
      (le_sup' (fun b => Z s (-(F₂ b))) (mem_univ ab.2))
  have h52 : ∑ s, P (S5 s) = ∑ s, P (S2 s) := by
    rw [show ∑ s, P (S5 s) = ∑ s, P (S5 (flipS s)) from (sum_flipS (fun s => P (S5 s))).symm]
    refine sum_congr rfl fun s _ => ?_
    simp only [S2, S5, Z_neg_signs, neg_neg]
  have hs := sum_le_sum fun s (_ : s ∈ univ) => hpt s
  have hs45 := sum_le_sum fun s (_ : s ∈ univ) => h45 s
  rw [sum_add_distrib] at hs45
  simp only [← sum_div, sum_add_distrib] at hs
  linarith

end KPL2Aux

open KPL2Aux

theorem solution {n : ℕ} (l : ℕ) {κ : Type*} [Fintype κ] [Nonempty κ] (H : κ → Fin n → ℝ) :
    -- (5.1): positive parts
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, max (univ.sup' univ_nonempty fun c : Fin (l + 1) → κ =>
        ∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => H (c r) i)) 0 ≤
      (l + 1) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        max (univ.sup' univ_nonempty fun a => ∑ i, (if s i then 1 else -1) * H a i) 0) ∧
    -- Lemma 2: Rademacher complexity of maxima of `l + 1` functions
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun c : Fin (l + 1) → κ =>
        |∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => H (c r) i)|) ≤
      2 * (l + 1) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        univ.sup' univ_nonempty (fun a => |∑ i, (if s i then 1 else -1) * H a i|)) := by
  -- the max-functions of `m + 1` members
  let Hm : (m : ℕ) → (Fin (m + 1) → κ) → Fin n → ℝ :=
    fun m c i => univ.sup' univ_nonempty (fun r => H (c r) i)
  have h51 : ∀ m : ℕ, ∑ s : Fin n → Bool, P (univ.sup' univ_nonempty fun c => Z s (Hm m c)) ≤
      (m + 1) * ∑ s : Fin n → Bool, P (univ.sup' univ_nonempty fun a => Z s (H a)) := by
    intro m; induction m with
    | zero =>
      have : ∀ s : Fin n → Bool, (univ.sup' univ_nonempty fun c : Fin 1 → κ => Z s (Hm 0 c)) =
          univ.sup' univ_nonempty fun a => Z s (H a) := by
        intro s
        refine le_antisymm (sup'_le _ _ fun c _ => ?_) (sup'_le _ _ fun a _ => ?_)
        · have : Hm 0 c = H (c 0) := by
            funext i; simp only [Hm]
            exact le_antisymm (sup'_le _ _ fun r _ => by rw [Fin.fin_one_eq_zero r])
              (le_sup' (fun r => H (c r) i) (mem_univ 0))
          rw [this]; exact le_sup' (fun a => Z s (H a)) (mem_univ _)
        · have : Hm 0 (fun _ => a) = H a := by
            funext i; simp only [Hm]
            exact le_antisymm (sup'_le _ _ fun r _ => le_rfl)
              (le_sup' (fun r => H a i) (mem_univ 0))
          rw [← this]; exact le_sup' (fun c => Z s (Hm 0 c)) (mem_univ _)
      simp_rw [this]; simp
    | succ m ih =>
      -- reindex `Fin (m+2) → κ` by `κ × (Fin (m+1) → κ)` via `Fin.cons`
      have hre : ∀ s : Fin n → Bool, (univ.sup' univ_nonempty fun c : Fin (m + 2) → κ =>
          Z s (Hm (m + 1) c)) = univ.sup' univ_nonempty fun ac : κ × (Fin (m + 1) → κ) =>
            Z s (fun i => max (H ac.1 i) (Hm m ac.2 i)) := by
        intro s
        have hcons : ∀ (a : κ) (c : Fin (m + 1) → κ),
            Hm (m + 1) (Fin.cons a c) = fun i => max (H a i) (Hm m c i) := by
          intro a c; funext i; simp only [Hm]
          refine le_antisymm (sup'_le _ _ fun r _ => ?_) (max_le ?_ (sup'_le _ _ fun r _ => ?_))
          · refine Fin.cases ?_ (fun r' => ?_) r
            · simp
            · simp only [Fin.cons_succ]
              exact le_max_of_le_right (le_sup' (fun r => H (c r) i) (mem_univ r'))
          · exact le_sup' (fun r => H ((Fin.cons a c : Fin (m + 2) → κ) r) i) (mem_univ 0)
          · have := le_sup' (fun r => H ((Fin.cons a c : Fin (m + 2) → κ) r) i) (mem_univ r.succ)
            simp only [Fin.cons_succ] at this; exact this
        refine le_antisymm (sup'_le _ _ fun c _ => ?_) (sup'_le _ _ fun ac _ => ?_)
        · have hc : c = Fin.cons (c 0) (Fin.tail c) := (Fin.cons_self_tail c).symm
          rw [hc, hcons]
          exact le_sup' (fun ac : κ × (Fin (m + 1) → κ) =>
            Z s (fun i => max (H ac.1 i) (Hm m ac.2 i))) (mem_univ (c 0, Fin.tail c))
        · rw [← hcons]
          exact le_sup' (fun c : Fin (m + 2) → κ => Z s (Hm (m + 1) c)) (mem_univ _)
      simp_rw [hre]
      have := pair_step H (Hm m)
      push_cast
      linarith
  have hP : ∀ s : Fin n → Bool, ∀ (F : (Fin (l + 1) → κ) → Fin n → ℝ),
      (univ.sup' univ_nonempty fun c => |Z s (F c)|) ≤
        P (univ.sup' univ_nonempty fun c => Z s (F c)) +
          P (univ.sup' univ_nonempty fun c => Z (flipS s) (F c)) := by
    intro s F
    refine sup'_le _ _ fun c _ => ?_
    have h1 : Z s (F c) ≤ univ.sup' univ_nonempty fun c => Z s (F c) :=
      le_sup' (fun c => Z s (F c)) (mem_univ c)
    have h2 : Z (flipS s) (F c) ≤ univ.sup' univ_nonempty fun c => Z (flipS s) (F c) :=
      le_sup' (fun c => Z (flipS s) (F c)) (mem_univ c)
    have e : Z (flipS s) (F c) = -Z s (F c) := by
      rw [Z_neg_signs]; simp [Z, sum_neg_distrib]
    rw [e] at h2
    have := le_max_left (univ.sup' univ_nonempty fun c => Z s (F c)) 0
    have := le_max_left (univ.sup' univ_nonempty fun c => Z (flipS s) (F c)) 0
    have := P_nonneg (univ.sup' univ_nonempty fun c => Z s (F c))
    have := P_nonneg (univ.sup' univ_nonempty fun c => Z (flipS s) (F c))
    simp only [P] at *
    rcases le_total 0 (Z s (F c)) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have hPabs : ∀ s : Fin n → Bool,
      P (univ.sup' univ_nonempty fun a => Z s (H a)) ≤ univ.sup' univ_nonempty fun a => |Z s (H a)| := by
    intro s
    refine max_le ?_ ?_
    · exact sup'_le _ _ fun a _ => (le_abs_self _).trans (le_sup' (fun a => |Z s (H a)|) (mem_univ a))
    · obtain ⟨a⟩ := (inferInstance : Nonempty κ)
      exact (abs_nonneg _).trans (le_sup' (fun a => |Z s (H a)|) (mem_univ a))
  have hm := h51 l
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (2 ^ n)⁻¹)
    simp only [P, Z, Hm] at this
    linarith
  · -- absolute values
    have hab := sum_le_sum fun s (_ : s ∈ univ) => hP s (Hm l)
    rw [sum_add_distrib, sum_flipS (fun s => P (univ.sup' univ_nonempty fun c => Z s (Hm l c)))] at hab
    have hpa := sum_le_sum fun s (_ : s ∈ univ) => hPabs s
    have key : ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun c => |Z s (Hm l c)|) ≤
        2 * (l + 1) * ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun a => |Z s (H a)|) := by
      have : (0 : ℝ) ≤ l + 1 := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (2 ^ n)⁻¹)
    simp only [Z, Hm] at this
    linarith
