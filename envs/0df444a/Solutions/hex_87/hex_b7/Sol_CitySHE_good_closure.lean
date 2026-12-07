-- Prove2me | solution 1 for CitySHE.good_closure
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T23:37:03.657661+00:00
-- url     : https://prove2.me/submissions/ef1778dd-e456-4e81-93ad-bb39781891f2

import Mathlib
import Definitions.hex_19.hex_27.Def_CitySHE

-- ===== Basic =====

namespace CitySHE

open Finset

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (fun w => by simp)

lemma prob_equiv_toFun {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e.toFun w)) = prob E := prob_equiv e E

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_congr {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

/-- An event depending only on the first component. -/
lemma prob_fst {W J : Type*} [Fintype W] [Fintype J] (h : IsEmpty J → IsEmpty W)
    (E : W → Prop) : prob (fun p : W × J => E p.1) = prob E := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have := h hJ
    simp [prob_eq_card, Fintype.card_eq_zero]
  · rw [prob_eq_card, prob_eq_card, Fintype.card_prod]
    have hc : (univ.filter (fun p : W × J => E p.1)).card =
        (univ.filter E).card * Fintype.card J := by
      rw [show (univ.filter (fun p : W × J => E p.1)) = (univ.filter E) ×ˢ (univ : Finset J) by
        ext p; simp, Finset.card_product, Finset.card_univ]
    rw [hc]
    have : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
    push_cast
    rw [mul_div_mul_right _ _ this.ne']

/-- Transport an event along `V ≃ W × J` when it only depends on the `W` component. -/
lemma prob_transport {V W J : Type*} [Fintype V] [Fintype W] [Fintype J] (φ : V ≃ W × J)
    (h : IsEmpty J → IsEmpty W) (EV : V → Prop) (EW : W → Prop)
    (hE : ∀ v, EV v ↔ EW (φ v).1) : prob EV = prob EW := by
  rw [← prob_fst h EW, ← prob_equiv φ]
  exact prob_congr _ _ hE

lemma abs_sub_le_three (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  calc |a - d| = |(a - b) + (b - c) + (c - d)| := by ring_nf
    _ ≤ |(a - b) + (b - c)| + |c - d| := abs_add_le _ _
    _ ≤ |a - b| + |b - c| + |c - d| := by gcongr; exact abs_add_le _ _

/-- Telescoping triangle inequality. -/
lemma abs_telescope (f : ℕ → ℝ) (m : ℕ) :
    |f m - f 0| ≤ ∑ t ∈ range m, |f (t + 1) - f t| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc |f (m + 1) - f 0| = |(f (m + 1) - f m) + (f m - f 0)| := by ring_nf
      _ ≤ |f (m + 1) - f m| + |f m - f 0| := abs_add_le _ _
      _ ≤ _ := by linarith

end CitySHE

-- ===== Prob =====

namespace CitySHE

open Finset

lemma prob_mono {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  rw [prob_eq_card, prob_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w => by simpa using h w)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun w => E w ∨ F w) ≤ prob E + prob F := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _

lemma prob_false {Ω : Type*} [Fintype Ω] : prob (fun _ : Ω => False) = 0 := by
  classical
  simp [prob_eq_card]

lemma prob_fst_le {X Y : Type*} [Fintype X] [Fintype Y] (E : X → Prop) :
    prob (fun p : X × Y => E p.1) ≤ prob E := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · have : IsEmpty (X × Y) := inferInstance
    rw [prob_eq_card, Fintype.card_eq_zero]; simp; exact prob_nonneg _
  · exact le_of_eq (prob_fst (fun h => absurd h (not_isEmpty_of_nonempty Y)) E)

lemma prob_snd_le {X Y : Type*} [Fintype X] [Fintype Y] (E : Y → Prop) :
    prob (fun p : X × Y => E p.2) ≤ prob E := by
  rw [← prob_equiv (Equiv.prodComm Y X) (fun p : X × Y => E p.2)]
  exact prob_fst_le E

lemma prob_coord_le {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] (i : ι)
    (E : X → Prop) : prob (fun g : ι → X => E (g i)) ≤ prob E := by
  have h := prob_equiv (Ω := X × ({j // j ≠ i} → X)) (Ω' := ι → X)
    (Equiv.piSplitAt i (fun _ => X)).symm (fun g : ι → X => E (g i))
  rw [← h]
  refine le_trans (le_of_eq ?_) (prob_fst_le (Y := {j // j ≠ i} → X) E)
  apply prob_congr; intro p
  simp [Equiv.piSplitAt_symm_apply]

lemma prob_exists_le {Ω ι : Type*} [Fintype Ω] (T : Finset ι) (F : ι → Ω → Prop) :
    prob (fun w => ∃ j ∈ T, F j w) ≤ ∑ j ∈ T, prob (F j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [prob_false]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    calc prob (fun w => ∃ j ∈ insert a T, F j w)
        ≤ prob (fun w => F a w ∨ ∃ j ∈ T, F j w) :=
          prob_mono _ _ (fun w h => by simpa using h)
      _ ≤ prob (F a) + prob (fun w => ∃ j ∈ T, F j w) := prob_or_le _ _
      _ ≤ _ := by linarith

lemma prob_prod_avg {X Y : Type*} [Fintype X] [Fintype Y] (G : X → Y → Prop) :
    prob (fun p : X × Y => G p.1 p.2) = (∑ x, prob (G x)) / Fintype.card X := by
  classical
  rw [prob_eq_card]
  simp only [prob_eq_card]
  rw [← Finset.sum_div, Fintype.card_prod, Nat.cast_mul, div_div, mul_comm (Fintype.card Y : ℝ)]
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.card_filter]; push_cast; rfl

lemma prob_exists_supp {X Y ι : Type*} [Fintype X] [Fintype Y] (S : X → Finset ι) (t : ℕ)
    (hS : ∀ x, (S x).card ≤ t) (F : ι → Y → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (hF : ∀ j, prob (F j) ≤ ε) :
    prob (fun p : X × Y => ∃ j ∈ S p.1, F j p.2) ≤ t * ε := by
  rw [prob_prod_avg (fun x y => ∃ j ∈ S x, F j y)]
  have hx : ∀ x, prob (fun y => ∃ j ∈ S x, F j y) ≤ t * ε := by
    intro x
    refine (prob_exists_le (S x) F).trans ?_
    calc ∑ j ∈ S x, prob (F j) ≤ ∑ _j ∈ S x, ε := Finset.sum_le_sum (fun j _ => hF j)
      _ = (S x).card * ε := by simp
      _ ≤ t * ε := by gcongr; exact_mod_cast hS x
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | h0
  · simp [h0]; positivity
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc ∑ x, prob (fun y => ∃ j ∈ S x, F j y) ≤ ∑ _x : X, (t : ℝ) * ε :=
          Finset.sum_le_sum (fun x _ => hx x)
      _ = t * ε * Fintype.card X := by simp [mul_comm]

end CitySHE

-- ===== Alg =====

namespace CitySHE

open Matrix Finset

variable {q n : ℕ} [NeZero q]

@[simp] lemma ext_castSucc (s : Fin n → ZMod q) (i : Fin n) : ext s i.castSucc = -s i := by
  simp [ext]

@[simp] lemma ext_last (s : Fin n → ZMod q) : ext s (Fin.last n) = 1 := by
  simp [ext]

lemma dot_ext (v : Fin (n + 1) → ZMod q) (s : Fin n → ZMod q) :
    v ⬝ᵥ ext s = v (Fin.last n) - (fun i : Fin n => v i.castSucc) ⬝ᵥ s := by
  simp only [dotProduct, Fin.sum_univ_castSucc, ext_castSucc, ext_last, mul_neg, mul_one,
    Finset.sum_neg_distrib]
  ring

lemma glue_mulVec (A : Matrix (Fin (n + 1)) (Fin n) (ZMod q)) (b : Fin (n + 1) → ZMod q)
    (s : Fin n → ZMod q) : glue A b *ᵥ ext s = b - A *ᵥ s := by
  funext i
  simp only [mulVec, glue, Matrix.of_apply, dot_ext, Fin.snoc_last, Fin.snoc_castSucc,
    Pi.sub_apply]

lemma gsw_err (s : Fin n → ZMod q) (μ : ZMod q) (A : Matrix (Fin (n + 1)) (Fin n) (ZMod q))
    (e : Fin (n + 1) → ZMod q) : errV (gswEnc s μ A e) μ s = e := by
  unfold errV gswEnc
  rw [glue_mulVec]
  abel

lemma expand_mulVec (cek : Fin (n + 1) → Mat q n) (c v : Fin (n + 1) → ZMod q) :
    expand cek c *ᵥ v = ∑ i, c i • (cek i *ᵥ v) := by
  funext r
  simp only [expand, mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem fresh_err' {q n : ℕ} [NeZero q] (s t : Fin n → ZMod q) :
    (∀ (μ : ZMod q) (A : Matrix (Fin (n + 1)) (Fin n) (ZMod q)) (e : Fin (n + 1) → ZMod q),
      errV (gswEnc s μ A e) μ s = e) ∧
    ∀ (cek : Fin (n + 1) → Mat q n) (E : Fin (n + 1) → Fin (n + 1) → ZMod q),
      (∀ i, errV (cek i) (ext t i) s = E i) →
      ∀ (μ : ZMod q) (a : Fin n → ZMod q) (e : ZMod q),
        errV (expand cek (regEnc t μ a e)) μ s =
          e • ext s + ∑ i : Fin n, a i • E i.castSucc + (a ⬝ᵥ t + e + μ) • E (Fin.last n) := by
  refine ⟨gsw_err s, ?_⟩
  intro cek E hE μ a e
  have hc : ∀ i, cek i *ᵥ ext s = ext t i • ext s + E i := by
    intro i; rw [← hE i]; unfold errV; abel
  unfold errV
  rw [expand_mulVec]
  simp only [hc, smul_add, smul_smul, Finset.sum_add_distrib, Fin.sum_univ_castSucc, regEnc,
    Fin.snoc_castSucc, Fin.snoc_last, ext_castSucc, ext_last, mul_one]
  have hdot : ∑ i : Fin n, (a i * -t i) • ext s = -(a ⬝ᵥ t) • ext s := by
    rw [← Finset.sum_smul]; congr 1
    simp [dotProduct, Finset.sum_neg_distrib]
  rw [hdot]
  funext r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  ring

end CitySHE

-- ===== Good =====

namespace CitySHE

open Matrix Finset

variable {q n : ℕ} [NeZero q]

lemma add_err (C₁ C₂ : Mat q n) (μ₁ μ₂ : ZMod q) (s : Fin n → ZMod q) :
    errV (C₁ + C₂) (μ₁ + μ₂) s = errV C₁ μ₁ s + errV C₂ μ₂ s := by
  unfold errV; rw [add_mulVec, add_smul]; abel

lemma mul_err (C₁ C₂ : Mat q n) (μ₁ μ₂ : ZMod q) (s : Fin n → ZMod q) :
    errV (C₁ * C₂) (μ₁ * μ₂) s = μ₂ • errV C₁ μ₁ s + C₁ *ᵥ errV C₂ μ₂ s := by
  unfold errV
  rw [← mulVec_mulVec, mulVec_sub, mulVec_smul, smul_sub, mul_comm μ₁ μ₂, mul_smul]
  abel

lemma wt_le_of_subset {m : ℕ} (v : Fin m → ZMod q) (T : Finset (Fin m))
    (h : ∀ j, v j ≠ 0 → j ∈ T) : wt v ≤ T.card := by
  unfold wt
  apply Finset.card_le_card
  intro j hj; simp only [mem_filter, mem_univ, true_and] at hj; exact h j hj

lemma wt_add {m : ℕ} (u v : Fin m → ZMod q) : wt (u + v) ≤ wt u + wt v := by
  classical
  refine (wt_le_of_subset _ ((univ.filter fun j => u j ≠ 0) ∪ (univ.filter fun j => v j ≠ 0))
    ?_).trans (Finset.card_union_le _ _)
  intro j hj
  simp only [mem_union, mem_filter, mem_univ, true_and]
  by_contra hc; push_neg at hc; exact hj (by simp [hc.1, hc.2])

lemma wt_mul_row (C₁ C₂ : Mat q n) (i : Fin (n + 1)) (t₁ t₂ : ℕ) (h₁ : wt (C₁ i) ≤ t₁)
    (h₂ : ∀ l, wt (C₂ l) ≤ t₂) : wt ((C₁ * C₂) i) ≤ t₁ * t₂ := by
  classical
  let S := univ.filter fun l => C₁ i l ≠ 0
  refine (wt_le_of_subset _ (S.biUnion fun l => univ.filter fun j => C₂ l j ≠ 0) ?_).trans ?_
  · intro j hj
    simp only [Matrix.mul_apply] at hj
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, S]
    exact ⟨l, left_ne_zero_of_mul hl, right_ne_zero_of_mul hl⟩
  · refine (Finset.card_biUnion_le).trans ?_
    calc ∑ l ∈ S, (univ.filter fun j => C₂ l j ≠ 0).card ≤ ∑ _l ∈ S, t₂ :=
          Finset.sum_le_sum (fun l _ => h₂ l)
      _ = S.card * t₂ := by simp
      _ ≤ t₁ * t₂ := Nat.mul_le_mul_right _ h₁

lemma good_eps_nonneg {Ω : Type} [Fintype Ω] {D : Ω → Mat q n} {s : Fin n → ZMod q}
    {μ : ZMod q} {t : ℕ} {ε : ℝ} (h : Good D s μ t ε) : 0 ≤ ε :=
  (prob_nonneg _).trans (h.2 0)

theorem good_closure {q n : ℕ} [NeZero q] {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂]
    (D₁ : Ω₁ → Mat q n) (D₂ : Ω₂ → Mat q n) (s : Fin n → ZMod q) (μ₁ μ₂ : ZMod q)
    (t₁ t₂ : ℕ) (ε₁ ε₂ : ℝ) (h₁ : Good D₁ s μ₁ t₁ ε₁) (h₂ : Good D₂ s μ₂ t₂ ε₂) :
    Good (fun p : Ω₁ × Ω₂ => D₁ p.1 + D₂ p.2) s (μ₁ + μ₂) (t₁ + t₂) (ε₁ + ε₂) ∧
    Good (fun p : Ω₁ × Ω₂ => D₁ p.1 * D₂ p.2) s (μ₁ * μ₂) (t₁ * t₂) (ε₁ + t₁ * ε₂) := by
  classical
  refine ⟨⟨fun p i => ?_, fun i => ?_⟩, ⟨fun p i => ?_, fun i => ?_⟩⟩
  · exact (wt_add _ _).trans (Nat.add_le_add (h₁.1 p.1 i) (h₂.1 p.2 i))
  · simp only [add_err, Pi.add_apply]
    calc prob (fun p : Ω₁ × Ω₂ => errV (D₁ p.1) μ₁ s i + errV (D₂ p.2) μ₂ s i ≠ 0)
        ≤ prob (fun p : Ω₁ × Ω₂ => errV (D₁ p.1) μ₁ s i ≠ 0 ∨ errV (D₂ p.2) μ₂ s i ≠ 0) :=
          prob_mono _ _ (fun p hp => by by_contra hc; push_neg at hc; simp [hc] at hp)
      _ ≤ _ := prob_or_le _ _
      _ ≤ ε₁ + ε₂ := add_le_add
          ((prob_fst_le (Y := Ω₂) (fun ω => errV (D₁ ω) μ₁ s i ≠ 0)).trans (h₁.2 i))
          ((prob_snd_le (X := Ω₁) (fun ω => errV (D₂ ω) μ₂ s i ≠ 0)).trans (h₂.2 i))
  · exact wt_mul_row _ _ i t₁ t₂ (h₁.1 p.1 i) (h₂.1 p.2)
  · simp only [mul_err, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc prob (fun p : Ω₁ × Ω₂ =>
          μ₂ * errV (D₁ p.1) μ₁ s i + (D₁ p.1 *ᵥ errV (D₂ p.2) μ₂ s) i ≠ 0)
        ≤ prob (fun p : Ω₁ × Ω₂ => errV (D₁ p.1) μ₁ s i ≠ 0 ∨
            ∃ j ∈ univ.filter (fun j => D₁ p.1 i j ≠ 0), errV (D₂ p.2) μ₂ s j ≠ 0) := by
          apply prob_mono; intro p hp
          by_contra hc; push_neg at hc
          apply hp
          have h2 : (D₁ p.1 *ᵥ errV (D₂ p.2) μ₂ s) i = 0 := by
            simp only [mulVec, dotProduct]
            apply Finset.sum_eq_zero; intro j _
            by_cases hj : D₁ p.1 i j = 0
            · simp [hj]
            · rw [hc.2 j (by simp [hj]), mul_zero]
          rw [hc.1, h2]; ring
      _ ≤ _ := prob_or_le _ _
      _ ≤ ε₁ + t₁ * ε₂ := add_le_add
          ((prob_fst_le (Y := Ω₂) (fun ω => errV (D₁ ω) μ₁ s i ≠ 0)).trans (h₁.2 i))
          (prob_exists_supp (fun ω => univ.filter (fun j => D₁ ω i j ≠ 0)) t₁
            (fun ω => h₁.1 ω i) (fun j ω => errV (D₂ ω) μ₂ s j ≠ 0) ε₂
            (good_eps_nonneg h₂) (fun j => h₂.2 j))

lemma good_mono {Ω : Type} [Fintype Ω] {D : Ω → Mat q n} {s : Fin n → ZMod q} {μ : ZMod q}
    {t t' : ℕ} {ε ε' : ℝ} (h : Good D s μ t ε) (ht : t ≤ t') (hε : ε ≤ ε') :
    Good D s μ t' ε' :=
  ⟨fun ω i => (h.1 ω i).trans ht, fun i => (h.2 i).trans hε⟩

lemma good_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω) {D : Ω → Mat q n}
    {s : Fin n → ZMod q} {μ : ZMod q} {t : ℕ} {ε : ℝ} (h : Good D s μ t ε) :
    Good (fun ω' => D (e ω')) s μ t ε :=
  ⟨fun ω i => h.1 (e ω) i, fun i => by rw [prob_equiv e (fun ω => errV (D ω) μ s i ≠ 0)]; exact h.2 i⟩

lemma good_one (s : Fin n → ZMod q) {Ω : Type} [Fintype Ω] :
    Good (fun _ : Ω => (1 : Mat q n)) s 1 1 0 := by
  classical
  refine ⟨fun _ i => ?_, fun i => ?_⟩
  · refine (wt_le_of_subset _ {i} (fun j hj => ?_)).trans (by simp)
    by_contra hc; apply hj; simp only [Finset.mem_singleton] at hc
    exact Matrix.one_apply_ne' hc
  · simp [errV, prob_false]

lemma good_zero (s : Fin n → ZMod q) {Ω : Type} [Fintype Ω] :
    Good (fun _ : Ω => (0 : Mat q n)) s 0 0 0 := by
  refine ⟨fun _ i => by simp [wt], fun i => ?_⟩
  simp [errV, prob_false]

lemma prod_good {Ω : Type} [Fintype Ω] (s : Fin n → ZMod q) (t : ℕ) (ε : ℝ) :
    ∀ (d : ℕ) (G : Fin d → Ω → Mat q n) (ν : Fin d → ZMod q), (∀ j, Good (G j) s (ν j) t ε) →
      Good (fun ω : Fin d → Ω => (List.ofFn fun j => G j (ω j)).prod) s (List.ofFn ν).prod
        (t ^ d) (ε * ∑ j ∈ Finset.range d, (t : ℝ) ^ j)
  | 0, G, ν, _ => by
    simpa using good_one s (Ω := Fin 0 → Ω)
  | d + 1, G, ν, h => by
    have ih := prod_good s t ε d (fun j => G j.succ) (fun j => ν j.succ) (fun j => h j.succ)
    have hc := (good_closure (G 0) _ s (ν 0) _ t _ ε _ (h 0) ih).2
    have he := good_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => Ω)).symm hc
    have hD : (fun ω : Fin (d + 1) → Ω => (List.ofFn fun j => G j (ω j)).prod) =
        fun ω => G 0 ((Fin.consEquiv (fun _ : Fin (d + 1) => Ω)).symm ω).1 *
          (List.ofFn fun j => G j.succ (((Fin.consEquiv (fun _ : Fin (d + 1) => Ω)).symm ω).2 j)).prod := by
      funext ω; simp [List.ofFn_succ, Fin.consEquiv, Fin.tail]
    have hμ : (List.ofFn ν).prod = ν 0 * (List.ofFn fun j => ν j.succ).prod := by
      simp [List.ofFn_succ]
    rw [hD, hμ]
    refine good_mono he (by rw [pow_succ']) (le_of_eq ?_)
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      pow_zero, mul_one, add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _; ring

end CitySHE

-- ===== Chain =====

namespace CitySHE

open Matrix Finset

variable {q n : ℕ} [NeZero q]

lemma sum_good {X : Type} [Fintype X] (s : Fin n → ZMod q) (T : ℕ) (δ : ℝ) :
    ∀ (M : ℕ) (F : Fin M → X → Mat q n) (ν : Fin M → ZMod q), (∀ i, Good (F i) s (ν i) T δ) →
      Good (fun ω : Fin M → X => ∑ i, F i (ω i)) s (∑ i, ν i) (M * T) (M * δ)
  | 0, F, ν, _ => by simpa using good_zero s (Ω := Fin 0 → X)
  | M + 1, F, ν, h => by
    have ih := sum_good s T δ M (fun i => F i.succ) (fun i => ν i.succ) (fun i => h i.succ)
    have hc := (good_closure (F 0) _ s (ν 0) _ T _ δ _ (h 0) ih).1
    have he := good_equiv (Fin.consEquiv (fun _ : Fin (M + 1) => X)).symm hc
    have hD : (fun ω : Fin (M + 1) → X => ∑ i, F i (ω i)) =
        fun ω => F 0 ((Fin.consEquiv (fun _ : Fin (M + 1) => X)).symm ω).1 +
          ∑ i, F i.succ (((Fin.consEquiv (fun _ : Fin (M + 1) => X)).symm ω).2 i) := by
      funext ω; simp [Fin.sum_univ_succ, Fin.consEquiv, Fin.tail]
    have hμ : ∑ i, ν i = ν 0 + ∑ i : Fin M, ν i.succ := Fin.sum_univ_succ ν
    rw [hD, hμ]
    refine good_mono he (le_of_eq (by ring)) (le_of_eq (by push_cast; ring))

theorem chain_good' {q n : ℕ} [NeZero q] {Ω : Type} [Fintype Ω] {M d : ℕ}
    (D : Fin M → Fin d → Ω → Mat q n) (s : Fin n → ZMod q) (μ : Fin M → Fin d → ZMod q)
    (t : ℕ) (ε : ℝ) (h : ∀ i j, Good (D i j) s (μ i j) t ε) :
    Good (fun ω : Fin M → Fin d → Ω => ∑ i, (List.ofFn fun j => D i j (ω i j)).prod) s
      (∑ i, (List.ofFn fun j => μ i j).prod) (M * t ^ d)
      (M * (ε * ∑ j ∈ Finset.range d, (t : ℝ) ^ j)) := by
  have H := sum_good (X := Fin d → Ω) s (t ^ d) (ε * ∑ j ∈ Finset.range d, (t : ℝ) ^ j) M
    (fun i ω => (List.ofFn fun j => D i j (ω j)).prod)
    (fun i => (List.ofFn fun j => μ i j).prod)
    (fun i => prod_good s t ε d (D i) (μ i) (h i))
  exact H

theorem she_correct' {q n : ℕ} [NeZero q] (Ψ : LHE q n) (kL : Ψ.KC) (hL : LinOK Ψ kL)
    (s : Fin n → ZMod q) (r : Fin (n + 1) → Ψ.RC) (cek : Fin (n + 1) → Mat q n)
    {Ω : Type} [Fintype Ω] {M d : ℕ} (D : Fin M → Fin d → Ω → Mat q n)
    (μ : Fin M → Fin d → ZMod q) (t : ℕ) (ε : ℝ) (h : ∀ i j, Good (D i j) s (μ i j) t ε) :
    prob (fun ω : Fin M → Fin d → Ω =>
        Ψ.dec (Ψ.keygen kL).1
          (compact Ψ ((Ψ.keygen kL).2, cek, fun i => Ψ.enc (Ψ.keygen kL).1 (ext s i) (r i))
            (∑ i, (List.ofFn fun j => D i j (ω i j)).prod)) ≠
          ∑ i, (List.ofFn fun j => μ i j).prod) ≤
      M * (ε * ∑ j ∈ Finset.range d, (t : ℝ) ^ j) := by
  have G := chain_good' D s μ t ε h
  refine le_trans (prob_mono _ _ (fun ω hω => ?_)) (G.2 (Fin.last n))
  intro he
  apply hω
  simp only [compact]
  rw [hL]
  set P := ∑ i, (List.ofFn fun j => D i j (ω i j)).prod
  set μ' := ∑ i, (List.ofFn fun j => μ i j).prod
  have : (P *ᵥ ext s) (Fin.last n) = μ' + errV P μ' s (Fin.last n) := by
    simp [errV]
  rw [he, add_zero] at this
  exact this

end CitySHE

-- ===== Fresh =====

namespace CitySHE

open Matrix Finset

variable {q n : ℕ} [NeZero q]

lemma wt_snoc (a : Fin n → ZMod q) (x : ZMod q) :
    wt (Fin.snoc (α := fun _ => ZMod q) a x) ≤ wt a + 1 := by
  classical
  refine (wt_le_of_subset _ ((univ.filter fun i => a i ≠ 0).map Fin.castSuccEmb ∪
    {Fin.last n}) ?_).trans ?_
  · intro j hj
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc] at hj
      simp [hj]
    · simp
  · refine (Finset.card_union_le _ _).trans ?_
    simp [wt]

lemma wt_expand_row (cek : Fin (n + 1) → Mat q n) (c : Fin (n + 1) → ZMod q) (r : Fin (n + 1))
    (t₁ t₂ : ℕ) (hc : wt c ≤ t₁) (hk : ∀ i, wt (cek i r) ≤ t₂) :
    wt (expand cek c r) ≤ t₁ * t₂ := by
  classical
  let Sc := univ.filter fun i => c i ≠ 0
  refine (wt_le_of_subset _ (Sc.biUnion fun i => univ.filter fun j => cek i r j ≠ 0) ?_).trans ?_
  · intro j hj
    simp only [expand, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hj
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, Sc]
    exact ⟨i, left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩
  · refine (Finset.card_biUnion_le).trans ?_
    calc ∑ i ∈ Sc, (univ.filter fun j => cek i r j ≠ 0).card ≤ ∑ _i ∈ Sc, t₂ :=
          Finset.sum_le_sum (fun i _ => hk i)
      _ = Sc.card * t₂ := by simp
      _ ≤ t₁ * t₂ := Nat.mul_le_mul_right _ hc

theorem fresh_good' {q n : ℕ} [NeZero q] (S : Samp q n) (k : ℕ) (ν : ℝ)
    (hrow : ∀ r, wt (S.row r) ≤ k) (hmat : ∀ d i, wt (S.mat d i) ≤ k)
    (hν : prob (fun c : S.NC => S.noise c ≠ 0) ≤ ν) (s t : Fin n → ZMod q) (μ : ZMod q) :
    Good (fun w : (Fin (n + 1) → S.GC) × (S.RS × S.NC) =>
        expand (fun i => S.gsw s (ext t i) (w.1 i)) (S.reg t μ w.2))
      s μ ((k + 1) ^ 2) ((k + 2) * ν) := by
  classical
  have hν0 : 0 ≤ ν := (prob_nonneg _).trans hν
  -- noise of one GSW row
  have hG : ∀ (i r : Fin (n + 1)),
      prob (fun g : Fin (n + 1) → S.GC => S.noise ((g i).2 r) ≠ 0) ≤ ν := by
    intro i r
    refine (prob_coord_le i (fun x : S.GC => S.noise (x.2 r) ≠ 0)).trans ?_
    refine (prob_snd_le (X := S.DS) (fun y : Fin (n + 1) → S.NC => S.noise (y r) ≠ 0)).trans ?_
    exact (prob_coord_le r (fun c : S.NC => S.noise c ≠ 0)).trans hν
  refine ⟨fun w r => ?_, fun r => ?_⟩
  · rw [sq]
    refine wt_expand_row _ _ r (k + 1) (k + 1) ?_ (fun i => ?_)
    · exact (wt_snoc _ _).trans (Nat.add_le_add_right (hrow _) 1)
    · exact (wt_snoc _ _).trans (Nat.add_le_add_right (hmat _ _) 1)
  · obtain ⟨-, hexp⟩ := fresh_err' (q := q) s t
    have hE : ∀ (g : Fin (n + 1) → S.GC) i,
        errV (S.gsw s (ext t i) (g i)) (ext t i) s = fun j => S.noise ((g i).2 j) :=
      fun g i => gsw_err s _ _ _
    -- pointwise implication
    have himp : ∀ w : (Fin (n + 1) → S.GC) × (S.RS × S.NC),
        errV (expand (fun i => S.gsw s (ext t i) (w.1 i)) (S.reg t μ w.2)) μ s r ≠ 0 →
          (S.noise w.2.2 ≠ 0 ∨
            ∃ i ∈ univ.filter (fun i => S.row w.2.1 i ≠ 0),
              S.noise ((w.1 i.castSucc).2 r) ≠ 0) ∨
            S.noise ((w.1 (Fin.last n)).2 r) ≠ 0 := by
      intro w hw
      rw [Samp.reg, hexp _ _ (hE w.1)] at hw
      by_contra hc
      push_neg at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      apply hw
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, h1, zero_mul,
        zero_add, h3, mul_zero, add_zero]
      apply Finset.sum_eq_zero; intro i _
      by_cases hi : S.row w.2.1 i = 0
      · simp [hi]
      · rw [h2 i (by simp [hi]), mul_zero]
    refine (prob_mono _ _ himp).trans ?_
    refine (prob_or_le _ _).trans ?_
    have hA : prob (fun w : (Fin (n + 1) → S.GC) × (S.RS × S.NC) =>
        S.noise w.2.2 ≠ 0 ∨ ∃ i ∈ univ.filter (fun i => S.row w.2.1 i ≠ 0),
          S.noise ((w.1 i.castSucc).2 r) ≠ 0) ≤ ν + k * ν := by
      refine (prob_or_le _ _).trans (add_le_add ?_ ?_)
      · refine (prob_snd_le (X := Fin (n + 1) → S.GC)
          (fun x : S.RS × S.NC => S.noise x.2 ≠ 0)).trans ?_
        exact (prob_snd_le (X := S.RS) (fun c : S.NC => S.noise c ≠ 0)).trans hν
      · have hX := prob_exists_supp
          (fun x : S.RS × S.NC => univ.filter (fun i : Fin n => S.row x.1 i ≠ 0))
          k (fun x => hrow x.1)
          (fun (i : Fin n) (g : Fin (n + 1) → S.GC) => S.noise ((g i.castSucc).2 r) ≠ 0) ν hν0
          (fun i => hG _ _)
        have hEq := prob_equiv_toFun (Equiv.prodComm (Fin (n + 1) → S.GC) (S.RS × S.NC))
          (fun p : (S.RS × S.NC) × (Fin (n + 1) → S.GC) =>
            ∃ i ∈ univ.filter (fun i : Fin n => S.row p.1.1 i ≠ 0),
              S.noise ((p.2 i.castSucc).2 r) ≠ 0)
        exact (le_of_eq hEq).trans hX
    have hB : prob (fun w : (Fin (n + 1) → S.GC) × (S.RS × S.NC) =>
        S.noise ((w.1 (Fin.last n)).2 r) ≠ 0) ≤ ν :=
      (prob_fst_le (Y := S.RS × S.NC)
        (fun g : Fin (n + 1) → S.GC => S.noise ((g (Fin.last n)).2 r) ≠ 0)).trans (hG _ _)
    have := add_le_add hA hB
    push_cast
    linarith

end CitySHE

-- ===== Secure =====

namespace CitySHE

open Matrix

section
variable {q n : ℕ} [NeZero q] (S : Samp q n) (Ψ : LHE q n) {m : ℕ} (A : SHEAdv Ψ m)

lemma sec_lhe_real (b : Bool) :
    prob (fun w => sheOut S Ψ A b w = true) =
      prob (fun w : (lheRed S Ψ A b).Ω × Ψ.KC × (Fin (n + 1) → Ψ.RC) =>
        (lheRed S Ψ A b).guess w.1 (Ψ.keygen w.2.1).2 (fun i =>
          Ψ.enc (Ψ.keygen w.2.1).1 (((lheRed S Ψ A b).choose w.1 (Ψ.keygen w.2.1).2).1 i)
            (w.2.2 i)) = true) := by
  let φ : (A.Ω × KC S Ψ × (Fin m → S.RS × S.NC)) ≃
      ((lheRed S Ψ A b).Ω × Ψ.KC × (Fin (n + 1) → Ψ.RC)) :=
    { toFun := fun w => ((w.1, w.2.1.2.1, w.2.1.2.2.1, w.2.1.2.2.2.1, w.2.2), w.2.1.1,
        w.2.1.2.2.2.2)
      invFun := fun v => (v.1.1, (v.2.1, v.1.2.1, v.1.2.2.1, v.1.2.2.2.1, v.2.2), v.1.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (prob_congr _ _ (fun w => ?_)).trans (prob_equiv_toFun φ _)
  dsimp only [φ]
  exact Iff.rfl

lemma sec_lhe_kdm (b : Bool) :
    prob (fun w : (lheRed S Ψ A b).Ω × Ψ.KC × (Fin (n + 1) → Ψ.RC) =>
        (lheRed S Ψ A b).guess w.1 (Ψ.keygen w.2.1).2 (fun i =>
          Ψ.enc (Ψ.keygen w.2.1).1 (((lheRed S Ψ A b).choose w.1 (Ψ.keygen w.2.1).2).2 i)
            (w.2.2 i)) = true) =
      prob (fun w : (kdmRed S Ψ A b false).Ω × (Fin n → ZMod q) × (Fin (n + 1) → S.GC) =>
        (kdmRed S Ψ A b false).run w.1 (fun i => (S.mat (w.2.2 i).1,
          S.mat (w.2.2 i).1 *ᵥ w.2.1 + (fun j => S.noise ((w.2.2 i).2 j)) +
            (kdmRed S Ψ A b false).msg w.1 i • ext w.2.1)) = true) := by
  let φ : ((lheRed S Ψ A b).Ω × Ψ.KC × (Fin (n + 1) → Ψ.RC)) ≃
      ((kdmRed S Ψ A b false).Ω × (Fin n → ZMod q) × (Fin (n + 1) → S.GC)) :=
    { toFun := fun v => ((v.1.1, v.2.1, v.2.2, v.1.2.2.1, v.1.2.2.2.2), v.1.2.1, v.1.2.2.2.1)
      invFun := fun u => ((u.1.1, u.2.1, u.1.2.2.2.1, u.2.2, u.1.2.2.2.2), u.1.2.1, u.1.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (prob_congr _ _ (fun w => ?_)).trans (prob_equiv_toFun φ _)
  dsimp only [φ]
  exact Iff.rfl

lemma sec_kdm_rand (b : Bool) :
    prob (fun w : (kdmRed S Ψ A b false).Ω × (Fin (n + 1) → S.DS × (Fin (n + 1) → ZMod q)) =>
        (kdmRed S Ψ A b false).run w.1 (fun i => (S.mat (w.2 i).1, (w.2 i).2)) = true) =
      prob (fun w : (kdmRed S Ψ A b true).Ω × (Fin (n + 1) → S.DS × (Fin (n + 1) → ZMod q)) =>
        (kdmRed S Ψ A b true).run w.1 (fun i => (S.mat (w.2 i).1, (w.2 i).2)) = true) := rfl

lemma sec_kdm_lpn (b : Bool) :
    prob (fun w : (kdmRed S Ψ A b true).Ω × (Fin n → ZMod q) × (Fin (n + 1) → S.GC) =>
        (kdmRed S Ψ A b true).run w.1 (fun i => (S.mat (w.2.2 i).1,
          S.mat (w.2.2 i).1 *ᵥ w.2.1 + (fun j => S.noise ((w.2.2 i).2 j)) +
            (kdmRed S Ψ A b true).msg w.1 i • ext w.2.1)) = true) =
      prob (fun w : (lpnRed S Ψ A b).Ω × (Fin n → ZMod q) × (Fin m → S.RS × S.NC) =>
        (lpnRed S Ψ A b).run w.1 (fun j => (S.row (w.2.2 j).1,
          S.row (w.2.2 j).1 ⬝ᵥ w.2.1 + S.noise (w.2.2 j).2)) = true) := by
  let φ : ((kdmRed S Ψ A b true).Ω × (Fin n → ZMod q) × (Fin (n + 1) → S.GC)) ≃
      ((lpnRed S Ψ A b).Ω × (Fin n → ZMod q) × (Fin m → S.RS × S.NC)) :=
    { toFun := fun v => ((v.1.1, v.1.2.1, v.1.2.2.1, v.2.1, v.2.2), v.1.2.2.2.1, v.1.2.2.2.2)
      invFun := fun u => ((u.1.1, u.1.2.1, u.1.2.2.1, u.2.1, u.2.2), u.1.2.2.2.1, u.1.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (prob_congr _ _ (fun w => ?_)).trans (prob_equiv_toFun φ _)
  simp only [φ, kdmRed, lpnRed, runA, if_true, Samp.gsw, gswEnc, Samp.reg, regEnc, zero_smul, add_zero,
    Pi.zero_apply]

lemma sec_lpn_rand :
    prob (fun w : (lpnRed S Ψ A false).Ω × (Fin m → S.RS × ZMod q) =>
        (lpnRed S Ψ A false).run w.1 (fun j => (S.row (w.2 j).1, (w.2 j).2)) = true) =
      prob (fun w : (lpnRed S Ψ A true).Ω × (Fin m → S.RS × ZMod q) =>
        (lpnRed S Ψ A true).run w.1 (fun j => (S.row (w.2 j).1, (w.2 j).2)) = true) := by
  -- the messages depend only on the first component
  let ekw : (lpnRed S Ψ A false).Ω → EK Ψ := fun w =>
    ((Ψ.keygen w.2.1).2, fun i => S.gsw w.2.2.2.1 0 (w.2.2.2.2 i),
      fun i => Ψ.enc (Ψ.keygen w.2.1).1 0 (w.2.2.1 i))
  let δ : (lpnRed S Ψ A false).Ω → Fin m → ZMod q := fun w j =>
    (A.choose w.1 (ekw w)).1 j - (A.choose w.1 (ekw w)).2 j
  let φ : ((lpnRed S Ψ A false).Ω × (Fin m → S.RS × ZMod q)) ≃
      ((lpnRed S Ψ A true).Ω × (Fin m → S.RS × ZMod q)) :=
    { toFun := fun w => (w.1, fun j => ((w.2 j).1, (w.2 j).2 + δ w.1 j))
      invFun := fun w => (w.1, fun j => ((w.2 j).1, (w.2 j).2 - δ w.1 j))
      left_inv := by rintro ⟨w, u⟩; simp
      right_inv := by rintro ⟨w, u⟩; simp }
  refine (prob_congr _ _ (fun w => ?_)).trans (prob_equiv_toFun φ _)
  dsimp only [φ]
  simp only [lpnRed, runA, if_true, Bool.false_eq_true, if_false]
  apply Eq.congr_left
  congr 1
  funext j
  congr 1
  simp only [δ, ekw]
  ring

end

lemma chain9 (x0 x1 y0 y1 z0 z1 v0 v1 u0 u1 : ℝ) (hu : u0 = u1) :
    |x0 - x1| ≤ (|x1 - y1| + |y1 - z1| + |v1 - z1| + |v1 - u1|) +
      (|x0 - y0| + |y0 - z0| + |v0 - z0| + |v0 - u0|) := by
  subst hu
  have h1 := abs_sub_le x0 y0 z0
  have h2 := abs_sub_le x0 z0 v0
  have h3 := abs_sub_le x0 v0 u0
  have h4 := abs_sub_le x0 u0 v1
  have h5 := abs_sub_le x0 v1 z1
  have h6 := abs_sub_le x0 z1 y1
  have h7 := abs_sub_le x0 y1 x1
  rw [abs_sub_comm z0 v0] at h2
  rw [abs_sub_comm u0 v1] at h4
  rw [abs_sub_comm z1 y1] at h6
  rw [abs_sub_comm y1 x1] at h7
  linarith

theorem she_secure' {q n : ℕ} [NeZero q] (S : Samp q n) (Ψ : LHE q n) {m : ℕ}
    (A : SHEAdv Ψ m) :
    advSHE S Ψ A ≤
      ∑ b : Bool, (advLHE Ψ (lheRed S Ψ A b) + advKDM S (kdmRed S Ψ A b false) +
        advKDM S (kdmRed S Ψ A b true) + advLPN S (lpnRed S Ψ A b)) := by
  simp only [Fintype.sum_bool]
  unfold advSHE advLHE advKDM advLPN
  rw [sec_lhe_real, sec_lhe_real, sec_lhe_kdm, sec_lhe_kdm, sec_kdm_lpn, sec_kdm_lpn,
    sec_kdm_rand, sec_kdm_rand]
  exact chain9 _ _ _ _ _ _ _ _ _ _ (sec_lpn_rand S Ψ A)

end CitySHE

theorem solution : type_of% @CitySHE.good_closure := @CitySHE.good_closure
