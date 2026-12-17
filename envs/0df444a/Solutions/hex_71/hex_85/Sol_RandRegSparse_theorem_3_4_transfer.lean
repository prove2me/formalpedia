-- Prove2me | solution 1 for RandRegSparse.theorem_3_4_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:42:48.322515+00:00
-- url     : https://prove2.me/submissions/7f6d97c5-4934-4ffe-a27d-f8d109534a0c

import Mathlib
import Definitions.hex_23.hex_73.Def_RandRegSparse_ExcessLoss
import Theorems.hex_6f.hex_a7.Thm_RandRegSparse_lemma_3_7
import Theorems.hex_81.hex_a3.Thm_RandRegSparse_lemma_3_8

namespace RandRegSparse.L38

open RandRegSparse

/-- The set of LP values. -/
def vals {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x : Fin n → Fin n → ℝ, IsFeasibleFlow E D x ∧ v = ∑ i, ∑ j, x i j}

lemma fulfilled_eq {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    fulfilled E D = sSup (vals E D) := rfl

lemma val_le_n {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ n := by
  calc ∑ i, ∑ j, x i j ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hx.2.2.1 i)
    _ = n := by simp

lemma val_le_sum {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ ∑ j, D j := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => hx.2.2.2 j)

lemma zero_feasible {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    IsFeasibleFlow E D (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_refl _, fun _ _ _ => rfl, fun i => by simp, fun j => by simpa using hD j⟩

lemma vals_nonempty {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    (vals E D).Nonempty := ⟨_, _, zero_feasible E hD, rfl⟩

lemma vals_bdd {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    BddAbove (vals E D) := by
  refine ⟨n, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  exact val_le_n hx

lemma le_fulfilled {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ fulfilled E D :=
  le_csSup (vals_bdd E D) ⟨x, hx, rfl⟩

lemma fulfilled_le {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    {b : ℝ} (hb : ∀ x, IsFeasibleFlow E D x → ∑ i, ∑ j, x i j ≤ b) : fulfilled E D ≤ b :=
  csSup_le (vals_nonempty E hD) (by rintro v ⟨x, hx, rfl⟩; exact hb x hx)

lemma fulfilled_nonneg {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    0 ≤ fulfilled E D := by
  have := le_fulfilled (zero_feasible E hD)
  simpa using this

/-- `z(K_{n,n}, D) = min(n, ∑ D)`. -/
lemma fulfilled_top {n : ℕ} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    fulfilled (fun _ _ => True) D = min (n : ℝ) (∑ j, D j) := by
  apply le_antisymm
  · exact fulfilled_le hD (fun x hx => le_min (val_le_n hx) (val_le_sum hx))
  · set T := ∑ j, D j with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => hD j)
    rcases eq_or_lt_of_le hT0 with h0 | hpos
    · rw [← h0, min_eq_right (Nat.cast_nonneg n)]
      exact fulfilled_nonneg _ hD
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero]
      exact le_trans (min_le_left _ _) (fulfilled_nonneg _ hD)
    set m := min (n : ℝ) T with hm
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hm0 : 0 ≤ m := le_min hnr.le hT0
    let x : Fin n → Fin n → ℝ := fun _ j => D j * m / (n * T)
    have hfeas : IsFeasibleFlow (fun _ _ => True) D x := by
      refine ⟨fun i j => ?_, fun i j h => absurd trivial h, fun i => ?_, fun j => ?_⟩
      · exact div_nonneg (mul_nonneg (hD j) hm0) (mul_nonneg hnr.le hT0)
      · have : ∑ j, x i j = m / n := by
          simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT]
          field_simp
        rw [this, div_le_one hnr]; exact min_le_left _ _
      · have : ∑ i, x i j = D j * (m / T) := by
          simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
        rw [this]
        have : m / T ≤ 1 := by rw [div_le_one hpos]; exact min_le_right _ _
        nlinarith [hD j]
    have hval : ∑ i, ∑ j, x i j = m := by
      simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← hval]; exact le_fulfilled hfeas

/-- Monotonicity of `z(G, ·)`. -/
lemma fulfilled_mono {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    (hle : ∀ j, D j ≤ D' j) : fulfilled E D ≤ fulfilled E D' :=
  fulfilled_le hD (fun x hx =>
    le_fulfilled ⟨hx.1, hx.2.1, hx.2.2.1, fun j => (hx.2.2.2 j).trans (hle j)⟩)

/-- (A.16): `z(G, D) − z(G, D') ≤ ∑ (D − D')` for `0 ≤ D' ≤ D`, by column scaling. -/
lemma fulfilled_sub_le {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ}
    (h : ∀ j, 0 ≤ D' j ∧ D' j ≤ D j) :
    fulfilled E D ≤ fulfilled E D' + ∑ j, (D j - D' j) := by
  have hD : ∀ j, 0 ≤ D j := fun j => (h j).1.trans (h j).2
  apply fulfilled_le hD
  intro x hx
  set c : Fin n → ℝ := fun j => ∑ i, x i j with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg (fun i _ => hx.1 i j)
  let s : Fin n → ℝ := fun j => if c j ≤ D' j then 1 else D' j / c j
  have hs0 : ∀ j, 0 ≤ s j := by
    intro j; simp only [s]; split_ifs
    · norm_num
    · exact div_nonneg (h j).1 (hc0 j)
  have hs1 : ∀ j, s j ≤ 1 := by
    intro j; simp only [s]; split_ifs with hj
    · exact le_refl _
    · push_neg at hj
      rw [div_le_one ((h j).1.trans_lt hj)]; exact hj.le
  have hcs : ∀ j, c j * s j = min (c j) (D' j) := by
    intro j; simp only [s]; split_ifs with hj
    · rw [mul_one, min_eq_left hj]
    · push_neg at hj
      have : c j ≠ 0 := ((h j).1.trans_lt hj).ne'
      rw [min_eq_right hj.le]; field_simp
  let x' : Fin n → Fin n → ℝ := fun i j => x i j * s j
  have hfeas : IsFeasibleFlow E D' x' := by
    refine ⟨fun i j => mul_nonneg (hx.1 i j) (hs0 j), fun i j hE => by simp [x', hx.2.1 i j hE],
      fun i => ?_, fun j => ?_⟩
    · calc ∑ j, x' i j ≤ ∑ j, x i j :=
            Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hx.1 i j) (hs1 j))
        _ ≤ 1 := hx.2.2.1 i
    · have : ∑ i, x' i j = c j * s j := by simp [x', c, Finset.sum_mul]
      rw [this, hcs]; exact min_le_right _ _
  have h1 := le_fulfilled hfeas
  have hval : ∑ i, ∑ j, x' i j = ∑ j, min (c j) (D' j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hcs]; simp [x', c, Finset.sum_mul]
  have hval0 : ∑ i, ∑ j, x i j = ∑ j, c j := by rw [Finset.sum_comm]
  have hmin : ∀ j, c j - (D j - D' j) ≤ min (c j) (D' j) := by
    intro j
    apply le_min
    · linarith [(h j).2]
    · linarith [hx.2.2.2 j]
  have : ∑ j, c j - ∑ j, (D j - D' j) ≤ ∑ j, min (c j) (D' j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum (fun j _ => hmin j)
  linarith

end RandRegSparse.L38
namespace RandRegSparse.T34

open RandRegSparse RandRegSparse.L38 MeasureTheory

variable {n : ℕ} {p : ℝ}

lemma dStar_nonneg (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) (j : Fin n) : 0 ≤ dStar n p t j := by
  unfold dStar
  split_ifs
  · positivity
  · have h := Nat.floor_le (mul_nonneg ht hp.le)
    have : (⌊t * p⌋₊ : ℝ) / p ≤ t := by rw [div_le_iff₀ hp]; exact h
    linarith
  · exact le_refl _

lemma dStar_le (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) (j : Fin n) : dStar n p t j ≤ 1 / p := by
  unfold dStar
  split_ifs
  · exact le_refl _
  · have h := Nat.lt_floor_add_one (t * p)
    have : t < (⌊t * p⌋₊ + 1 : ℝ) / p := by rw [lt_div_iff₀ hp]; exact h
    rw [add_div] at this; linarith
  · positivity

lemma dStar_mono (hp : 0 < p) {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (j : Fin n) :
    dStar n p t j ≤ dStar n p t' j := by
  have ht' : 0 ≤ t' := ht.trans htt
  have hk : ⌊t * p⌋₊ ≤ ⌊t' * p⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right htt hp.le)
  have hnn := dStar_nonneg (n := n) hp ht' j
  unfold dStar at hnn ⊢
  by_cases h1 : (j : ℕ) < ⌊t * p⌋₊
  · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hk)]
  rw [if_neg h1]
  by_cases h2 : (j : ℕ) = ⌊t * p⌋₊
  · rw [if_pos h2]
    rcases lt_or_eq_of_le hk with hlt | heq
    · rw [if_pos (h2 ▸ hlt)]
      have h := Nat.lt_floor_add_one (t * p)
      have : t < (⌊t * p⌋₊ + 1 : ℝ) / p := by rw [lt_div_iff₀ hp]; exact h
      rw [add_div] at this; linarith
    · rw [if_neg (by omega), if_pos (h2.trans heq), ← heq]; linarith
  · rw [if_neg h2]; exact hnn

lemma sum_dStar_n (hp0 : 0 < p) (hp1 : p < 1) : ∑ j, dStar n p n j = n := by
  have hpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set k := ⌊(n : ℝ) * p⌋₊ with hk
  have hkn : k ≤ n := by
    rw [hk]; apply Nat.floor_le_of_le
    calc (n : ℝ) * p ≤ n * 1 := mul_le_mul_of_nonneg_left hp1.le hpos
      _ = n := mul_one _
  have hpoint : ∀ j : Fin n, dStar n p n j =
      (if (j : ℕ) < k then 1 / p else 0) + (if (j : ℕ) = k then (n : ℝ) - k / p else 0) := by
    intro j; unfold dStar; rw [← hk]
    by_cases h1 : (j : ℕ) < k
    · rw [if_pos h1, if_pos h1, if_neg (by omega)]; ring
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : (j : ℕ) = k
      · rw [if_pos h2]; simp [h2]
      · rw [if_neg h2]; simp [h2]
  rw [Finset.sum_congr rfl (fun j _ => hpoint j)]
  rw [Fin.sum_univ_eq_sum_range
    (fun m => (if m < k then 1 / p else 0) + (if m = k then (n : ℝ) - k / p else 0)) n]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) k (fun _ => (n : ℝ) - k / p)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hf : (Finset.range n).filter (· < k) = Finset.range k := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf, Finset.card_range, nsmul_eq_mul]
  by_cases hkn' : k < n
  · rw [if_pos (Finset.mem_range.2 hkn')]; ring
  · rw [if_neg (by simpa using hkn')]
    have hk' : k = n := le_antisymm hkn (not_lt.1 hkn')
    rw [hk']
    -- k = ⌊n p⌋ = n forces p ≥ 1, impossible unless n = 0
    have h := Nat.floor_le (mul_nonneg hpos hp0.le)
    rw [← hk, hk'] at h
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have : (n : ℝ) ≤ n * p := h
      have hn : (0 : ℝ) < n := by exact_mod_cast h0
      nlinarith

lemma dStar_mem_slice (hp0 : 0 < p) (hp1 : p < 1) : dStar n p n ∈ slice n p n :=
  ⟨fun j => ⟨dStar_nonneg hp0 (Nat.cast_nonneg n) j, dStar_le hp0 (Nat.cast_nonneg n) j⟩,
    sum_dStar_n hp0 hp1⟩

lemma flexLoss_le_n (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    flexLoss E D ≤ n := by
  unfold flexLoss
  rw [fulfilled_top hD]
  have := fulfilled_nonneg E hD
  have := min_le_left (n : ℝ) (∑ j, D j)
  linarith

/-- `L(G, D⋆(t)) ≤ L(G, D⋆(n))` for every `t ∈ [0, n/p]` (p. 14). -/
lemma loss_dStar_le (hp0 : 0 < p) (hp1 : p < 1) (E : Fin n → Fin n → Prop) {t : ℝ}
    (ht : 0 ≤ t) : flexLoss E (dStar n p t) ≤ flexLoss E (dStar n p n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_total t n with h | h
  · exact (lemma_3_8 p hp0 hp1 E).2 _ _
      (fun j => ⟨dStar_nonneg hp0 ht j, dStar_mono hp0 ht h j⟩) (sum_dStar_n hp0 hp1).le
  · have hle : ∀ j, dStar n p n j ≤ dStar n p t j := fun j => dStar_mono hp0 hn h j
    have hnn : ∀ j, 0 ≤ dStar n p n j := fun j => dStar_nonneg hp0 hn j
    have hnt : ∀ j, 0 ≤ dStar n p t j := fun j => dStar_nonneg hp0 ht j
    have hsum : (n : ℝ) ≤ ∑ j, dStar n p t j := by
      rw [← sum_dStar_n (n := n) hp0 hp1]; exact Finset.sum_le_sum (fun j _ => hle j)
    unfold flexLoss
    rw [fulfilled_top hnt, fulfilled_top hnn, min_eq_left hsum, sum_dStar_n hp0 hp1, min_self]
    have := fulfilled_mono E hnn hle
    linarith


lemma card_pos (d : ℕ) : (0 : ℝ) < (Fintype.card (BiConfig n d) : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma excess_dStar_le (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    excessLoss n d a (dStar n p t) ≤
      n * bcmProb (fun σ : BiConfig n d => a < flexLoss σ.Adj (dStar n p n)) := by
  classical
  unfold excessLoss bcmE bcmProb
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (card_pos d).le
  have hnn : ∀ j, 0 ≤ dStar n p n j := fun j => dStar_nonneg hp0 (Nat.cast_nonneg n) j
  calc ∑ σ : BiConfig n d, max (flexLoss σ.Adj (dStar n p t) - a) 0
      ≤ ∑ σ : BiConfig n d, (if a < flexLoss σ.Adj (dStar n p n) then (n : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro σ _
        have h1 := loss_dStar_le hp0 hp1 σ.Adj ht
        have h2 := flexLoss_le_n σ.Adj hnn
        split_ifs with h
        · apply max_le <;> linarith [Nat.cast_nonneg (α := ℝ) n]
        · push_neg at h; apply max_le <;> linarith
    _ = n * ((Finset.univ.filter (fun σ : BiConfig n d => a < flexLoss σ.Adj (dStar n p n))).card) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma bcmProb_nonneg {d : ℕ} (A : BiConfig n d → Prop) : 0 ≤ bcmProb A := by
  unfold bcmProb; positivity

lemma bcmProb_compl {d : ℕ} (A : BiConfig n d → Prop) :
    bcmProb A = 1 - bcmProb (fun σ => ¬ A σ) := by
  classical
  unfold bcmProb
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BiConfig n d))) A
  have hC := card_pos (n := n) d
  rw [Finset.card_univ] at h
  have h' : ((Finset.univ.filter A).card : ℝ) + ((Finset.univ.filter (fun σ => ¬ A σ)).card : ℝ) =
      Fintype.card (BiConfig n d) := by exact_mod_cast h
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hC.ne']
  convert h' using 3; congr

end RandRegSparse.T34

open RandRegSparse RandRegSparse.L38 RandRegSparse.T34 MeasureTheory in
theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n d : ℕ) (a η : ℝ) (ha : 0 < a)
    (hη : bcmProb (fun σ : BiConfig n d => a < flexLoss σ.Adj (dStar n p n)) ≤ η)
    (μ : Measure (Fin n → ℝ)) (hμ : IsBoundedDemand p μ) :
    1 - n * η / a ≤ bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ 2 * a) := by
  classical
  haveI : IsProbabilityMeasure μ := hμ.1
  have hη0 : 0 ≤ η := (bcmProb_nonneg _).trans hη
  set C : ℝ := (Fintype.card (BiConfig n d) : ℝ) with hC
  have hCpos : 0 < C := card_pos d
  set f : BiConfig n d → (Fin n → ℝ) → ℝ := fun σ D => max (flexLoss σ.Adj D - a) 0 with hf
  -- a.e. bound on the total excess loss
  have hbox : ∀ᵐ D ∂μ, ∀ j, D j ∈ Set.Icc (0 : ℝ) (1 / p) := ae_all_iff.2 hμ.2
  have hF : ∀ᵐ D ∂μ, ∑ σ, f σ D ≤ C * (n * η) := by
    filter_upwards [hbox] with D hD
    set t := ∑ j, D j
    have ht0 : 0 ≤ t := Finset.sum_nonneg (fun j _ => (hD j).1)
    have htn : t ≤ n / p := by
      calc t ≤ ∑ _j : Fin n, 1 / p := Finset.sum_le_sum (fun j _ => (hD j).2)
        _ = n / p := by simp [div_eq_mul_inv]
    have hsl : D ∈ slice n p t := ⟨hD, rfl⟩
    have h1 := (lemma_3_7 p hp0 hp1 n d t a ⟨ht0, htn⟩ ha).2 D hsl
    have h2 := excess_dStar_le (n := n) hp0 hp1 d ha ht0
    have h3 : excessLoss n d a D = (∑ σ, f σ D) / C := rfl
    have h4 : excessLoss n d a D ≤ n * η :=
      (h1.trans h2).trans (mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg n))
    rw [h3, div_le_iff₀ hCpos] at h4
    linarith
  -- the bad set
  set Bad := Finset.univ.filter (fun σ : BiConfig n d => ¬ expectedFlexLoss σ.Adj μ ≤ 2 * a)
  have hint : ∀ σ ∈ Bad, Integrable (flexLoss σ.Adj) μ := by
    intro σ hσ
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hσ
    by_contra hni
    have : expectedFlexLoss σ.Adj μ = 0 := integral_undef hni
    linarith
  have hintf : ∀ σ ∈ Bad, Integrable (f σ) μ := by
    intro σ hσ
    exact ((hint σ hσ).sub (integrable_const a)).sup (integrable_const 0)
  have hlow : ∀ σ ∈ Bad, a < ∫ D, f σ D ∂μ := by
    intro σ hσ
    have hσ' := hσ
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hσ'
    have : ∫ D, (flexLoss σ.Adj D - a) ∂μ ≤ ∫ D, f σ D ∂μ :=
      integral_mono ((hint σ hσ).sub (integrable_const a)) (hintf σ hσ) (fun D => le_max_left _ _)
    rw [integral_sub (hint σ hσ) (integrable_const a), integral_const, probReal_univ,
      one_smul] at this
    unfold expectedFlexLoss at hσ'
    linarith
  have hup : ∫ D, ∑ σ ∈ Bad, f σ D ∂μ ≤ C * (n * η) := by
    have := integral_mono_ae (integrable_finsetSum Bad hintf) (integrable_const (C * (n * η)))
      (by
        filter_upwards [hF] with D hD
        refine le_trans ?_ hD
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad)
          (fun σ _ _ => le_max_right _ _))
    simpa [integral_const] using this
  have hcard : (Bad.card : ℝ) * a ≤ C * (n * η) := by
    rw [integral_finsetSum Bad hintf] at hup
    have : ∑ σ ∈ Bad, a ≤ ∑ σ ∈ Bad, ∫ D, f σ D ∂μ :=
      Finset.sum_le_sum (fun σ hσ => (hlow σ hσ).le)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  rw [bcmProb_compl]
  have : bcmProb (fun σ : BiConfig n d => ¬ expectedFlexLoss σ.Adj μ ≤ 2 * a) ≤ n * η / a := by
    have h1 : bcmProb (fun σ : BiConfig n d => ¬ expectedFlexLoss σ.Adj μ ≤ 2 * a) ≤ Bad.card / C := by
      unfold bcmProb
      apply div_le_div_of_nonneg_right _ hCpos.le
      exact_mod_cast Finset.card_le_card (fun σ hσ => Finset.mem_filter.2
        ⟨Finset.mem_univ _, (Finset.mem_filter.1 hσ).2⟩)
    refine h1.trans ?_
    rw [div_le_div_iff₀ hCpos ha]
    have e : (n : ℝ) * η * C = C * (n * η) := by ring
    linarith
  linarith
