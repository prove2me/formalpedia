-- Prove2me | solution 1 for OrderTrotter.eq56_circuit_tail
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:38:16.992634+00:00
-- url     : https://prove2.me/submissions/4f580ea2-1c9a-47b6-b12b-d65d3bf9d2c7

import Mathlib
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments

set_option autoImplicit false

open OrderTrotter

namespace E67Aux

/-- Two-qubit embeddings on disjoint windows commute. -/
lemma embedMat_comm (n a b : ℕ) (A B : QMat 2) (ha : 1 ≤ a) (hab : a + 2 ≤ b) (hb : b ≤ n) :
    embedMat n 2 a A * embedMat n 2 b B = embedMat n 2 b B * embedMat n 2 a A := by
  classical
  ext x y
  simp only [Matrix.mul_apply, embedMat, Matrix.of_apply]
  -- the unique intermediate configurations
  set z₁ : Qubits n := fun i => if a ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < a + 2 then y i else x i with hz₁
  set z₂ : Qubits n := fun i => if b ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 < b + 2 then y i else x i with hz₂
  by_cases hxy : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) →
      ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → x i = y i
  · rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
    · -- evaluate both terms
      have c1 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → x i = z₁ i := by
        intro i hi
        simp only [hz₁]
        rw [if_neg (by omega)]
      have c2 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → z₁ i = y i := by
        intro i hi
        simp only [hz₁]
        split_ifs with h
        · rfl
        · exact hxy i (by omega) hi
      have c3 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → x i = z₂ i := by
        intro i hi
        simp only [hz₂]
        rw [if_neg (by omega)]
      have c4 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → z₂ i = y i := by
        intro i hi
        simp only [hz₂]
        split_ifs with h
        · rfl
        · exact hxy i hi (by omega)
      rw [if_pos c1, if_pos c2, if_pos c3, if_pos c4]
      have e1 : (fun t : Fin 2 => bit z₁ (a - 1 + t)) = fun t : Fin 2 => bit y (a - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₁]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_pos (by simp; omega)]
      have e2 : (fun t : Fin 2 => bit z₁ (b - 1 + t)) = fun t : Fin 2 => bit x (b - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₁]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_neg (by simp; omega)]
      have e3 : (fun t : Fin 2 => bit z₂ (b - 1 + t)) = fun t : Fin 2 => bit y (b - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₂]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_pos (by simp; omega)]
      have e4 : (fun t : Fin 2 => bit z₂ (a - 1 + t)) = fun t : Fin 2 => bit x (a - 1 + (t : ℕ)) := by
        funext t
        have := t.isLt
        simp only [bit, hz₂]
        rw [dif_pos (by omega), dif_pos (by omega)]
        rw [if_neg (by simp; omega)]
      rw [e1, e2, e3, e4]
      ring
    · intro z _ hz
      by_cases h1 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → x i = z i
      · by_cases h2 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → z i = y i
        · exfalso
          apply hz
          funext i
          simp only [hz₂]
          split_ifs with h
          · exact h2 i (by omega)
          · exact (h1 i (by omega)).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      by_cases h1 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < a ∨ a + 2 ≤ (i : ℕ) + 1) → x i = z i
      · by_cases h2 : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < b ∨ b + 2 ≤ (i : ℕ) + 1) → z i = y i
        · exfalso
          apply hz
          funext i
          simp only [hz₁]
          split_ifs with h
          · exact h2 i (by omega)
          · exact (h1 i (by omega)).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hxy
    obtain ⟨i, hia, hib, hne⟩ := hxy
    have hz : ∀ (z : Qubits n) (c d : ℕ),
        ((i : ℕ) + 1 < c ∨ c + 2 ≤ (i : ℕ) + 1) → ((i : ℕ) + 1 < d ∨ d + 2 ≤ (i : ℕ) + 1) →
        ¬ ((∀ k : Fin (n + 1), ((k : ℕ) + 1 < c ∨ c + 2 ≤ (k : ℕ) + 1) → x k = z k) ∧
          (∀ k : Fin (n + 1), ((k : ℕ) + 1 < d ∨ d + 2 ≤ (k : ℕ) + 1) → z k = y k)) := by
      intro z c d hc hd ⟨h1, h2⟩
      exact hne ((h1 i hc).trans (h2 i hd))
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro z _
      by_cases h1 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < b ∨ b + 2 ≤ (k : ℕ) + 1) → x k = z k
      · by_cases h2 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < a ∨ a + 2 ≤ (k : ℕ) + 1) → z k = y k
        · exact absurd ⟨h1, h2⟩ (hz z b a hib hia)
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro z _
      by_cases h1 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < a ∨ a + 2 ≤ (k : ℕ) + 1) → x k = z k
      · by_cases h2 : ∀ k : Fin (n + 1), ((k : ℕ) + 1 < b ∨ b + 2 ≤ (k : ℕ) + 1) → z k = y k
        · exact absurd ⟨h1, h2⟩ (hz z a b hia hib)
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

/-- Local terms on non-adjacent labels commute. -/
lemma term_comm (n : ℕ) (h : ℕ → TwoQubit) (a b : ℕ) (hab : a + 2 ≤ b) :
    Commute (term n h a) (term n h b) := by
  unfold term
  by_cases ha : 1 ≤ a ∧ a ≤ n
  · by_cases hb : 1 ≤ b ∧ b ≤ n
    · rw [if_pos ha, if_pos hb]
      unfold embed
      have := embedMat_comm n a b (h a) (h b) ha.1 hab hb.2
      show Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 a (h a)) *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 b (h b)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 b (h b)) *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat n 2 a (h a))
      rw [← map_mul, ← map_mul, this]
    · rw [if_neg hb]
      exact Commute.zero_right _
  · rw [if_neg ha]
    exact Commute.zero_left _

/-- Evolutions of non-adjacent local terms commute. -/
lemma evol_comm (n : ℕ) (h : ℕ → TwoQubit) (a b : ℕ) (hab : a + 2 ≤ b ∨ b + 2 ≤ a) (s t : ℝ) :
    Commute (evol (term n h a) s) (evol (term n h b) t) := by
  unfold evol
  apply Commute.exp
  apply Commute.smul_left
  apply Commute.smul_right
  rcases hab with hab | hab
  · exact term_comm n h a b hab
  · exact (term_comm n h b a hab).symm

/-- The embedding of a Hermitian matrix is Hermitian. -/
lemma embedMat_isHermitian (n m j : ℕ) (B : QMat m) (hB : B.IsHermitian) :
    (embedMat n m j B).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedMat, Matrix.of_apply]
  have hsymm : (∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + m ≤ (i : ℕ) + 1) → y i = x i) ↔
      (∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + m ≤ (i : ℕ) + 1) → x i = y i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases hc : ∀ i : Fin (n + 1), ((i : ℕ) + 1 < j ∨ j + m ≤ (i : ℕ) + 1) → x i = y i
  · rw [if_pos (hsymm.mpr hc), if_pos hc]
    have := congrFun (congrFun hB (fun t : Fin m => bit x (j - 1 + (t : ℕ))))
      (fun t : Fin m => bit y (j - 1 + (t : ℕ)))
    rw [Matrix.conjTranspose_apply] at this
    exact this
  · rw [if_neg (fun h => hc (hsymm.mp h)), if_neg hc, star_zero]

lemma term_star (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (j : ℕ) :
    star (term n h j) = term n h j := by
  unfold term
  split_ifs with hj
  · unfold embed
    rw [← map_star, Matrix.star_eq_conjTranspose, embedMat_isHermitian n 2 j (h j) (hh j hj.1 hj.2)]
  · exact (star_zero (Op n) : star (0 : Op n) = 0)

lemma Hsum_star (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (a b : ℕ) :
    star (Hsum n h a b) = Hsum n h a b := by
  unfold Hsum
  exact Finset.sum_induction _ (fun x : Op n => star x = x)
    (fun x y hx hy => (star_add x y).trans (congrArg₂ (· + ·) hx hy))
    (star_zero (Op n)) (fun j _ => term_star n h hh j)

/-- `e^{−itX} = exp(t • (−(i X)))` with a real-cast scalar. -/
lemma evol_eq {n : ℕ} (X : Op n) (t : ℝ) :
    evol X t = NormedSpace.exp ((t : ℂ) • (-(Complex.I • X))) := by
  unfold evol
  congr 1
  rw [smul_neg, smul_smul, show -(Complex.I * (t : ℂ)) = -((t : ℂ) * Complex.I) by ring, neg_smul]

lemma evol_neg_eq {n : ℕ} (X : Op n) (t : ℝ) :
    evol X (-t) = NormedSpace.exp ((t : ℂ) • (Complex.I • X)) := by
  rw [evol_eq]
  congr 1
  push_cast
  rw [neg_smul_neg]

lemma star_evol {n : ℕ} (X : Op n) (hX : star X = X) (t : ℝ) :
    star (evol X t) = evol X (-t) := by
  unfold evol
  rw [NormedSpace.star_exp, star_smul, hX]
  congr 2
  simp

lemma exp_add_comm {n : ℕ} {x y : Op n} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)

lemma exp_mul_exp_neg {n : ℕ} (Y : Op n) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • Y) * NormedSpace.exp ((t : ℂ) • (-Y)) = 1 := by
  rw [smul_neg, ← exp_add_comm ((Commute.refl Y).smul_left (t : ℂ) |>.smul_right (t : ℂ) |>.neg_right),
    add_neg_cancel, NormedSpace.exp_zero]

lemma exp_neg_mul_exp {n : ℕ} (Y : Op n) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (-Y)) * NormedSpace.exp ((t : ℂ) • Y) = 1 := by
  have := exp_mul_exp_neg (-Y) t
  rwa [neg_neg] at this

lemma exp_comm_self {n : ℕ} (Y : Op n) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • Y) * Y = Y * NormedSpace.exp ((t : ℂ) • Y) :=
  (((Commute.refl Y).smul_left (t : ℂ)).exp_left).eq


/-! ### Gates are unitary and gates on distant labels commute -/

lemma gate_eq {n : ℕ} (h : ℕ → TwoQubit) (τ : ℝ) (g : ℕ × ℝ) :
    gate (term n h) τ g = evol (term n h g.1) (g.2 * τ) := rfl

lemma gate_star {n : ℕ} (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (τ : ℝ) (g : ℕ × ℝ) :
    star (gate (term n h) τ g) = evol (term n h g.1) (-(g.2 * τ)) :=
  star_evol _ (term_star n h hh g.1) _

lemma evol_neg_mul {n : ℕ} (X : Op n) (s : ℝ) : evol X (-s) * evol X s = 1 := by
  rw [evol_neg_eq, evol_eq]
  exact exp_mul_exp_neg _ s

lemma evol_mul_neg {n : ℕ} (X : Op n) (s : ℝ) : evol X s * evol X (-s) = 1 := by
  rw [evol_neg_eq, evol_eq]
  exact exp_neg_mul_exp _ s

lemma gate_unitary {n : ℕ} (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (τ : ℝ) (g : ℕ × ℝ) :
    gate (term n h) τ g ∈ unitary (Op n) := by
  rw [Unitary.mem_iff, gate_star h hh]
  exact ⟨evol_neg_mul _ _, evol_mul_neg _ _⟩

lemma star_gate_mul {n : ℕ} (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (τ : ℝ) (g : ℕ × ℝ) :
    star (gate (term n h) τ g) * gate (term n h) τ g = 1 := by
  rw [gate_star h hh]
  exact evol_neg_mul _ _

lemma norm_mul_gate {n : ℕ} (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (τ : ℝ) (g : ℕ × ℝ)
    (A : Op n) : ‖A * gate (term n h) τ g‖ = ‖A‖ :=
  CStarRing.norm_mul_coe_unitary A ⟨_, gate_unitary h hh τ g⟩

lemma norm_star_gate_mul {n : ℕ} (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (τ : ℝ)
    (g : ℕ × ℝ) (A : Op n) : ‖star (gate (term n h) τ g) * A‖ = ‖A‖ :=
  CStarRing.norm_coe_unitary_mul (star (⟨_, gate_unitary h hh τ g⟩ : unitary (Op n))) A

/-! ### Closed forms of the two recursions -/

/-- The gate product of a gate list. -/
noncomputable def gprod {n : ℕ} (h : ℕ → TwoQubit) (τ : ℝ) (l : GateList) : Op n :=
  (l.map (gate (term n h) τ)).prod

/-- The unsliced recursion: conjugate the gates of label `≤ k − q`, right-multiply the others. -/
noncomputable def fStep {n : ℕ} (h : ℕ → TwoQubit) (k q : ℕ) (τ : ℝ) (W : Op n) (g : ℕ × ℝ) : Op n :=
  if k - q < g.1 ∧ g.1 ≤ k then W * gate (term n h) τ g
  else if g.1 ≤ k - q then star (gate (term n h) τ g) * W * gate (term n h) τ g
  else W

lemma wStep_closed {n : ℕ} (h : ℕ → TwoQubit) (k q L : ℕ) (hqL : q ≤ L) (τ : ℝ) :
    ∀ (l : GateList) (A B : Op n),
      l.foldl (wStep n h k q L τ) (star A * B) =
        star (A * gprod h τ (keep (fun j => k - L < j ∧ j ≤ k - q) l)) *
          (B * gprod h τ (keep (fun j => k - L < j ∧ j ≤ k) l))
  | [], A, B => by simp [gprod, keep]
  | g :: l, A, B => by
      rw [List.foldl_cons]
      by_cases h1 : k - q < g.1 ∧ g.1 ≤ k
      · have e : wStep n h k q L τ (star A * B) g = star A * (B * gate (term n h) τ g) := by
          unfold wStep; rw [if_pos h1, mul_assoc]
        rw [e, wStep_closed h k q L hqL τ l A (B * gate (term n h) τ g)]
        have k1 : keep (fun j => k - L < j ∧ j ≤ k - q) (g :: l) =
            keep (fun j => k - L < j ∧ j ≤ k - q) l := by
          simp only [keep, List.filter_cons]
          rw [if_neg (by simp; omega)]
        have k2 : keep (fun j => k - L < j ∧ j ≤ k) (g :: l) =
            g :: keep (fun j => k - L < j ∧ j ≤ k) l := by
          simp only [keep, List.filter_cons]
          rw [if_pos (by simp; omega)]
        rw [k1, k2]
        simp only [gprod, List.map_cons, List.prod_cons, mul_assoc]
      · by_cases h2 : k - L < g.1 ∧ g.1 ≤ k - q
        · have e : wStep n h k q L τ (star A * B) g =
              star (A * gate (term n h) τ g) * (B * gate (term n h) τ g) := by
            unfold wStep; rw [if_neg h1, if_pos h2, star_mul]
            simp only [mul_assoc]
          rw [e, wStep_closed h k q L hqL τ l]
          have k1 : keep (fun j => k - L < j ∧ j ≤ k - q) (g :: l) =
              g :: keep (fun j => k - L < j ∧ j ≤ k - q) l := by
            simp only [keep, List.filter_cons]
            rw [if_pos (by simp; omega)]
          have k2 : keep (fun j => k - L < j ∧ j ≤ k) (g :: l) =
              g :: keep (fun j => k - L < j ∧ j ≤ k) l := by
            simp only [keep, List.filter_cons]
            rw [if_pos (by simp; omega)]
          rw [k1, k2]
          simp only [gprod, List.map_cons, List.prod_cons, mul_assoc]
        · have e : wStep n h k q L τ (star A * B) g = star A * B := by
            unfold wStep; rw [if_neg h1, if_neg h2]
          rw [e, wStep_closed h k q L hqL τ l A B]
          have k1 : keep (fun j => k - L < j ∧ j ≤ k - q) (g :: l) =
              keep (fun j => k - L < j ∧ j ≤ k - q) l := by
            simp only [keep, List.filter_cons]
            rw [if_neg (by simp; omega)]
          have k2 : keep (fun j => k - L < j ∧ j ≤ k) (g :: l) =
              keep (fun j => k - L < j ∧ j ≤ k) l := by
            simp only [keep, List.filter_cons]
            rw [if_neg (by simp; omega)]
          rw [k1, k2]

lemma fStep_closed {n : ℕ} (h : ℕ → TwoQubit) (k q : ℕ) (τ : ℝ) :
    ∀ (l : GateList) (A B : Op n),
      l.foldl (fStep h k q τ) (star A * B) =
        star (A * gprod h τ (keep (fun j => j ≤ k - q) l)) *
          (B * gprod h τ (keep (fun j => j ≤ k) l))
  | [], A, B => by simp [gprod, keep]
  | g :: l, A, B => by
      rw [List.foldl_cons]
      by_cases h1 : k - q < g.1 ∧ g.1 ≤ k
      · have e : fStep h k q τ (star A * B) g = star A * (B * gate (term n h) τ g) := by
          unfold fStep; rw [if_pos h1, mul_assoc]
        rw [e, fStep_closed h k q τ l A (B * gate (term n h) τ g)]
        have k1 : keep (fun j => j ≤ k - q) (g :: l) = keep (fun j => j ≤ k - q) l := by
          simp only [keep, List.filter_cons]
          rw [if_neg (by simp; omega)]
        have k2 : keep (fun j => j ≤ k) (g :: l) = g :: keep (fun j => j ≤ k) l := by
          simp only [keep, List.filter_cons]
          rw [if_pos (by simp; omega)]
        rw [k1, k2]
        simp only [gprod, List.map_cons, List.prod_cons, mul_assoc]
      · by_cases h2 : g.1 ≤ k - q
        · have e : fStep h k q τ (star A * B) g =
              star (A * gate (term n h) τ g) * (B * gate (term n h) τ g) := by
            unfold fStep; rw [if_neg h1, if_pos h2, star_mul]
            simp only [mul_assoc]
          rw [e, fStep_closed h k q τ l]
          have k1 : keep (fun j => j ≤ k - q) (g :: l) = g :: keep (fun j => j ≤ k - q) l := by
            simp only [keep, List.filter_cons]
            rw [if_pos (by simp; omega)]
          have k2 : keep (fun j => j ≤ k) (g :: l) = g :: keep (fun j => j ≤ k) l := by
            simp only [keep, List.filter_cons]
            rw [if_pos (by simp; omega)]
          rw [k1, k2]
          simp only [gprod, List.map_cons, List.prod_cons, mul_assoc]
        · have e : fStep h k q τ (star A * B) g = star A * B := by
            unfold fStep; rw [if_neg h1, if_neg h2]
          rw [e, fStep_closed h k q τ l A B]
          have k1 : keep (fun j => j ≤ k - q) (g :: l) = keep (fun j => j ≤ k - q) l := by
            simp only [keep, List.filter_cons]
            rw [if_neg (by simp; omega)]
          have k2 : keep (fun j => j ≤ k) (g :: l) = keep (fun j => j ≤ k) l := by
            simp only [keep, List.filter_cons]
            rw [if_neg (by simp; omega)]
          rw [k1, k2]

lemma keep_keep (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ j, P j → Q j)
    (l : GateList) : keep P (keep Q l) = keep P l := by
  simp only [keep, List.filter_filter]
  apply List.filter_congr
  intro g _
  by_cases hp : P g.1
  · simp [hp, hPQ _ hp]
  · simp [hp]

/-- A gate commutes with the gate product of a list of gates on labels at distance `≥ 2`. -/
lemma commute_gprod {n : ℕ} (h : ℕ → TwoQubit) (τ : ℝ) (g : ℕ × ℝ) (l : GateList)
    (hl : ∀ g' ∈ l, g.1 + 2 ≤ g'.1) : Commute (gate (term n h) τ g) (gprod h τ l) := by
  apply Commute.list_prod_right
  intro x hx
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hx
  exact evol_comm n h g.1 g'.1 (Or.inl (hl g' hg')) _ _

lemma commute_star_gprod {n : ℕ} (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (τ : ℝ)
    (g : ℕ × ℝ) : ∀ (l : GateList), (∀ g' ∈ l, g.1 + 2 ≤ g'.1) →
    Commute (gate (term n h) τ g) (star (gprod h τ l))
  | [], _ => by
      have e : star (gprod h τ ([] : GateList)) = (1 : Op n) := by
        show star (1 : Op n) = 1
        exact star_one (Op n)
      rw [e]
      exact Commute.one_right _
  | g' :: l, hl => by
      have e : star (gprod h τ (g' :: l)) =
          star (gprod h τ l) * star (gate (term n h) τ g') := by
        show star (gate (term n h) τ g' * gprod h τ l) = _
        exact star_mul _ _
      rw [e]
      apply Commute.mul_right
      · exact commute_star_gprod h hh τ g l (fun g'' hg'' => hl g'' (List.mem_cons_of_mem _ hg''))
      · rw [gate_star h hh]
        exact evol_comm n h g.1 g'.1 (Or.inl (hl g' List.mem_cons_self)) _ _

end E67Aux

open E67Aux in
/-- Eq. (67) (arXiv:2610.03672v1, p. 12), the grouped circuit-tail bound. -/
theorem main67 (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h)
    (gs : GateList) (q L k : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) (hLk : L + 1 ≤ k) (hkn : k ≤ n)
    (τ : ℝ) :
    Wsl n h gs k q L τ (gatesUpTo gs k).length = circIncSl n h gs k q L τ ∧
    ‖circInc n h gs k q τ - circIncSl n h gs k q L τ‖ ≤ betaC n h gs k q L τ := by
  have h1 : star (1 : Op n) * 1 = 1 := by rw [mul_one]; exact star_one (Op n)
  have hW : ∀ ℓ, Wsl n h gs k q L τ ℓ =
      star (gprod h τ (keep (fun j => k - L < j ∧ j ≤ k - q) ((gatesUpTo gs k).take ℓ))) *
        gprod h τ (keep (fun j => k - L < j ∧ j ≤ k) ((gatesUpTo gs k).take ℓ)) := by
    intro ℓ
    unfold Wsl
    rw [← h1, wStep_closed h k q L hqL τ, one_mul, one_mul]
  have part1 : Wsl n h gs k q L τ (gatesUpTo gs k).length = circIncSl n h gs k q L τ := by
    rw [hW, List.take_length]
    unfold circIncSl prodFormula gatesUpTo
    rw [keep_keep _ _ (fun j hj => by omega), keep_keep _ _ (fun j hj => by omega)]
    rfl
  refine ⟨part1, ?_⟩
  set gl := gatesUpTo gs k with hgl
  set V : ℕ → Op n := fun ℓ => (gl.take ℓ).foldl (fStep h k q τ) 1 with hVdef
  have hV : V gl.length = circInc n h gs k q τ := by
    simp only [hVdef]
    rw [List.take_length, ← h1, fStep_closed h k q τ, one_mul, one_mul]
    unfold circInc Strunc prodFormula
    rw [hgl]
    unfold gatesUpTo
    rw [keep_keep _ _ (fun j hj => by omega), keep_keep _ _ (fun j hj => hj)]
    rfl
  set F : ℕ → ℝ := fun i => if hi : i < gl.length then
      (if gl[i].1 = k - L then ‖OrderTrotter.comm (Wsl n h gs k q L τ i) (gate (term n h) τ gl[i])‖ else 0)
    else 0 with hF
  have hbeta : betaC n h gs k q L τ = ∑ i ∈ Finset.range gl.length, F i := by
    unfold betaC
    rw [← hgl, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hF, dif_pos i.isLt, List.get_eq_getElem]
  have key : ∀ ℓ, ℓ ≤ gl.length → ‖V ℓ - Wsl n h gs k q L τ ℓ‖ ≤ ∑ i ∈ Finset.range ℓ, F i := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _
      simp [hVdef, Wsl]
    | succ ℓ ih =>
      intro hℓ
      have hlt : ℓ < gl.length := by omega
      have ihℓ := ih (by omega)
      have hV1 : V (ℓ + 1) = fStep h k q τ (V ℓ) gl[ℓ] := by
        simp only [hVdef, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hW1 : Wsl n h gs k q L τ (ℓ + 1) = wStep n h k q L τ (Wsl n h gs k q L τ ℓ) gl[ℓ] := by
        unfold Wsl
        rw [← hgl]
        simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hV1, hW1, Finset.sum_range_succ]
      have hu : star (gate (term n h) τ gl[ℓ]) * gate (term n h) τ gl[ℓ] = 1 :=
        star_gate_mul h hh τ gl[ℓ]
      by_cases c1 : k - q < gl[ℓ].1 ∧ gl[ℓ].1 ≤ k
      · have eF : F ℓ = 0 := by
          simp only [hF, dif_pos hlt]
          rw [if_neg (by omega)]
        unfold fStep wStep
        rw [if_pos c1, if_pos c1, ← sub_mul, norm_mul_gate h hh, eF, add_zero]
        exact ihℓ
      · by_cases c2 : k - L < gl[ℓ].1 ∧ gl[ℓ].1 ≤ k - q
        · have eF : F ℓ = 0 := by
            simp only [hF, dif_pos hlt]
            rw [if_neg (by omega)]
          unfold fStep wStep
          rw [if_neg c1, if_pos c2.2, if_neg c1, if_pos c2]
          rw [show star (gate (term n h) τ gl[ℓ]) * V ℓ * gate (term n h) τ gl[ℓ] -
              star (gate (term n h) τ gl[ℓ]) * Wsl n h gs k q L τ ℓ * gate (term n h) τ gl[ℓ] =
              star (gate (term n h) τ gl[ℓ]) * (V ℓ - Wsl n h gs k q L τ ℓ) *
                gate (term n h) τ gl[ℓ] by rw [mul_sub, sub_mul]]
          rw [norm_mul_gate h hh, norm_star_gate_mul h hh, eF, add_zero]
          exact ihℓ
        · by_cases c3 : gl[ℓ].1 ≤ k - L
          · unfold fStep wStep
            rw [if_neg c1, if_pos (show gl[ℓ].1 ≤ k - q by omega), if_neg c1, if_neg c2]
            set G := gate (term n h) τ gl[ℓ] with hG
            set Wl := Wsl n h gs k q L τ ℓ with hWl
            have hsplit : star G * V ℓ * G - Wl =
                star G * (V ℓ - Wl) * G + star G * (Wl * G - G * Wl) := by
              calc star G * V ℓ * G - Wl = star G * V ℓ * G - (star G * G) * Wl := by
                    rw [hu, one_mul]
                _ = star G * (V ℓ - Wl) * G + star G * (Wl * G - G * Wl) := by
                    simp only [mul_sub, sub_mul, mul_assoc]
                    abel
            rw [hsplit]
            calc ‖star G * (V ℓ - Wl) * G + star G * (Wl * G - G * Wl)‖
                ≤ ‖star G * (V ℓ - Wl) * G‖ + ‖star G * (Wl * G - G * Wl)‖ := norm_add_le _ _
              _ = ‖V ℓ - Wl‖ + ‖OrderTrotter.comm Wl G‖ := by
                  rw [norm_mul_gate h hh, norm_star_gate_mul h hh, norm_star_gate_mul h hh]
                  rfl
              _ ≤ ∑ i ∈ Finset.range ℓ, F i + F ℓ := by
                  apply add_le_add ihℓ
                  by_cases c4 : gl[ℓ].1 = k - L
                  · simp only [hF, dif_pos hlt, if_pos c4]
                    exact le_rfl
                  · have hcomm : OrderTrotter.comm Wl G = 0 := by
                      have hc : Commute G Wl := by
                        rw [hWl, hW ℓ]
                        apply Commute.mul_right
                        · apply commute_star_gprod h hh
                          intro g' hg'
                          have := (List.mem_filter.mp hg').2
                          simp only [decide_eq_true_eq] at this
                          omega
                        · apply commute_gprod h
                          intro g' hg'
                          have := (List.mem_filter.mp hg').2
                          simp only [decide_eq_true_eq] at this
                          omega
                      unfold OrderTrotter.comm
                      rw [hc.eq, sub_self]
                    rw [hcomm, norm_zero]
                    simp only [hF, dif_pos hlt, if_neg c4]
                    exact le_rfl
          · have eF : F ℓ = 0 := by
              simp only [hF, dif_pos hlt]
              rw [if_neg (by omega)]
            unfold fStep wStep
            rw [if_neg c1, if_neg (show ¬ gl[ℓ].1 ≤ k - q by omega), if_neg c1, if_neg c2, eF,
              add_zero]
            exact ihℓ
  rw [← hV, ← part1, hbeta]
  exact key gl.length le_rfl

/-- Eq. (56) (arXiv:2610.03672v1, p. 11): the case `q = 1` of Eq. (67). -/
theorem solution (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h)
    (gs : GateList) (L k : ℕ) (hL : 1 ≤ L) (hLk : L + 1 ≤ k) (hkn : k ≤ n) (τ : ℝ) :
    Wsl n h gs k 1 L τ (gatesUpTo gs k).length = circIncSl n h gs k 1 L τ ∧
    ‖circInc n h gs k 1 τ - circIncSl n h gs k 1 L τ‖ ≤ betaC n h gs k 1 L τ :=
  main67 n h hh gs 1 L k le_rfl hL hLk hkn τ
