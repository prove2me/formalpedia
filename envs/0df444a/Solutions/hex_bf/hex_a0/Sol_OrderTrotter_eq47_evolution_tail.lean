-- Prove2me | solution 1 for OrderTrotter.eq47_evolution_tail
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:50:45.630484+00:00
-- url     : https://prove2.me/submissions/a1883084-d6fb-4f30-a4e8-42d799f019b4

import Mathlib
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments

set_option autoImplicit false

open OrderTrotter

namespace E63Aux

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



/-! ### Generic analytic lemmas -/

lemma hasDerivAt_expc {n : ℕ} (Y : Op n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((u : ℂ) • Y)) (NormedSpace.exp ((t : ℂ) • Y) * Y) t := by
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) Y t

lemma evol_neg_mul' {n : ℕ} (X : Op n) (s : ℝ) : evol X (-s) * evol X s = 1 := by
  rw [evol_neg_eq, evol_eq]
  exact exp_mul_exp_neg _ s

lemma evol_mul_neg' {n : ℕ} (X : Op n) (s : ℝ) : evol X s * evol X (-s) = 1 := by
  rw [evol_neg_eq, evol_eq]
  exact exp_neg_mul_exp _ s

lemma evol_mem_unitary {n : ℕ} (X : Op n) (hX : star X = X) (s : ℝ) : evol X s ∈ unitary (Op n) := by
  rw [Unitary.mem_iff, star_evol X hX]
  exact ⟨evol_neg_mul' X s, evol_mul_neg' X s⟩

lemma hasDerivAt_evol {n : ℕ} (X : Op n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => evol X u) (evol X t * (-(Complex.I • X))) t := by
  have e : (fun u : ℝ => evol X u) = fun u : ℝ => NormedSpace.exp ((u : ℂ) • (-(Complex.I • X))) :=
    funext (fun u => evol_eq X u)
  rw [e, evol_eq]
  exact hasDerivAt_expc (-(Complex.I • X)) t

lemma hasDerivAt_evol_neg {n : ℕ} (X : Op n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => evol X (-u)) (evol X (-t) * (Complex.I • X)) t := by
  have e : (fun u : ℝ => evol X (-u)) = fun u : ℝ => NormedSpace.exp ((u : ℂ) • (Complex.I • X)) :=
    funext (fun u => evol_neg_eq X u)
  rw [e, evol_neg_eq]
  exact hasDerivAt_expc (Complex.I • X) t

lemma evol_comm_gen {n : ℕ} (X : Op n) (c : ℂ) (t : ℝ) : evol X t * (c • X) = (c • X) * evol X t := by
  unfold evol
  exact ((Commute.refl X).smul_left _ |>.smul_right c).exp_left.eq

lemma continuous_evol {n : ℕ} (X : Op n) : Continuous (fun u : ℝ => evol X u) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_evol X t).continuousAt)

lemma continuous_evol_neg {n : ℕ} (X : Op n) : Continuous (fun u : ℝ => evol X (-u)) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_evol_neg X t).continuousAt)

/-- Fencing: a derivative bound by `B'` gives a bound by `B`. -/
lemma norm_le_of_deriv {n : ℕ} {Φ Φ' : ℝ → Op n} {B B' : ℝ → ℝ}
    (hB : ∀ x, HasDerivAt B (B' x) x) (hB0 : B 0 = 0) (hΦ : ∀ x, HasDerivAt Φ (Φ' x) x)
    (hbd : ∀ x, 0 ≤ x → ‖Φ' x‖ ≤ B' x) (τ : ℝ) (hτ : 0 ≤ τ) : ‖Φ τ - Φ 0‖ ≤ B τ := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun x => Φ x - Φ 0) (f' := Φ')
    (a := 0) (b := τ) ?_ ?_ ?_ hB ?_ (Set.right_mem_Icc.mpr hτ)
  · exact fun x _ => ((hΦ x).continuousAt.sub continuousAt_const).continuousWithinAt
  · intro x _
    exact ((hΦ x).sub_const (Φ 0)).hasDerivWithinAt
  · simp [hB0]
  · intro x hx
    exact hbd x hx.1

lemma norm_I_smul {n : ℕ} (Z : Op n) : ‖Complex.I • Z‖ = ‖Z‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

lemma norm_neg_I_smul {n : ℕ} (Z : Op n) : ‖(-Complex.I) • Z‖ = ‖Z‖ := by
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]

/-- Unitary invariance with explicit evolutions. -/
lemma norm_evol_mul {n : ℕ} (X : Op n) (hX : star X = X) (s : ℝ) (Z : Op n) :
    ‖evol X s * Z‖ = ‖Z‖ :=
  CStarRing.norm_coe_unitary_mul ⟨_, evol_mem_unitary X hX s⟩ Z

lemma norm_mul_evol {n : ℕ} (X : Op n) (hX : star X = X) (s : ℝ) (Z : Op n) :
    ‖Z * evol X s‖ = ‖Z‖ :=
  CStarRing.norm_mul_coe_unitary Z ⟨_, evol_mem_unitary X hX s⟩

lemma opmul_neg {n : ℕ} (a b : Op n) : a * -b = -(a * b) := mul_neg a b

lemma opneg_mul {n : ℕ} (a b : Op n) : -a * b = -(a * b) := neg_mul a b

lemma opsmul_neg {n : ℕ} (c : ℂ) (a : Op n) : c • -a = -(c • a) := smul_neg c a

lemma evol_comm_neg {n : ℕ} (X : Op n) (t : ℝ) :
    evol X t * (-(Complex.I • X)) = (-(Complex.I • X)) * evol X t := by
  rw [opmul_neg, opneg_mul, evol_comm_gen]

lemma continuous_conj {n : ℕ} (A' B : Op n) :
    Continuous (fun t : ℝ => evol A' (-t) * B * evol A' t) :=
  ((continuous_evol_neg A').mul continuous_const).mul (continuous_evol A')

/-- Step 2: the interaction pictures with respect to `A` and `A'` differ by at most the integral
of `‖[A − A', e^{itA'} B e^{−itA'}]‖`. -/
lemma step2 {n : ℕ} (A A' B : Op n) (hA : star A = A) (x : ℝ) (hx : 0 ≤ x) :
    ‖evol A' (-x) * B * evol A' x - evol A (-x) * B * evol A x‖ ≤
      ∫ t in (0 : ℝ)..x, ‖OrderTrotter.comm (A - A') (evol A' (-t) * B * evol A' t)‖ := by
  set M : ℝ → Op n := fun t => evol A' (-t) * B * evol A' t with hM
  set f : ℝ → ℝ := fun t => ‖OrderTrotter.comm (A - A') (M t)‖ with hf
  have hfc : Continuous f := by
    have : Continuous (fun t => OrderTrotter.comm (A - A') (M t)) := by
      unfold OrderTrotter.comm
      exact (continuous_const.mul (continuous_conj A' B)).sub ((continuous_conj A' B).mul continuous_const)
    exact this.norm
  set N : ℝ → Op n := fun r => evol A r * M r * evol A (-r) with hN
  have hMd : ∀ r, HasDerivAt M ((evol A' (-r) * (Complex.I • A')) * B * evol A' r +
      evol A' (-r) * B * (evol A' r * (-(Complex.I • A')))) r := by
    intro r
    exact ((hasDerivAt_evol_neg A' r).mul_const B).mul (hasDerivAt_evol A' r)
  have hNd : ∀ r, HasDerivAt N
      ((evol A r * (-(Complex.I • A)) * M r + evol A r * ((evol A' (-r) * (Complex.I • A')) * B *
        evol A' r + evol A' (-r) * B * (evol A' r * (-(Complex.I • A'))))) * evol A (-r) +
        evol A r * M r * (evol A (-r) * (Complex.I • A))) r := by
    intro r
    exact ((hasDerivAt_evol A r).mul (hMd r)).mul (hasDerivAt_evol_neg A r)
  have hval : ∀ r, ‖(evol A r * (-(Complex.I • A)) * M r + evol A r * ((evol A' (-r) * (Complex.I • A')) *
        B * evol A' r + evol A' (-r) * B * (evol A' r * (-(Complex.I • A'))))) * evol A (-r) +
        evol A r * M r * (evol A (-r) * (Complex.I • A))‖ = f r := by
    intro r
    have c1 : evol A' (-r) * (Complex.I • A') = (Complex.I • A') * evol A' (-r) := evol_comm_gen A' _ _
    have c2 : evol A' r * (-(Complex.I • A')) = (-(Complex.I • A')) * evol A' r := evol_comm_neg A' r
    have c3 : evol A (-r) * (Complex.I • A) = (Complex.I • A) * evol A (-r) := evol_comm_gen A _ _
    have e : (evol A r * (-(Complex.I • A)) * M r + evol A r * ((evol A' (-r) * (Complex.I • A')) *
        B * evol A' r + evol A' (-r) * B * (evol A' r * (-(Complex.I • A'))))) * evol A (-r) +
        evol A r * M r * (evol A (-r) * (Complex.I • A)) =
        evol A r * (-(Complex.I • OrderTrotter.comm (A - A') (M r))) * evol A (-r) := by
      rw [c1, c3]
      simp only [hM, OrderTrotter.comm]
      simp only [smul_sub, sub_mul, mul_sub, opneg_mul, opmul_neg, opsmul_neg, smul_mul_assoc,
        mul_smul_comm, mul_assoc, add_mul, mul_add]
      abel
    rw [e, norm_mul_evol A hA, norm_evol_mul A hA, norm_neg, norm_I_smul]
  have hbound := norm_le_of_deriv (Φ := N) (B := fun r => ∫ t in (0 : ℝ)..r, f t) (B' := f)
    (fun r => (hfc.integral_hasStrictDerivAt 0 r).hasDerivAt) (by simp) hNd
    (fun r _ => le_of_eq (hval r)) x hx
  have hN0 : N 0 = B := by
    simp only [hN, hM, neg_zero]
    unfold evol
    simp
  have hdiff : evol A' (-x) * B * evol A' x - evol A (-x) * B * evol A x =
      evol A (-x) * (N x - N 0) * evol A x := by
    rw [hN0]
    simp only [hN, hM]
    have u1 : evol A (-x) * evol A x = 1 := evol_neg_mul' A x
    calc evol A' (-x) * B * evol A' x - evol A (-x) * B * evol A x
        = (evol A (-x) * evol A x) * (evol A' (-x) * B * evol A' x) * (evol A (-x) * evol A x) -
          evol A (-x) * B * evol A x := by rw [u1, one_mul, mul_one]
      _ = evol A (-x) * (evol A x * (evol A' (-x) * B * evol A' x) * evol A (-x) - B) * evol A x := by
          simp only [mul_sub, sub_mul, mul_assoc]
  rw [hdiff, norm_mul_evol A hA, norm_evol_mul A hA]
  exact hbound

lemma evol_zero {n : ℕ} (X : Op n) : evol X 0 = 1 := by
  unfold evol
  simp

/-- Step 1: the Duhamel bound for the increments. -/
lemma step1 {n : ℕ} (A A' B : Op n) (hA : star A = A) (hA' : star A' = A')
    (hAB : star (A + B) = A + B) (hA'B : star (A' + B) = A' + B) (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖evol A (-τ) * evol (A + B) τ - evol A' (-τ) * evol (A' + B) τ‖ ≤
      ∫ s in (0 : ℝ)..τ, (τ - s) * ‖OrderTrotter.comm (A - A') (evol A' (-s) * B * evol A' s)‖ := by
  set f : ℝ → ℝ := fun t => ‖OrderTrotter.comm (A - A') (evol A' (-t) * B * evol A' t)‖ with hf
  have hfc : Continuous f := by
    have : Continuous (fun t => OrderTrotter.comm (A - A') (evol A' (-t) * B * evol A' t)) := by
      unfold OrderTrotter.comm
      exact (continuous_const.mul (continuous_conj A' B)).sub ((continuous_conj A' B).mul continuous_const)
    exact this.norm
  set Φ : ℝ → Op n := fun x => evol (A' + B) (-x) * evol A' x * (evol A (-x) * evol (A + B) x) with hΦ
  have hΦd : ∀ x, HasDerivAt Φ
      ((evol (A' + B) (-x) * (Complex.I • (A' + B)) * evol A' x +
          evol (A' + B) (-x) * (evol A' x * (-(Complex.I • A')))) * (evol A (-x) * evol (A + B) x) +
        evol (A' + B) (-x) * evol A' x * (evol A (-x) * (Complex.I • A) * evol (A + B) x +
          evol A (-x) * (evol (A + B) x * (-(Complex.I • (A + B)))))) x := by
    intro x
    exact ((hasDerivAt_evol_neg (A' + B) x).mul (hasDerivAt_evol A' x)).mul
      ((hasDerivAt_evol_neg A x).mul (hasDerivAt_evol (A + B) x))
  have hΦn : ∀ x, 0 ≤ x → ‖(evol (A' + B) (-x) * (Complex.I • (A' + B)) * evol A' x +
          evol (A' + B) (-x) * (evol A' x * (-(Complex.I • A')))) * (evol A (-x) * evol (A + B) x) +
        evol (A' + B) (-x) * evol A' x * (evol A (-x) * (Complex.I • A) * evol (A + B) x +
          evol A (-x) * (evol (A + B) x * (-(Complex.I • (A + B)))))‖ ≤ ∫ t in (0 : ℝ)..x, f t := by
    intro x hx
    have c2 : evol A' x * (-(Complex.I • A')) = (-(Complex.I • A')) * evol A' x := evol_comm_neg A' x
    have c4 : evol (A + B) x * (-(Complex.I • (A + B))) = (-(Complex.I • (A + B))) * evol (A + B) x :=
      evol_comm_neg (A + B) x
    have e1 : (evol (A' + B) (-x) * (Complex.I • (A' + B)) * evol A' x +
          evol (A' + B) (-x) * (evol A' x * (-(Complex.I • A')))) * (evol A (-x) * evol (A + B) x) +
        evol (A' + B) (-x) * evol A' x * (evol A (-x) * (Complex.I • A) * evol (A + B) x +
          evol A (-x) * (evol (A + B) x * (-(Complex.I • (A + B))))) =
        Complex.I • (evol (A' + B) (-x) * B * evol A' x * evol A (-x) * evol (A + B) x -
          evol (A' + B) (-x) * evol A' x * evol A (-x) * B * evol (A + B) x) := by
      rw [c2, c4]
      simp only [smul_add, smul_sub, sub_mul, mul_sub, opneg_mul, opmul_neg, smul_mul_assoc,
        mul_smul_comm, mul_assoc, add_mul, mul_add]
      abel
    have u1 : evol A' x * evol A' (-x) = 1 := evol_mul_neg' A' x
    have u2 : evol A x * evol A (-x) = 1 := evol_mul_neg' A x
    have e2 : evol (A' + B) (-x) * B * evol A' x * evol A (-x) * evol (A + B) x -
          evol (A' + B) (-x) * evol A' x * evol A (-x) * B * evol (A + B) x =
        evol (A' + B) (-x) * evol A' x *
          ((evol A' (-x) * B * evol A' x) - (evol A (-x) * B * evol A x)) *
          (evol A (-x) * evol (A + B) x) := by
      calc evol (A' + B) (-x) * B * evol A' x * evol A (-x) * evol (A + B) x -
            evol (A' + B) (-x) * evol A' x * evol A (-x) * B * evol (A + B) x
          = evol (A' + B) (-x) * ((evol A' x * evol A' (-x)) * B) * evol A' x * evol A (-x) *
              evol (A + B) x -
            evol (A' + B) (-x) * evol A' x * evol A (-x) * (B * (evol A x * evol A (-x))) *
              evol (A + B) x := by rw [u1, u2, one_mul, mul_one]
        _ = _ := by simp only [mul_sub, sub_mul, mul_assoc]
    rw [e1, e2, norm_I_smul]
    rw [show evol (A' + B) (-x) * evol A' x *
          ((evol A' (-x) * B * evol A' x) - (evol A (-x) * B * evol A x)) *
          (evol A (-x) * evol (A + B) x) =
        evol (A' + B) (-x) * (evol A' x *
          (((evol A' (-x) * B * evol A' x) - (evol A (-x) * B * evol A x)) *
          evol A (-x) * evol (A + B) x)) by simp only [mul_assoc]]
    rw [norm_evol_mul _ hA'B, norm_evol_mul _ hA', norm_mul_evol _ hAB, norm_mul_evol _ hA]
    exact step2 A A' B hA x hx
  -- the boundary function
  set Bnd : ℝ → ℝ := fun x => x * (∫ t in (0 : ℝ)..x, f t) - ∫ t in (0 : ℝ)..x, t * f t with hBnd
  have hgc : Continuous (fun t : ℝ => t * f t) := continuous_id.mul hfc
  have hBd : ∀ x, HasDerivAt Bnd (∫ t in (0 : ℝ)..x, f t) x := by
    intro x
    have h1 := (hasDerivAt_id' x).mul (hfc.integral_hasStrictDerivAt 0 x).hasDerivAt
    have h2 := (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
    have h3 := h1.sub h2
    have e : 1 * (∫ t in (0 : ℝ)..x, f t) + x * f x - x * f x = ∫ t in (0 : ℝ)..x, f t := by ring
    rw [e] at h3
    exact h3
  have hB0 : Bnd 0 = 0 := by simp [hBnd]
  have hmain := norm_le_of_deriv (Φ := Φ) (B := Bnd) hBd hB0 hΦd hΦn τ hτ
  have hΦ0 : Φ 0 = 1 := by
    simp only [hΦ, neg_zero, evol_zero, mul_one]
  rw [hΦ0] at hmain
  have hfactor : evol A (-τ) * evol (A + B) τ - evol A' (-τ) * evol (A' + B) τ =
      evol A' (-τ) * (evol (A' + B) τ * (Φ τ - 1)) := by
    have v1 : evol (A' + B) τ * evol (A' + B) (-τ) = 1 := evol_mul_neg' (A' + B) τ
    have v2 : evol A' (-τ) * evol A' τ = 1 := evol_neg_mul' A' τ
    simp only [hΦ]
    calc evol A (-τ) * evol (A + B) τ - evol A' (-τ) * evol (A' + B) τ
        = (evol A' (-τ) * evol A' τ) * (evol A (-τ) * evol (A + B) τ) -
            evol A' (-τ) * evol (A' + B) τ := by rw [v2, one_mul]
      _ = evol A' (-τ) * ((evol (A' + B) τ * evol (A' + B) (-τ)) * evol A' τ) *
            (evol A (-τ) * evol (A + B) τ) - evol A' (-τ) * evol (A' + B) τ := by
            rw [v1, one_mul]
      _ = _ := by simp only [mul_sub, mul_one, mul_assoc]
  rw [hfactor, norm_evol_mul _ hA', norm_evol_mul _ hA'B]
  refine hmain.trans (le_of_eq ?_)
  simp only [hBnd]
  have hi1 : IntervalIntegrable (fun s : ℝ => τ * f s) MeasureTheory.volume 0 τ :=
    (continuous_const.mul hfc).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s : ℝ => s * f s) MeasureTheory.volume 0 τ :=
    hgc.intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
  apply intervalIntegral.integral_congr
  intro s _
  simp only
  ring

/-! ### Chain-specific facts -/

lemma Hsum_split {n : ℕ} (h : ℕ → TwoQubit) (a b c : ℕ) (hab : a ≤ b + 1) (hbc : b ≤ c) :
    Hsum n h a c = Hsum n h a b + Hsum n h (b + 1) c := by
  unfold Hsum
  rw [← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Icc] at hx hx'
    omega

lemma Hsum_single {n : ℕ} (h : ℕ → TwoQubit) (j : ℕ) : Hsum n h j j = term n h j := by
  unfold Hsum
  rw [Finset.Icc_self, Finset.sum_singleton]

lemma commute_term_Hsum {n : ℕ} (h : ℕ → TwoQubit) (j a b : ℕ) (hj : j + 2 ≤ a) :
    Commute (term n h j) (Hsum n h a b) := by
  unfold Hsum
  apply Commute.sum_right
  intro i hi
  simp only [Finset.mem_Icc] at hi
  exact term_comm n h j i (by omega)

lemma commute_evol_of {n : ℕ} (Y X : Op n) (hX : Commute Y X) (t : ℝ) : Commute Y (evol X t) := by
  unfold evol
  exact (hX.smul_right _).exp_right

lemma commute_Hsum_conj {n : ℕ} (h : ℕ → TwoQubit) (a b c d j : ℕ) (hj : j + 2 ≤ a) (hj' : j + 2 ≤ c)
    (s : ℝ) : Commute (term n h j) (evol (Hsum n h a b) (-s) * Hsum n h c d * evol (Hsum n h a b) s) := by
  apply Commute.mul_right
  · apply Commute.mul_right
    · exact commute_evol_of _ _ (commute_term_Hsum h j a b hj) _
    · exact commute_term_Hsum h j c d hj'
  · exact commute_evol_of _ _ (commute_term_Hsum h j a b hj) _

end E63Aux

open E63Aux in
/-- Eq. (63) (arXiv:2610.03672v1, p. 12), the grouped evolution-tail bound. -/
theorem main63 (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h)
    (q L k : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) (hLk : L + 1 ≤ k) (hkn : k ≤ n) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    ‖star (U n h (k - q) τ) * U n h k τ -
        evol (Hsum n h (k - L + 1) (k - q)) (-τ) * evol (Hsum n h (k - L + 1) k) τ‖ ≤
      ∫ s in (0 : ℝ)..τ, (τ - s) *
        ‖OrderTrotter.comm (term n h (k - L))
          (evol (Hsum n h (k - L + 1) (k - q)) (-s) * Hsum n h (k - q + 1) k *
            evol (Hsum n h (k - L + 1) (k - q)) s)‖ := by
  have hsplit1 : Hsum n h 1 k = Hsum n h 1 (k - q) + Hsum n h (k - q + 1) k :=
    Hsum_split h 1 (k - q) k (by omega) (by omega)
  have hsplit2 : Hsum n h (k - L + 1) k = Hsum n h (k - L + 1) (k - q) + Hsum n h (k - q + 1) k :=
    Hsum_split h (k - L + 1) (k - q) k (by omega) (by omega)
  have hsplit3 : Hsum n h 1 (k - q) = Hsum n h 1 (k - L) + Hsum n h (k - L + 1) (k - q) :=
    Hsum_split h 1 (k - L) (k - q) (by omega) (by omega)
  have hsplit4 : Hsum n h 1 (k - L) = Hsum n h 1 (k - L - 1) + term n h (k - L) := by
    rw [Hsum_split h 1 (k - L - 1) (k - L) (by omega) (by omega),
      show k - L - 1 + 1 = k - L by omega, Hsum_single]
  have hsa : ∀ a b, star (Hsum n h a b) = Hsum n h a b := fun a b => Hsum_star n h hh a b
  have hU : star (U n h (k - q) τ) * U n h k τ =
      evol (Hsum n h 1 (k - q)) (-τ) * evol (Hsum n h 1 (k - q) + Hsum n h (k - q + 1) k) τ := by
    unfold U
    rw [star_evol _ (hsa 1 (k - q)), hsplit1]
  rw [hU, hsplit2]
  have hAB : star (Hsum n h 1 (k - q) + Hsum n h (k - q + 1) k) =
      Hsum n h 1 (k - q) + Hsum n h (k - q + 1) k := by
    rw [← hsplit1]; exact hsa 1 k
  have hA'B : star (Hsum n h (k - L + 1) (k - q) + Hsum n h (k - q + 1) k) =
      Hsum n h (k - L + 1) (k - q) + Hsum n h (k - q + 1) k := by
    rw [← hsplit2]; exact hsa (k - L + 1) k
  refine (step1 (Hsum n h 1 (k - q)) (Hsum n h (k - L + 1) (k - q)) (Hsum n h (k - q + 1) k)
    (hsa _ _) (hsa _ _) hAB hA'B τ hτ).trans (le_of_eq ?_)
  apply intervalIntegral.integral_congr
  intro s _
  simp only
  congr 2
  rw [hsplit3, add_sub_cancel_right, hsplit4]
  have hc : OrderTrotter.comm (Hsum n h 1 (k - L - 1))
      (evol (Hsum n h (k - L + 1) (k - q)) (-s) * Hsum n h (k - q + 1) k *
        evol (Hsum n h (k - L + 1) (k - q)) s) = 0 := by
    have hcomm : Commute (Hsum n h 1 (k - L - 1))
        (evol (Hsum n h (k - L + 1) (k - q)) (-s) * Hsum n h (k - q + 1) k *
          evol (Hsum n h (k - L + 1) (k - q)) s) := by
      unfold Hsum
      apply Commute.sum_left
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have := commute_Hsum_conj (n := n) h (k - L + 1) (k - q) (k - q + 1) k j (by omega) (by omega) s
      unfold Hsum at this
      exact this
    unfold OrderTrotter.comm
    rw [hcomm.eq, sub_self]
  unfold OrderTrotter.comm at hc ⊢
  rw [add_mul, mul_add]
  rw [show Hsum n h 1 (k - L - 1) * (evol (Hsum n h (k - L + 1) (k - q)) (-s) *
      Hsum n h (k - q + 1) k * evol (Hsum n h (k - L + 1) (k - q)) s) =
      (evol (Hsum n h (k - L + 1) (k - q)) (-s) * Hsum n h (k - q + 1) k *
        evol (Hsum n h (k - L + 1) (k - q)) s) * Hsum n h 1 (k - L - 1) from
      (sub_eq_zero.mp hc)]
  abel

open E63Aux in
/-- Eq. (47) (arXiv:2610.03672v1, p. 10): the case `q = 1` of Eq. (63). -/
theorem solution (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (L k : ℕ)
    (hL : 1 ≤ L) (hLk : L + 1 ≤ k) (hkn : k ≤ n) (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖star (U n h (k - 1) τ) * U n h k τ -
        evol (Hsum n h (k - L + 1) (k - 1)) (-τ) * evol (Hsum n h (k - L + 1) k) τ‖ ≤
      ∫ s in (0 : ℝ)..τ, (τ - s) *
        ‖OrderTrotter.comm (term n h (k - L))
          (evol (Hsum n h (k - L + 1) (k - 1)) (-s) * term n h k *
            evol (Hsum n h (k - L + 1) (k - 1)) s)‖ := by
  have := main63 n h hh 1 L k le_rfl hL hLk hkn τ hτ
  rw [show k - 1 + 1 = k by omega, Hsum_single] at this
  exact this
