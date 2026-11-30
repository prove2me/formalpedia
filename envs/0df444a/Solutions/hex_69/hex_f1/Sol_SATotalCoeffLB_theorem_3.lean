-- Prove2me | solution 1 for SATotalCoeffLB.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:50:27.928487+00:00
-- url     : https://prove2.me/submissions/690b8acb-8277-4563-a26d-80e0a8245e2c

import Theorems.hex_cc.hex_5e.Thm_SATotalCoeffLB_lemma_15
import Theorems.hex_7d.hex_b2.Thm_SATotalCoeffLB_section_9_1_graph
import Theorems.hex_88.hex_c6.Thm_SATotalCoeffLB_section_9_1_choice_of_s
import Theorems.hex_55.hex_3e.Thm_SATotalCoeffLB_section_9_1_unsat
import Theorems.hex_62.hex_84.Thm_SATotalCoeffLB_lemma_19
import Theorems.hex_14.hex_f8.Thm_SATotalCoeffLB_theorem_3_functional_bound
import Theorems.hex_2e.hex_7b.Thm_SATotalCoeffLB_section_9_squares_nonneg_juntas

open SATotalCoeffLB

namespace T3Aux

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_cases x with h | h <;> subst h <;> decide

lemma var_cases {V : Type*} (v : V) (x : V → ZMod 2) : var v x = 1 ∨ var v x = -1 := by
  unfold var
  rcases zmod2_cases (x v) with h | h <;> simp [h, zmod2_val_one]

/-- flipping bit `v` -/
def flipAt {V : Type*} [DecidableEq V] (v : V) (x : V → ZMod 2) : V → ZMod 2 :=
  Function.update x v (x v + 1)

lemma flipAt_invol {V : Type*} [DecidableEq V] (v : V) : Function.Involutive (flipAt v) := by
  intro x
  funext w
  unfold flipAt
  by_cases h : w = v
  · subst h
    simp only [Function.update_self]
    have : x w + 1 + 1 = x w := by
      rw [add_assoc]; rw [show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
    exact this
  · simp [Function.update_of_ne h]

lemma var_flipAt_self {V : Type*} [DecidableEq V] (v : V) (x : V → ZMod 2) :
    var v (flipAt v x) = - var v x := by
  unfold var flipAt
  simp only [Function.update_self]
  rcases zmod2_cases (x v) with h | h
  · rw [h]; simp [zmod2_val_one]
  · rw [h]; rw [show (1 : ZMod 2) + 1 = 0 from rfl]; simp [zmod2_val_one]

lemma var_flipAt_ne {V : Type*} [DecidableEq V] (v w : V) (hw : w ≠ v) (x : V → ZMod 2) :
    var w (flipAt v x) = var w x := by
  unfold var flipAt
  rw [Function.update_of_ne hw]

lemma sum_eq_half {V : Type*} [Fintype V] [DecidableEq V] (v : V) (f : CubeFn V)
    (hf : ∀ x, f (flipAt v x) = 1 - f x) :
    ∑ x, f x = (2 : ℝ) ^ Fintype.card V / 2 := by
  have h1 : ∑ x, f x = ∑ x, f (flipAt v x) :=
    (Equiv.sum_comp (flipAt_invol v).toPerm f).symm
  have hc : (Fintype.card (V → ZMod 2) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_fun, ZMod.card]; push_cast; ring
  have h2 : ∑ x, f (flipAt v x) = (Fintype.card (V → ZMod 2) : ℝ) - ∑ x, f x := by
    simp_rw [hf]
    rw [Finset.sum_sub_distrib]
    simp
  rw [hc] at h2
  linarith

lemma abs_monomial {V : Type*} (U : Finset V) (x : V → ZMod 2) : |monomial U x| = 1 := by
  unfold monomial
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro v _
  rcases var_cases v x with h | h <;> simp [h]

lemma coeff_abs_le_half {V : Type*} [Fintype V] [DecidableEq V] (v : V) (f : CubeFn V)
    (hf : ∀ x, f (flipAt v x) = 1 - f x) (hnn : ∀ x, 0 ≤ f x) (U : Finset V) :
    |coeff f U| ≤ 1 / 2 := by
  unfold coeff
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.2 hpos)]
  have hle : |∑ x, f x * monomial U x| ≤ ∑ x, f x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro x _
    rw [abs_mul, abs_monomial, mul_one, abs_of_nonneg (hnn x)]
  rw [sum_eq_half v f hf] at hle
  calc ((2 : ℝ) ^ Fintype.card V)⁻¹ * |∑ x, f x * monomial U x|
      ≤ ((2 : ℝ) ^ Fintype.card V)⁻¹ * ((2 : ℝ) ^ Fintype.card V / 2) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hpos.le)
    _ = 1 / 2 := by field_simp

lemma dep_mono {V : Type*} {k J : ℕ} (f : CubeFn V) (hkJ : k ≤ J) (h : DependsOnAtMost k f) :
    DependsOnAtMost J f := by
  obtain ⟨S, hS, hf⟩ := h
  exact ⟨S, hS.trans hkJ, hf⟩

lemma omega_cases {V : Type*} (u w : V) (x : V → ZMod 2) :
    omegaAND u w x = 1 ∨ omegaAND u w x = -1 := by
  unfold omegaAND
  rcases var_cases u x with h1 | h1 <;> rcases var_cases w x with h2 | h2 <;>
    · rw [h1, h2]; norm_num

lemma andCheck_props {n : ℕ} (t : ℕ) (e : Pair n) :
    DependsOnAtMost 3 (andCheck t e) ∧
      ∀ U : Finset (Var n t), |coeff (andCheck t e) U| ≤ 1 / 2 := by
  constructor
  · refine ⟨{Sum.inl e.1.1, Sum.inl e.1.2, Sum.inr (Sum.inl e)}, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (Sum.inl e.1.2 : Var n t) {Sum.inr (Sum.inl e)}
        simp only [Finset.card_singleton] at this ⊢
        omega)
    · intro x y hxy
      have h1 := hxy (Sum.inl e.1.1) (by simp)
      have h2 := hxy (Sum.inl e.1.2) (by simp)
      have h3 := hxy (Sum.inr (Sum.inl e)) (by simp)
      unfold andCheck omegaAND var
      rw [h1, h2, h3]
  · intro U
    apply coeff_abs_le_half (Sum.inr (Sum.inl e))
    · intro x
      unfold andCheck omegaAND
      rw [var_flipAt_self, var_flipAt_ne _ _ (by simp), var_flipAt_ne _ _ (by simp)]
      ring
    · intro x
      unfold andCheck
      rcases var_cases (Sum.inr (Sum.inl e) : Var n t) x with h | h <;>
        rcases omega_cases (Sum.inl e.1.1 : Var n t) (Sum.inl e.1.2) x with h' | h' <;>
        · rw [h, h']; norm_num

lemma prod_var_cases {V : Type*} (S : Finset V) (x : V → ZMod 2) :
    (∏ v ∈ S, var v x) = 1 ∨ (∏ v ∈ S, var v x) = -1 := by
  have h := abs_monomial S x
  unfold monomial at h
  rcases abs_eq (zero_le_one) |>.1 h with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma parityCheck_props {n t : ℕ} (S : Finset (Fin t)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (e : Pair n) (J : ℕ) (hJ : S.card + 1 ≤ J) :
    DependsOnAtMost J (parityCheck S σ e) ∧
      ∀ U : Finset (Var n t), |coeff (parityCheck S σ e) U| ≤ 1 / 2 := by
  constructor
  · refine ⟨insert (Sum.inr (Sum.inl e)) (S.map ⟨fun ℓ => (Sum.inr (Sum.inr ℓ) : Var n t),
        fun a b h => by simpa using h⟩), ?_, ?_⟩
    · refine (Finset.card_insert_le _ _).trans ?_
      rw [Finset.card_map]; exact hJ
    · intro x y hxy
      unfold parityCheck var
      rw [hxy (Sum.inr (Sum.inl e)) (by simp)]
      congr 3
      apply Finset.prod_congr rfl
      intro ℓ hℓ
      rw [hxy (Sum.inr (Sum.inr ℓ)) (by simp; exact ⟨ℓ, hℓ, rfl⟩)]
  · intro U
    apply coeff_abs_le_half (Sum.inr (Sum.inl e))
    · intro x
      unfold parityCheck
      rw [var_flipAt_self]
      have : (∏ ℓ ∈ S, var (Sum.inr (Sum.inr ℓ) : Var n t) (flipAt (Sum.inr (Sum.inl e)) x)) =
          ∏ ℓ ∈ S, var (Sum.inr (Sum.inr ℓ) : Var n t) x := by
        apply Finset.prod_congr rfl
        intro ℓ _
        exact var_flipAt_ne _ _ (by simp) x
      rw [this]; ring
    · intro x
      unfold parityCheck
      have hP : (∏ ℓ ∈ S, var (Sum.inr (Sum.inr ℓ) : Var n t) x) = 1 ∨
          (∏ ℓ ∈ S, var (Sum.inr (Sum.inr ℓ) : Var n t) x) = -1 := by
        have := prod_var_cases (S.map ⟨fun ℓ => (Sum.inr (Sum.inr ℓ) : Var n t),
          fun a b h => by simpa using h⟩) x
        rwa [Finset.prod_map] at this
      rcases var_cases (Sum.inr (Sum.inl e) : Var n t) x with h | h <;>
        rcases hP with h' | h' <;> rcases hσ with h'' | h'' <;>
        · rw [h, h', h'']; norm_num

/-! Transport along `E ≃ Fin m`. -/

lemma hammingNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (σ : α ≃ β)
    (z : β → ZMod 2) : hammingNorm (z ∘ σ) = hammingNorm z := by
  unfold hammingNorm
  apply Finset.card_bij (fun a _ => σ a)
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact σ.injective h
  · intro b hb; exact ⟨σ.symm b, by simpa using hb, by simp⟩

lemma mulVec_transport {t m : ℕ} {E : Type*} [Fintype E] (σ : E ≃ Fin m)
    (H : Matrix (Fin t) (Fin m) (ZMod 2)) (z : E → ZMod 2) :
    (Matrix.of fun i e => H i (σ e)).mulVec z = H.mulVec (z ∘ σ.symm) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  rw [← Equiv.sum_comp σ (fun j => H i j * z (σ.symm j))]
  simp

lemma finrank_ker_transport {t m : ℕ} {E : Type*} [Fintype E] (σ : E ≃ Fin m)
    (H : Matrix (Fin t) (Fin m) (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.of fun i e => H i (σ e)).mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) := by
  let φ : (E → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm
  have hφ : ∀ z, φ z = z ∘ σ.symm := fun z => rfl
  have : (LinearMap.ker (Matrix.of fun i e => H i (σ e)).mulVecLin).map φ.toLinearMap =
      LinearMap.ker H.mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hφ, ← mulVec_transport]; exact hz
    · intro hy
      refine ⟨y ∘ σ, ?_, ?_⟩
      · rw [mulVec_transport]; simpa [Function.comp_def] using hy
      · rw [hφ]; funext j; simp
  rw [← this, LinearEquiv.finrank_map_eq]

end T3Aux

open T3Aux

theorem solution :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∃ J K : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ t : ℕ, t ≤ K * n ∧
      ∃ (E : Finset (Pair n)) (S : Pair n → Finset (Fin t)) (σ : Pair n → ℝ),
        E.card ≤ K * n ∧ (∀ e ∈ E, (S e).card ≤ J - 1) ∧ (∀ e ∈ E, σ e = 1 ∨ σ e = -1) ∧
        -- item 1
        (¬ ∃ x : Var n t → ZMod 2,
          (∀ e : Pair n, andCheck t e x = 0) ∧ ∀ e ∈ E, parityCheck (S e) (σ e) e x = 0) ∧
        (∀ e : Pair n, DependsOnAtMost J (andCheck t e) ∧
          ∀ U : Finset (Var n t), |coeff (andCheck t e) U| ≤ 1 / 2) ∧
        (∀ e ∈ E, DependsOnAtMost J (parityCheck (S e) (σ e) e) ∧
          ∀ U : Finset (Var n t), |coeff (parityCheck (S e) (σ e) e) U| ≤ 1 / 2) ∧
        -- item 2
        ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c * n →
          ∀ (r : ℕ) (h : Fin r → CubeFn (Var n t)) (C D : Pair n → CubeFn (Var n t)),
            (∀ j, DependsOnAtMost k (h j)) →
            (-1 : CubeFn (Var n t)) = ∑ j, h j ^ 2 + ∑ e, C e * andCheck t e +
              ∑ e ∈ E, D e * parityCheck (S e) (σ e) e →
            (2 : ℝ) ^ (a * n) ≤ ∑ e, coeffNorm (C e) := by
  obtain ⟨δ, hδ, A, B, hA, hB, w, hw, hfam⟩ := lemma_15
  obtain ⟨M₀, hgraph⟩ := section_9_1_graph
  set τ : ℝ := δ / 128 with hτdef
  have hτ : 0 < τ := by positivity
  have hτδ : τ < δ / 64 := by rw [hτdef]; linarith
  have hA0 : 0 < A := by linarith
  refine ⟨τ / 4, min (δ / (6 * A)) (τ / (4 * (A + 1))), by positivity,
    lt_min (by positivity) (by positivity), w + 3, ⌈4 * B⌉₊ + 4, ?_⟩
  intro N
  obtain ⟨m, hmM, t, H, htB, hcol, hdim, hdist, h26⟩ :=
    hfam (M₀ + 4 * N + 10 + 4 * ⌈4 / τ⌉₊)
  set n : ℕ := (m + 3) / 4 with hndef
  obtain ⟨E, hEcard, hdeg⟩ := hgraph m (by omega)
  have hnN : N ≤ n := by omega
  have hm4 : m ≤ 4 * n := by omega
  have h2n : 2 * n ≤ E.card := by omega
  have hnτ : (⌈4 / τ⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈4 / τ⌉₊ ≤ n by omega)
  have hτn : 4 ≤ τ * n := by
    have := Nat.le_ceil (4 / τ)
    have h4 : 4 / τ ≤ n := this.trans hnτ
    rwa [div_le_iff₀ hτ, mul_comm] at h4
  -- transport
  let σE : (↥E) ≃ Fin m := E.equivFin.trans (finCongr hEcard)
  let H' : Matrix (Fin t) (↥E) (ZMod 2) := Matrix.of fun i e => H i (σE e)
  have hH' : ∀ z, H'.mulVec z = H.mulVec (z ∘ σE.symm) := fun z => mulVec_transport σE H z
  have hfin : Module.finrank (ZMod 2) (LinearMap.ker H'.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) := finrank_ker_transport σE H
  have hdimn : n < Module.finrank (ZMod 2) (LinearMap.ker H'.mulVecLin) := by
    rw [hfin]
    have hm10 : (10 : ℝ) ≤ m := by exact_mod_cast (show 10 ≤ m by omega)
    have hn' : (n : ℝ) * 4 ≤ m + 3 := by exact_mod_cast (show n * 4 ≤ m + 3 by omega)
    have : (n : ℝ) < Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) := by linarith
    exact_mod_cast this
  obtain ⟨s, hs, hno⟩ := section_9_1_choice_of_s n E (LinearMap.ker H'.mulVecLin) hdimn
  have h27 : ¬ ∃ xb : Fin n → ZMod 2, ∀ z : (↥E) → ZMod 2, H'.mulVec z = 0 →
      (-1 : ℝ) ^ ((formOf E z).eval xb).val = signProd s z := by
    rintro ⟨xb, hxb⟩
    exact hno ⟨xb, fun z hz => hxb z (by simpa [Matrix.mulVecLin_apply] using hz)⟩
  have hunsat := section_9_1_unsat n t E H' s hs h27
  have hdist' : ∀ z : (↥E) → ZMod 2, H'.mulVec z = 0 → z ≠ 0 →
      δ * E.card ≤ (hammingNorm z : ℝ) := by
    intro z hz hz0
    have h1 := hdist (z ∘ σE.symm) (by rw [← hH']; exact hz) (by
      intro h0; apply hz0; funext e; have := congrFun h0 (σE e); simpa using this)
    rw [hammingNorm_comp_equiv] at h1
    rw [hEcard]; exact h1
  have h26' : ∀ z : (↥E) → ZMod 2, ∃ c : (↥E) → ZMod 2, H'.mulVec c = 0 ∧
      (hammingNorm (z + c) : ℝ) ≤ A * (hammingNorm (H'.mulVec z) : ℝ) := by
    intro z
    obtain ⟨c0, hc0, hle⟩ := h26 (z ∘ σE.symm)
    refine ⟨c0 ∘ σE, ?_, ?_⟩
    · rw [hH']; convert hc0 using 2; funext j; simp
    · rw [hH', ← hammingNorm_comp_equiv σE.symm (z + c0 ∘ σE)]
      convert hle using 3
      funext j; simp
  obtain ⟨Lt, hL1, hLq, hLp, hLpos⟩ :=
    lemma_19 n t E H' s hs δ A τ hA hτ hτδ hdeg h2n hdist' h26'
  -- the data of theorem 3
  let S : Pair n → Finset (Fin t) := fun e =>
    if h : e ∈ E then Finset.univ.filter fun ℓ => H' ℓ ⟨e, h⟩ = 1 else ∅
  let σ : Pair n → ℝ := fun e => if h : e ∈ E then s ⟨e, h⟩ else 1
  have hPC : ∀ e : ↥E, parityCheck (S e) (σ e) e = parityCheckH H' s e := by
    intro e
    simp only [S, σ, dif_pos e.2, parityCheckH, Subtype.coe_eta]
  have hScard : ∀ e ∈ E, (S e).card ≤ w := by
    intro e he
    simp only [S, dif_pos he]
    have := hcol (σE ⟨e, he⟩)
    unfold hammingNorm at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    apply Finset.filter_congr
    intro ℓ _
    simp only [H', Matrix.of_apply]
    exact (zmod2_ne_zero_iff _).symm
  refine ⟨n, hnN, t, ?_, E, S, σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- t ≤ K n
    have h1 : (t : ℝ) ≤ B * m := htB
    have h2 : (m : ℝ) ≤ 4 * n := by exact_mod_cast hm4
    have h3 : 4 * B ≤ (⌈4 * B⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : (t : ℝ) ≤ ((⌈4 * B⌉₊ + 4 : ℕ) : ℝ) * n := by
      push_cast
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    exact_mod_cast h4
  · rw [hEcard]; nlinarith
  · intro e he; have := hScard e he; omega
  · intro e he; simp only [σ, dif_pos he]; exact hs _
  · rintro ⟨x, hand, hpar⟩
    exact hunsat ⟨x, hand, fun e => by rw [← hPC]; exact hpar e.1 e.2⟩
  · intro e
    obtain ⟨h1, h2⟩ := andCheck_props t e
    exact ⟨dep_mono _ (by omega) h1, h2⟩
  · intro e he
    have hσe : σ e = 1 ∨ σ e = -1 := by simp only [σ, dif_pos he]; exact hs _
    exact parityCheck_props (S e) (σ e) hσe e (w + 3) (by have := hScard e he; omega)
  · intro k hk1 hkc r h C D hh hid
    have hpos : ∀ g : CubeFn (Var n t), DependsOnAtMost k g → (∀ x, 0 ≤ g x) → 0 ≤ Lt g :=
      fun g hg hg0 => hLpos k hkc g hg hg0
    have hsq : ∀ j, DependsOnAtMost k (h j ^ 2) ∧ ∀ x, 0 ≤ (h j ^ 2) x := fun j =>
      (section_9_squares_nonneg_juntas k (h j ^ 2)).1 ⟨h j, hh j, rfl⟩
    have hid' : (-1 : CubeFn (Var n t)) = ∑ j, h j ^ 2 + ∑ e, C e * andCheck t e +
        ∑ e : ↥E, D e * parityCheckH H' s e := by
      rw [hid]
      congr 1
      rw [← Finset.sum_coe_sort E]
      apply Finset.sum_congr rfl
      intro e _
      rw [hPC]
    have hε : (0 : ℝ) < 3 * (2 : ℝ) ^ (-(τ * n / 2)) := by positivity
    have hbound := theorem_3_functional_bound n t E H' s (3 * (2 : ℝ) ^ (-(τ * n / 2))) hε k
      Lt hL1 hLq hLp hpos r (fun j => h j ^ 2) C (fun e => D e) hsq hid'
    refine le_trans ?_ hbound
    -- 2^{τ n/4} ≤ 2 / (3 * 2^{-τ n/2})
    have hx : (2 : ℝ) ≤ (2 : ℝ) ^ (τ * n / 4) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by simp
        _ ≤ (2 : ℝ) ^ (τ * n / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsplit : (2 : ℝ) ^ (τ * n / 2) = (2 : ℝ) ^ (τ * n / 4) * (2 : ℝ) ^ (τ * n / 4) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have hneg : (2 : ℝ) ^ (-(τ * n / 2)) = ((2 : ℝ) ^ (τ * n / 2))⁻¹ := by
      rw [Real.rpow_neg (by norm_num)]
    have hP : 0 < (2 : ℝ) ^ (τ * n / 4) := by positivity
    rw [hneg, hsplit, show τ / 4 * (n : ℝ) = τ * n / 4 by ring]
    rw [le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (τ * n / 4) * (3 * ((2 : ℝ) ^ (τ * n / 4) * (2 : ℝ) ^ (τ * n / 4))⁻¹) =
        3 * ((2 : ℝ) ^ (τ * n / 4))⁻¹ := by field_simp
    rw [this]
    rw [show (3 : ℝ) * ((2 : ℝ) ^ (τ * n / 4))⁻¹ = 3 / (2 : ℝ) ^ (τ * n / 4) by ring]
    rw [div_le_iff₀ hP]
    linarith
