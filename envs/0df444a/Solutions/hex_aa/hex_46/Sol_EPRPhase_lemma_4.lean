-- Prove2me | solution 1 for EPRPhase.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:07:53.765486+00:00
-- url     : https://prove2.me/submissions/8e2b4697-254b-46b4-a3fc-c5e165e089a2

import Mathlib
import Definitions.hex_05.hex_f3.Def_SingleInteraction_energy
import Definitions.hex_7f.hex_fa.Def_SingleInteraction_Supplement_Linalg
import Definitions.hex_0f.hex_b0.Def_EPRPhase_Pauli
import Definitions.hex_38.hex_b2.Def_EPRPhase_Gadget

open Matrix SingleInteraction SingleInteraction.Supplement

open EPRPhase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-! ## Parity in `ZMod 2` -/

private def pz {n : ℕ} (z : Fin n → Fin 2) : ZMod 2 := ∑ i, (((z i : Fin 2) : ℕ) : ZMod 2)

private lemma bit_flip (x : Fin 2) :
    ((((1 - x : Fin 2)) : ℕ) : ZMod 2) = 1 + (((x : Fin 2) : ℕ) : ZMod 2) := by
  fin_cases x <;> decide

private lemma even_iff_pz {n : ℕ} (z : Fin n → Fin 2) : EvenParity z ↔ pz z = 0 := by
  unfold EvenParity pz
  have hcard : ((Finset.univ.filter fun i => z i = 1).card : ZMod 2) =
      ∑ i, (((z i : Fin 2) : ℕ) : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ x : Fin 2, ((if x = 1 then 1 else 0 : ℕ) : ZMod 2) = (((x : Fin 2) : ℕ) : ZMod 2) := by
      intro x; fin_cases x <;> decide
    exact this (z i)
  rw [← hcard, ZMod.natCast_eq_zero_iff_even, Nat.even_iff]

/-- Flip bit `u`. -/
private def flip1 {n : ℕ} (u : Fin n) (z : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i = u then 1 - z i else z i

private lemma pz_flip1 {n : ℕ} (u : Fin n) (z : Fin n → Fin 2) : pz (flip1 u z) = pz z + 1 := by
  unfold pz flip1
  have : ∀ i, (((if i = u then 1 - z i else z i : Fin 2) : ℕ) : ZMod 2) =
      (((z i : Fin 2) : ℕ) : ZMod 2) + (if i = u then 1 else 0) := by
    intro i
    by_cases h : i = u
    · rw [if_pos h, if_pos h, bit_flip]; ring
    · rw [if_neg h, if_neg h, add_zero]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma odd_cast {n : ℕ} (hn : Odd n) : ((n : ℕ) : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

private lemma pz_flipAll {n : ℕ} (hn : Odd n) (z : Fin n → Fin 2) : pz (flipAll z) = pz z + 1 := by
  unfold pz flipAll
  simp only [bit_flip, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, odd_cast hn]
  ring

private lemma flipAllBut_eq {n : ℕ} (u : Fin n) (z : Fin n → Fin 2) :
    flipAllBut u z = flipAll (flip1 u z) := by
  funext i
  unfold flipAllBut flipAll flip1
  by_cases h : i = u
  · rw [if_pos h, if_pos h, sub_sub_cancel]
  · rw [if_neg h, if_neg h]

private lemma flip1_flipAll {n : ℕ} (u : Fin n) (z : Fin n → Fin 2) :
    flip1 u (flipAll z) = flipAllBut u z := by
  funext i
  unfold flipAllBut flipAll flip1
  by_cases h : i = u
  · rw [if_pos h, if_pos h, sub_sub_cancel]
  · rw [if_neg h, if_neg h]

private lemma pz_flipAllBut {n : ℕ} (hn : Odd n) (u : Fin n) (z : Fin n → Fin 2) :
    pz (flipAllBut u z) = pz z := by
  rw [flipAllBut_eq, pz_flipAll hn, pz_flip1, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl,
    add_zero]

private lemma flipAll_flipAll {n : ℕ} (z : Fin n → Fin 2) : flipAll (flipAll z) = z := by
  funext i; unfold flipAll; rw [sub_sub_cancel]

private lemma flip1_flip1 {n : ℕ} (u : Fin n) (z : Fin n → Fin 2) : flip1 u (flip1 u z) = z := by
  funext i; unfold flip1
  by_cases h : i = u
  · rw [if_pos h, if_pos h, sub_sub_cancel]
  · rw [if_neg h, if_neg h]

/-- The involution `z ↦ z̄` as an equivalence. -/
private def flipEquiv (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
  ⟨flipAll, flipAll, flipAll_flipAll, flipAll_flipAll⟩

/-! ## Matrix entries of the placed operators -/

private lemma bitOf_val {n : ℕ} (s : Fin n → Fin 2) (u : Fin n) : bitOf s u.val = s u := by
  simp [bitOf, u.isLt]

private lemma onQubit_apply {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin n)
    (s t : Fin n → Fin 2) :
    onQubit A u s t = if (∀ i, i ≠ u → s i = t i) then A (s u) (t u) else 0 := by
  unfold onQubit placeOp oneQubit
  simp only [bitOf_val]
  congr 1
  apply propext
  constructor
  · intro h i hi
    exact h i (fun _ => fun h' => hi (Fin.ext h'.symm))
  · intro h i hi
    exact h i (fun h' => hi 0 (by rw [h']))

private lemma onPair_apply {n : ℕ} (K : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (u v : Fin n)
    (s t : Fin n → Fin 2) :
    onPair K u v s t = if (∀ i, i ≠ u → i ≠ v → s i = t i) then K ![s u, s v] ![t u, t v] else 0 := by
  unfold onPair placeOp
  have e1 : (fun j => bitOf s (![u.val, v.val] j)) = ![s u, s v] := by
    funext j; fin_cases j <;> simp [bitOf_val]
  have e2 : (fun j => bitOf t (![u.val, v.val] j)) = ![t u, t v] := by
    funext j; fin_cases j <;> simp [bitOf_val]
  rw [e1, e2]
  congr 1
  apply propext
  constructor
  · intro h i hiu hiv
    apply h i
    intro j
    fin_cases j
    · exact fun h' => hiu (Fin.ext h'.symm)
    · exact fun h' => hiv (Fin.ext h'.symm)
  · intro h i hi
    apply h i
    · intro h'; exact hi 0 (by simp [h'])
    · intro h'; exact hi 1 (by simp [h'])

private lemma fin2_ne (x y : Fin 2) (h : x ≠ y) : y = 1 - x := by
  fin_cases x <;> fin_cases y <;> simp_all <;> decide

private lemma pauliTerm_zero (a b c : ℝ) (x0 x1 y0 y1 : Fin 2) (h : ¬ (x0 = y0 ↔ x1 = y1)) :
    pauliTerm a b c ![x0, x1] ![y0, y1] = 0 := by
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
    simp_all [pauliTerm, pp, pX, pY, pZ]

private lemma pauliTerm_flip (a b c : ℝ) (x0 x1 y0 y1 : Fin 2) :
    pauliTerm a b c ![1 - x0, 1 - x1] ![1 - y0, 1 - y1] = pauliTerm a b c ![x0, x1] ![y0, y1] := by
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
    simp [pauliTerm, pp, pX, pY, pZ] <;> ring

private lemma graphHam_apply {n : ℕ} (K : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)
    (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) (s t : Fin n → Fin 2) :
    graphHam K E w s t = ∑ e ∈ E, ((w e : ℝ) : ℂ) * onPair K e.1 e.2 s t := by
  unfold graphHam
  rw [Matrix.sum_apply]
  rfl

/-- The gadget Hamiltonian preserves parity. -/
private lemma H_parity {n : ℕ} (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ)
    (hE : ∀ e ∈ E, e.1 < e.2) (a b c : ℝ) (s t : Fin n → Fin 2) (hst : pz s ≠ pz t) :
    graphHam (pauliTerm a b c) E w s t = 0 := by
  rw [graphHam_apply]
  refine Finset.sum_eq_zero fun e he => ?_
  have huv : e.1 ≠ e.2 := ne_of_lt (hE e he)
  rw [onPair_apply]
  split_ifs with hag
  · by_cases hiff : (s e.1 = t e.1 ↔ s e.2 = t e.2)
    · exfalso
      apply hst
      by_cases h1 : s e.1 = t e.1
      · have h2 := hiff.mp h1
        have : s = t := by
          funext i
          by_cases hi1 : i = e.1
          · rw [hi1]; exact h1
          by_cases hi2 : i = e.2
          · rw [hi2]; exact h2
          exact hag i hi1 hi2
        rw [this]
      · have h2 : ¬ s e.2 = t e.2 := fun h => h1 (hiff.mpr h)
        have : t = flip1 e.2 (flip1 e.1 s) := by
          funext i
          unfold flip1
          by_cases hi2 : i = e.2
          · have hi1 : i ≠ e.1 := by rw [hi2]; exact huv.symm
            rw [if_pos hi2, if_neg hi1, hi2]; exact fin2_ne _ _ h2
          · rw [if_neg hi2]
            by_cases hi1 : i = e.1
            · rw [if_pos hi1, hi1]; exact fin2_ne _ _ h1
            · rw [if_neg hi1]; exact (hag i hi1 hi2).symm
        rw [this, pz_flip1, pz_flip1, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
    · rw [pauliTerm_zero a b c _ _ _ _ hiff, mul_zero]
  · rw [mul_zero]

/-- The gadget Hamiltonian commutes with `Π_i X_i`. -/
private lemma H_flip {n : ℕ} (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ)
    (a b c : ℝ) (s t : Fin n → Fin 2) :
    graphHam (pauliTerm a b c) E w (flipAll s) (flipAll t) = graphHam (pauliTerm a b c) E w s t := by
  rw [graphHam_apply, graphHam_apply]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [onPair_apply, onPair_apply]
  have hc : (∀ i, i ≠ e.1 → i ≠ e.2 → flipAll s i = flipAll t i) ↔
      (∀ i, i ≠ e.1 → i ≠ e.2 → s i = t i) := by
    constructor
    · intro h i h1 h2
      have := h i h1 h2
      unfold flipAll at this
      have := congrArg (fun x : Fin 2 => 1 - x) this
      simpa [sub_sub_cancel] using this
    · intro h i h1 h2
      unfold flipAll
      rw [h i h1 h2]
  by_cases hag : (∀ i, i ≠ e.1 → i ≠ e.2 → s i = t i)
  · rw [if_pos (hc.mpr hag), if_pos hag]
    unfold flipAll
    rw [pauliTerm_flip]
  · rw [if_neg (fun h => hag (hc.mp h)), if_neg hag]

private lemma allX_mulVec {n : ℕ} (v : (Fin n → Fin 2) → ℂ) (s : Fin n → Fin 2) :
    (allX n *ᵥ v) s = v (flipAll s) := by
  simp only [Matrix.mulVec, dotProduct, allX]
  rw [Finset.sum_eq_single (flipAll s)]
  · rw [flipAll_flipAll, if_pos rfl, one_mul]
  · intro t _ ht
    rw [if_neg, zero_mul]
    intro h
    apply ht
    rw [h, flipAll_flipAll]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma H_allX {n : ℕ} (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) (a b c : ℝ)
    (v : (Fin n → Fin 2) → ℂ) :
    graphHam (pauliTerm a b c) E w *ᵥ (allX n *ᵥ v) =
      allX n *ᵥ (graphHam (pauliTerm a b c) E w *ᵥ v) := by
  funext s
  rw [allX_mulVec]
  have hs : ∀ t, ∑ x, allX n t x * v x = v (flipAll t) := by
    intro t; have := allX_mulVec v t; simpa [Matrix.mulVec, dotProduct] using this
  simp only [Matrix.mulVec, dotProduct, hs]
  rw [← Equiv.sum_comp (flipEquiv n)]
  refine Finset.sum_congr rfl fun t _ => ?_
  show graphHam (pauliTerm a b c) E w s (flipAll t) * v (flipAll (flipAll t)) =
    graphHam (pauliTerm a b c) E w (flipAll s) t * v t
  rw [flipAll_flipAll]
  congr 1
  rw [← H_flip E w a b c (flipAll s) t, flipAll_flipAll]

/-! ## Single-qubit Paulis acting on vectors -/

private lemma onQubit_mulVec {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin n)
    (v : (Fin n → Fin 2) → ℂ) (s : Fin n → Fin 2) :
    (onQubit A u *ᵥ v) s = A (s u) (s u) * v s + A (s u) (1 - s u) * v (flip1 u s) := by
  simp only [Matrix.mulVec, dotProduct]
  have hne : s ≠ flip1 u s := by
    intro h
    have := congrFun h u
    unfold flip1 at this
    rw [if_pos rfl] at this
    revert this; generalize s u = x; fin_cases x <;> decide
  rw [Fintype.sum_eq_add s (flip1 u s) hne]
  · rw [onQubit_apply, if_pos (fun _ _ => rfl), onQubit_apply, if_pos]
    · congr 2
      unfold flip1; rw [if_pos rfl]
    · intro i hi; unfold flip1; rw [if_neg hi]
  · rintro t ⟨h1, h2⟩
    rw [onQubit_apply, if_neg, zero_mul]
    intro hag
    by_cases htu : s u = t u
    · apply h1; funext i
      by_cases hi : i = u
      · rw [hi]; exact htu.symm
      · exact (hag i hi).symm
    · apply h2; funext i
      unfold flip1
      by_cases hi : i = u
      · rw [if_pos hi, hi]; exact fin2_ne _ _ htu
      · rw [if_neg hi]; exact (hag i hi).symm

private lemma X_mulVec {n : ℕ} (u : Fin n) (v : (Fin n → Fin 2) → ℂ) (s : Fin n → Fin 2) :
    (onQubit pX u *ᵥ v) s = v (flip1 u s) := by
  rw [onQubit_mulVec]
  generalize hx : s u = x
  fin_cases x <;> simp [pX]

private lemma Y_mulVec {n : ℕ} (u : Fin n) (v : (Fin n → Fin 2) → ℂ) (s : Fin n → Fin 2) :
    (onQubit pY u *ᵥ v) s = (-Complex.I * bitSign s u) * v (flip1 u s) := by
  rw [onQubit_mulVec]
  unfold bitSign
  generalize hx : s u = x
  fin_cases x <;> simp [pY]

private lemma Z_mulVec {n : ℕ} (u : Fin n) (v : (Fin n → Fin 2) → ℂ) (s : Fin n → Fin 2) :
    (onQubit pZ u *ᵥ v) s = bitSign s u * v s := by
  rw [onQubit_mulVec]
  unfold bitSign
  generalize hx : s u = x
  fin_cases x <;> simp [pZ]

/-! ## Energies and the least eigenvalue -/

private lemma energy_toLp {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (f : ι → ℂ) :
    energy A (WithLp.toLp 2 f) = (star f ⬝ᵥ (A *ᵥ f)).re := by
  unfold energy
  rw [show Matrix.toEuclideanLin A (WithLp.toLp 2 f) = WithLp.toLp 2 (A *ᵥ f) from rfl,
    EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

private lemma normsq_toLp {ι : Type} [Fintype ι] (f : ι → ℂ) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ ^ 2 = (star f ⬝ᵥ f).re := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma dot_self_re_nonneg {ι : Type} [Fintype ι] (f : ι → ℂ) : 0 ≤ (star f ⬝ᵥ f).re := by
  rw [← normsq_toLp]; positivity

/-- Cross terms between different parity sectors vanish. -/
private lemma cross_zero {n : ℕ} (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ)
    (hE : ∀ e ∈ E, e.1 < e.2) (a b c : ℝ) (g h : (Fin n → Fin 2) → ℂ) (p q : ZMod 2) (hpq : p ≠ q)
    (hg : ∀ z, pz z ≠ p → g z = 0) (hh : ∀ z, pz z ≠ q → h z = 0) :
    star g ⬝ᵥ (graphHam (pauliTerm a b c) E w *ᵥ h) = 0 := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : pz s = p
  · rw [Finset.sum_eq_zero, mul_zero]
    intro t _
    by_cases ht : pz t = q
    · rw [H_parity E w hE a b c s t (by rw [hs, ht]; exact hpq), zero_mul]
    · rw [hh t ht, mul_zero]
  · rw [hg s hs, star_zero, zero_mul]

private lemma sum_flip {n : ℕ} (F : (Fin n → Fin 2) → ℂ) : ∑ s, F (flipAll s) = ∑ s, F s :=
  Equiv.sum_comp (flipEquiv n) F

private lemma allX_energy {n : ℕ} (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) (a b c : ℝ)
    (g : (Fin n → Fin 2) → ℂ) :
    star (allX n *ᵥ g) ⬝ᵥ (graphHam (pauliTerm a b c) E w *ᵥ (allX n *ᵥ g)) =
      star g ⬝ᵥ (graphHam (pauliTerm a b c) E w *ᵥ g) := by
  rw [H_allX]
  simp only [dotProduct, Pi.star_apply, allX_mulVec]
  exact sum_flip (fun s => star (g s) * (graphHam (pauliTerm a b c) E w *ᵥ g) s)

private lemma allX_dot {n : ℕ} (g : (Fin n → Fin 2) → ℂ) :
    star (allX n *ᵥ g) ⬝ᵥ (allX n *ᵥ g) = star g ⬝ᵥ g := by
  simp only [dotProduct, Pi.star_apply, allX_mulVec]
  exact sum_flip (fun s => star (g s) * g s)

/-- The energy of every unit vector is at least `μ`. -/
private lemma energy_ge {n : ℕ} (hn : Odd n) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ)
    (hE : ∀ e ∈ E, e.1 < e.2) (a b c : ℝ) (μ : ℝ)
    (hmin : ∀ φ : (Fin n → Fin 2) → ℂ, (∀ z, ¬ EvenParity z → φ z = 0) →
      ‖WithLp.toLp 2 φ‖ = 1 → μ ≤ energy (graphHam (pauliTerm a b c) E w) (WithLp.toLp 2 φ))
    (f : (Fin n → Fin 2) → ℂ) :
    μ * (star f ⬝ᵥ f).re ≤ (star f ⬝ᵥ (graphHam (pauliTerm a b c) E w *ᵥ f)).re := by
  set H := graphHam (pauliTerm a b c) E w with hHdef
  -- scaled form of the hypothesis
  have hmin' : ∀ g : (Fin n → Fin 2) → ℂ, (∀ z, pz z ≠ 0 → g z = 0) →
      μ * (star g ⬝ᵥ g).re ≤ (star g ⬝ᵥ (H *ᵥ g)).re := by
    intro g hg
    by_cases hg0 : g = 0
    · subst hg0; simp
    have hpos : 0 < ‖(WithLp.toLp 2 g : EuclideanSpace ℂ (Fin n → Fin 2))‖ := by
      rw [norm_pos_iff]; intro h; apply hg0
      have := congrArg WithLp.ofLp h; simpa using this
    set cn := ‖(WithLp.toLp 2 g : EuclideanSpace ℂ (Fin n → Fin 2))‖ with hcn
    have hφ1 : ‖(WithLp.toLp 2 (((cn⁻¹ : ℝ) : ℂ) • g) : EuclideanSpace ℂ (Fin n → Fin 2))‖ = 1 := by
      rw [WithLp.toLp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hφB : ∀ z, ¬ EvenParity z → (((cn⁻¹ : ℝ) : ℂ) • g) z = 0 := by
      intro z hz
      rw [even_iff_pz] at hz
      simp [hg z hz]
    have h := hmin _ hφB hφ1
    have e : star (((cn⁻¹ : ℝ) : ℂ) • g) ⬝ᵥ (H *ᵥ (((cn⁻¹ : ℝ) : ℂ) • g)) =
        ((cn⁻¹ * cn⁻¹ : ℝ) : ℂ) * (star g ⬝ᵥ (H *ᵥ g)) := by
      rw [Matrix.mulVec_smul, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    rw [energy_toLp, e, Complex.re_ofReal_mul] at h
    have hcn2 : cn ^ 2 = (star g ⬝ᵥ g).re := by rw [hcn, normsq_toLp]
    have hk : cn⁻¹ * cn⁻¹ * cn ^ 2 = 1 := by field_simp
    have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg cn)
    have e2 : cn⁻¹ * cn⁻¹ * (star g ⬝ᵥ (H *ᵥ g)).re * cn ^ 2 = (star g ⬝ᵥ (H *ᵥ g)).re := by
      rw [mul_comm (cn⁻¹ * cn⁻¹) _, mul_assoc, hk, mul_one]
    rw [← hcn2]
    linarith
  -- split into sectors
  set fe : (Fin n → Fin 2) → ℂ := fun z => if pz z = 0 then f z else 0 with hfe
  set fo : (Fin n → Fin 2) → ℂ := fun z => if pz z = 0 then 0 else f z with hfo
  have hf : f = fe + fo := by
    funext z; simp only [hfe, hfo, Pi.add_apply]; split_ifs <;> simp
  have hfe0 : ∀ z, pz z ≠ 0 → fe z = 0 := fun z hz => by simp [hfe, hz]
  have hfo1 : ∀ z, pz z ≠ 1 → fo z = 0 := by
    intro z hz
    have : pz z = 0 := by
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (pz z) with h | h
      · exact h
      · exact absurd h hz
    simp [hfo, this]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hc1 := cross_zero E w hE a b c fe fo 0 1 h01 hfe0 hfo1
  have hc2 := cross_zero E w hE a b c fo fe 1 0 h01.symm hfo1 hfe0
  have hd1 : star fe ⬝ᵥ fo = 0 := by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : pz z = 0
    · rw [hfo1 z (by rw [hz]; exact h01), mul_zero]
    · rw [hfe0 z hz, star_zero, zero_mul]
  have hd2 : star fo ⬝ᵥ fe = 0 := by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : pz z = 0
    · rw [hfo1 z (by rw [hz]; exact h01), star_zero, zero_mul]
    · rw [hfe0 z hz, mul_zero]
  -- the odd sector, flipped to the even sector
  have hflipped : ∀ z, pz z ≠ 0 → (allX n *ᵥ fo) z = 0 := by
    intro z hz
    rw [allX_mulVec]
    apply hfo1
    rw [pz_flipAll hn]
    intro h; apply hz
    have h' : pz z + 1 = 0 + 1 := by rw [h, zero_add]
    exact add_right_cancel h'
  have heven := hmin' fe hfe0
  have hodd := hmin' (allX n *ᵥ fo) hflipped
  rw [allX_energy, allX_dot] at hodd
  have hexpand : star f ⬝ᵥ (H *ᵥ f) = star fe ⬝ᵥ (H *ᵥ fe) + star fo ⬝ᵥ (H *ᵥ fo) := by
    rw [hf, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hc1, hc2]
    ring
  have hexpand2 : star f ⬝ᵥ f = star fe ⬝ᵥ fe + star fo ⬝ᵥ fo := by
    rw [hf, star_add, add_dotProduct, dotProduct_add, dotProduct_add, hd1, hd2]
    ring
  rw [hexpand, hexpand2, Complex.add_re, Complex.add_re]
  nlinarith

/-- `λmin(H) = μ`. -/
private lemma lamMin_eq {n : ℕ} (hn : Odd n) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ)
    (hE : ∀ e ∈ E, e.1 < e.2) (a b c : ℝ) (μ : ℝ) (χ : (Fin n → Fin 2) → ℂ)
    (hχ1 : ‖WithLp.toLp 2 χ‖ = 1)
    (hχeig : graphHam (pauliTerm a b c) E w *ᵥ χ = (μ : ℂ) • χ)
    (hmin : ∀ φ : (Fin n → Fin 2) → ℂ, (∀ z, ¬ EvenParity z → φ z = 0) →
      ‖WithLp.toLp 2 φ‖ = 1 → μ ≤ energy (graphHam (pauliTerm a b c) E w) (WithLp.toLp 2 φ)) :
    lamMin (graphHam (pauliTerm a b c) E w) = μ := by
  set H := graphHam (pauliTerm a b c) E w with hHdef
  have hlow : ∀ φ : EuclideanSpace ℂ (Fin n → Fin 2), ‖φ‖ = 1 → μ ≤ energy H φ := by
    intro φ hφ
    have hφ' : φ = WithLp.toLp 2 (WithLp.ofLp φ) := by simp
    rw [hφ', energy_toLp]
    have h := energy_ge hn E w hE a b c μ hmin (WithLp.ofLp φ)
    have hn1 : (star (WithLp.ofLp φ) ⬝ᵥ WithLp.ofLp φ).re = 1 := by
      rw [← normsq_toLp, ← hφ', hφ, one_pow]
    rw [hn1, mul_one] at h
    exact h
  have hχE : energy H (WithLp.toLp 2 χ) = μ := by
    rw [energy_toLp, hχeig, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ← normsq_toLp,
      hχ1, one_pow, mul_one]
  unfold lamMin
  apply le_antisymm
  · have : energy H (WithLp.toLp 2 χ) ∈
        Set.range fun φ : {φ : EuclideanSpace ℂ (Fin n → Fin 2) // ‖φ‖ = 1} => energy H φ.1 :=
      ⟨⟨WithLp.toLp 2 χ, hχ1⟩, rfl⟩
    rw [← hχE]
    apply csInf_le ⟨μ, ?_⟩ this
    rintro _ ⟨φ, rfl⟩
    exact hlow φ.1 φ.2
  · refine le_csInf ⟨energy H (WithLp.toLp 2 χ), ⟨⟨WithLp.toLp 2 χ, hχ1⟩, rfl⟩⟩ ?_
    rintro _ ⟨φ, rfl⟩
    exact hlow φ.1 φ.2

/-! ## The ground space -/

private lemma vecMulVec_mulVec' {ι : Type} [Fintype ι] (u v x : ι → ℂ) :
    Matrix.vecMulVec u (star v) *ᵥ x = (star v ⬝ᵥ x) • u := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

private lemma vmv_mul_vmv {ι : Type} [Fintype ι] (a b c d : ι → ℂ) (M : Matrix ι ι ℂ) :
    Matrix.vecMulVec a (star b) * M * Matrix.vecMulVec c (star d) =
      (star b ⬝ᵥ (M *ᵥ c)) • Matrix.vecMulVec a (star d) := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  ring

private lemma dot_self_eq {ι : Type} [Fintype ι] (f : ι → ℂ) :
    star f ⬝ᵥ f = ((‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma bitSign_flipAll {n : ℕ} (z : Fin n → Fin 2) (u : Fin n) :
    bitSign (flipAll z) u = -bitSign z u := by
  unfold bitSign flipAll
  generalize z u = x
  fin_cases x <;> simp

private lemma sum_even {n : ℕ} (F : (Fin n → Fin 2) → ℂ) (hF : ∀ s, pz s ≠ 0 → F s = 0) :
    ∑ s, F s = ∑ s ∈ Finset.univ.filter EvenParity, F s := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : EvenParity s
  · rw [if_pos h]
  · rw [if_neg h, hF s (fun h' => h ((even_iff_pz s).mpr h'))]

private lemma pz_ne_of_eq {n : ℕ} {s : Fin n → Fin 2} (h : pz s = 0) : pz s + 1 ≠ 0 := by
  rw [h]; decide

theorem solution (n : ℕ) (hn : Odd n) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ)
    (hE : ∀ e ∈ E, e.1 < e.2) (hw : ∀ e ∈ E, 0 < w e) (a b c : ℝ)
    (H : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hH : H = graphHam (pauliTerm a b c) E w)
    (hdeg : Module.finrank ℂ (groundSpace H) = 2)
    (χ : (Fin n → Fin 2) → ℂ) (μ : ℝ)
    (hχB : ∀ z, ¬ EvenParity z → χ z = 0) (hχ1 : ‖WithLp.toLp 2 χ‖ = 1)
    (hχeig : H *ᵥ χ = (μ : ℂ) • χ)
    (hχmin : ∀ φ : (Fin n → Fin 2) → ℂ, (∀ z, ¬ EvenParity z → φ z = 0) →
      ‖WithLp.toLp 2 φ‖ = 1 → μ ≤ energy H (WithLp.toLp 2 φ))
    (u : Fin n) :
    (Orthonormal ℂ ![WithLp.toLp 2 χ, WithLp.toLp 2 (allX n *ᵥ χ)] ∧
      WithLp.toLp 2 χ ∈ groundSpace H ∧ WithLp.toLp 2 (allX n *ᵥ χ) ∈ groundSpace H) ∧
    groundProj H * onQubit pX u * groundProj H = tX χ u • logicalOp pX ![χ, allX n *ᵥ χ] ∧
    groundProj H * onQubit pY u * groundProj H = tY χ u • logicalOp pY ![χ, allX n *ᵥ χ] ∧
    groundProj H * onQubit pZ u * groundProj H = tZ χ u • logicalOp pZ ![χ, allX n *ᵥ χ] := by
  subst hH
  set H := graphHam (pauliTerm a b c) E w with hHdef
  set χ' := allX n *ᵥ χ with hχ'
  have hχ0 : ∀ z, pz z ≠ 0 → χ z = 0 := fun z hz => hχB z (fun h => hz ((even_iff_pz z).mp h))
  have hlam := lamMin_eq hn E w hE a b c μ χ hχ1 hχeig hχmin
  have hχ'eig : H *ᵥ χ' = (μ : ℂ) • χ' := by
    rw [hχ', H_allX, hχeig, Matrix.mulVec_smul]
  have hmem : ∀ v : (Fin n → Fin 2) → ℂ, H *ᵥ v = (μ : ℂ) • v →
      WithLp.toLp 2 v ∈ groundSpace H := by
    intro v hv
    unfold groundSpace
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hlam,
      show Matrix.toEuclideanLin H (WithLp.toLp 2 v) = WithLp.toLp 2 (H *ᵥ v) from rfl, hv,
      WithLp.toLp_smul, sub_self]
  have hm0 := hmem χ hχeig
  have hm1 := hmem χ' hχ'eig
  -- inner products of the two logical states
  have hχχ : star χ ⬝ᵥ χ = 1 := by rw [dot_self_eq, hχ1]; simp
  have hχ'χ' : star χ' ⬝ᵥ χ' = 1 := by rw [hχ', allX_dot, hχχ]
  have hχχ' : star χ ⬝ᵥ χ' = 0 := by
    simp only [dotProduct, Pi.star_apply, hχ', allX_mulVec]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : pz s = 0
    · rw [hχ0 (flipAll s) (by rw [pz_flipAll hn]; exact pz_ne_of_eq hs), mul_zero]
    · rw [hχ0 s hs, star_zero, zero_mul]
  have hχ'χ : star χ' ⬝ᵥ χ = 0 := by
    simp only [dotProduct, Pi.star_apply, hχ', allX_mulVec]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : pz s = 0
    · rw [hχ0 (flipAll s) (by rw [pz_flipAll hn]; exact pz_ne_of_eq hs), star_zero, zero_mul]
    · rw [hχ0 s hs, mul_zero]
  set e : Fin 2 → EuclideanSpace ℂ (Fin n → Fin 2) := ![WithLp.toLp 2 χ, WithLp.toLp 2 χ'] with hedef
  have hinner : ∀ f g : (Fin n → Fin 2) → ℂ,
      inner ℂ (WithLp.toLp 2 f : EuclideanSpace ℂ (Fin n → Fin 2)) (WithLp.toLp 2 g) = star f ⬝ᵥ g := by
    intro f g; rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · show inner ℂ (WithLp.toLp 2 χ : EuclideanSpace ℂ (Fin n → Fin 2)) (WithLp.toLp 2 χ) =
        if (0 : Fin 2) = 0 then 1 else 0
      rw [hinner, hχχ, if_pos rfl]
    · show inner ℂ (WithLp.toLp 2 χ : EuclideanSpace ℂ (Fin n → Fin 2)) (WithLp.toLp 2 χ') =
        if (0 : Fin 2) = 1 then 1 else 0
      rw [hinner, hχχ', if_neg (by decide)]
    · show inner ℂ (WithLp.toLp 2 χ' : EuclideanSpace ℂ (Fin n → Fin 2)) (WithLp.toLp 2 χ) =
        if (1 : Fin 2) = 0 then 1 else 0
      rw [hinner, hχ'χ, if_neg (by decide)]
    · show inner ℂ (WithLp.toLp 2 χ' : EuclideanSpace ℂ (Fin n → Fin 2)) (WithLp.toLp 2 χ') =
        if (1 : Fin 2) = 1 then 1 else 0
      rw [hinner, hχ'χ', if_pos rfl]
  -- the ground space is spanned by the two logical states
  set K := groundSpace H with hK
  have hspan : Submodule.span ℂ (Set.range e) = K := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hm0
      · exact hm1
    · rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, hdeg]
  have hproj : ∀ v, K.starProjection v = inner ℂ (e 0) v • e 0 + inner ℂ (e 1) v • e 1 := by
    intro v
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [← hspan]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · intro x hx
      rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨cc, rfl⟩ := hx
      rw [Fin.sum_univ_two, inner_add_right, inner_smul_right, inner_smul_right]
      have h0 : inner ℂ (v - (inner ℂ (e 0) v • e 0 + inner ℂ (e 1) v • e 1)) (e 0) = 0 := by
        rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
          orthonormal_iff_ite.mp hon 0 0, orthonormal_iff_ite.mp hon 1 0, if_pos rfl,
          if_neg (by decide), mul_one, mul_zero, add_zero, inner_conj_symm, sub_self]
      have h1 : inner ℂ (v - (inner ℂ (e 0) v • e 0 + inner ℂ (e 1) v • e 1)) (e 1) = 0 := by
        rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
          orthonormal_iff_ite.mp hon 0 1, orthonormal_iff_ite.mp hon 1 1, if_pos rfl,
          if_neg (by decide), mul_one, mul_zero, zero_add, inner_conj_symm, sub_self]
      rw [h0, h1, mul_zero, mul_zero, add_zero]
  have hP : groundProj H = Matrix.vecMulVec χ (star χ) + Matrix.vecMulVec χ' (star χ') := by
    have hlin : Matrix.toEuclideanLin (Matrix.vecMulVec χ (star χ) + Matrix.vecMulVec χ' (star χ')) =
        K.starProjection.toLinearMap := by
      apply LinearMap.ext
      intro v
      rw [ContinuousLinearMap.coe_coe, hproj v]
      have hv : v = WithLp.toLp 2 (WithLp.ofLp v) := by simp
      rw [hv]
      simp only [hedef, Matrix.cons_val_zero, Matrix.cons_val_one, hinner]
      rw [show Matrix.toEuclideanLin (Matrix.vecMulVec χ (star χ) + Matrix.vecMulVec χ' (star χ'))
          (WithLp.toLp 2 (WithLp.ofLp v)) = WithLp.toLp 2 ((Matrix.vecMulVec χ (star χ) +
            Matrix.vecMulVec χ' (star χ')) *ᵥ WithLp.ofLp v) from rfl,
        Matrix.add_mulVec, vecMulVec_mulVec', vecMulVec_mulVec', WithLp.toLp_add, WithLp.toLp_smul,
        WithLp.toLp_smul]
    unfold groundProj
    apply Matrix.toEuclideanLin.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hlin.symm
  -- the compressed operators
  have hPOP : ∀ O : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      groundProj H * O * groundProj H =
        (star χ ⬝ᵥ (O *ᵥ χ)) • Matrix.vecMulVec χ (star χ) +
        (star χ ⬝ᵥ (O *ᵥ χ')) • Matrix.vecMulVec χ (star χ') +
        (star χ' ⬝ᵥ (O *ᵥ χ)) • Matrix.vecMulVec χ' (star χ) +
        (star χ' ⬝ᵥ (O *ᵥ χ')) • Matrix.vecMulVec χ' (star χ') := by
    intro O
    rw [hP, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, vmv_mul_vmv,
      vmv_mul_vmv, vmv_mul_vmv, vmv_mul_vmv]
    abel
  have hlog : ∀ (O : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ),
      t • logicalOp O ![χ, χ'] =
        (t * O 0 0) • Matrix.vecMulVec χ (star χ) + (t * O 0 1) • Matrix.vecMulVec χ (star χ') +
        (t * O 1 0) • Matrix.vecMulVec χ' (star χ) + (t * O 1 1) • Matrix.vecMulVec χ' (star χ') := by
    intro O t
    unfold logicalOp
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul]
    abel
  -- the twelve matrix elements
  have hz1 : ∀ s : Fin n → Fin 2, pz (flipAll s) = 0 → pz (flipAll (flip1 u s)) ≠ 0 := by
    intro s hs
    rw [pz_flipAll hn] at hs
    rw [pz_flipAll hn, pz_flip1, hs, zero_add]
    decide
  have hz2 : ∀ s : Fin n → Fin 2, pz s = 0 → pz (flipAll s) ≠ 0 := by
    intro s hs; rw [pz_flipAll hn, hs, zero_add]; decide
  have hz3 : ∀ s : Fin n → Fin 2, pz s = 0 → pz (flip1 u s) ≠ 0 := by
    intro s hs; rw [pz_flip1, hs, zero_add]; decide
  have hz4 : ∀ s : Fin n → Fin 2, pz (flipAll s) = 0 → pz s ≠ 0 := by
    intro s hs h; exact hz2 s h hs
  have X00 : star χ ⬝ᵥ (onQubit pX u *ᵥ χ) = 0 := by
    simp only [dotProduct, Pi.star_apply, X_mulVec]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : pz s = 0
    · rw [hχ0 (flip1 u s) (hz3 s hs), mul_zero]
    · rw [hχ0 s hs, star_zero, zero_mul]
  have X01 : star χ ⬝ᵥ (onQubit pX u *ᵥ χ') = tX χ u := by
    simp only [dotProduct, Pi.star_apply, X_mulVec, hχ', allX_mulVec, ← flipAllBut_eq]
    unfold tX
    apply sum_even
    intro s hs; rw [hχ0 s hs, star_zero, zero_mul]
  have X10 : star χ' ⬝ᵥ (onQubit pX u *ᵥ χ) = tX χ u := by
    simp only [dotProduct, Pi.star_apply, X_mulVec, hχ', allX_mulVec]
    rw [← sum_flip]
    simp only [flipAll_flipAll, flip1_flipAll]
    unfold tX
    apply sum_even
    intro s hs; rw [hχ0 s hs, star_zero, zero_mul]
  have X11 : star χ' ⬝ᵥ (onQubit pX u *ᵥ χ') = 0 := by
    simp only [dotProduct, Pi.star_apply, X_mulVec, hχ', allX_mulVec]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : pz (flipAll s) = 0
    · rw [hχ0 _ (hz1 s hs), mul_zero]
    · rw [hχ0 (flipAll s) hs, star_zero, zero_mul]
  have Y00 : star χ ⬝ᵥ (onQubit pY u *ᵥ χ) = 0 := by
    simp only [dotProduct, Pi.star_apply, Y_mulVec]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : pz s = 0
    · rw [hχ0 (flip1 u s) (hz3 s hs), mul_zero, mul_zero]
    · rw [hχ0 s hs, star_zero, zero_mul]
  have Y01 : star χ ⬝ᵥ (onQubit pY u *ᵥ χ') = tY χ u * (-Complex.I) := by
    simp only [dotProduct, Pi.star_apply, Y_mulVec, hχ', allX_mulVec, ← flipAllBut_eq]
    unfold tY
    rw [Finset.sum_mul, sum_even]
    · exact Finset.sum_congr rfl fun s _ => by ring
    · intro s hs; rw [hχ0 s hs, star_zero, zero_mul]
  have Y10 : star χ' ⬝ᵥ (onQubit pY u *ᵥ χ) = tY χ u * Complex.I := by
    simp only [dotProduct, Pi.star_apply, Y_mulVec, hχ', allX_mulVec]
    rw [← sum_flip]
    simp only [flipAll_flipAll, flip1_flipAll, bitSign_flipAll]
    unfold tY
    rw [Finset.sum_mul, sum_even]
    · exact Finset.sum_congr rfl fun s _ => by ring
    · intro s hs; rw [hχ0 s hs, star_zero, zero_mul]
  have Y11 : star χ' ⬝ᵥ (onQubit pY u *ᵥ χ') = 0 := by
    simp only [dotProduct, Pi.star_apply, Y_mulVec, hχ', allX_mulVec]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : pz (flipAll s) = 0
    · rw [hχ0 _ (hz1 s hs), mul_zero, mul_zero]
    · rw [hχ0 (flipAll s) hs, star_zero, zero_mul]
  have Z00 : star χ ⬝ᵥ (onQubit pZ u *ᵥ χ) = tZ χ u := by
    simp only [dotProduct, Pi.star_apply, Z_mulVec]
    unfold tZ
    rw [sum_even]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
      ring
    · intro s hs; rw [hχ0 s hs, star_zero, zero_mul]
  have Z11 : star χ' ⬝ᵥ (onQubit pZ u *ᵥ χ') = -tZ χ u := by
    simp only [dotProduct, Pi.star_apply, Z_mulVec, hχ', allX_mulVec]
    rw [← sum_flip]
    simp only [flipAll_flipAll, bitSign_flipAll]
    unfold tZ
    rw [← Finset.sum_neg_distrib, sum_even]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
      ring
    · intro s hs; rw [hχ0 s hs, star_zero, zero_mul]
  have Z01 : star χ ⬝ᵥ (onQubit pZ u *ᵥ χ') = 0 := by
    simp only [dotProduct, Pi.star_apply, Z_mulVec, hχ', allX_mulVec]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : pz s = 0
    · rw [hχ0 (flipAll s) (hz2 s hs), mul_zero, mul_zero]
    · rw [hχ0 s hs, star_zero, zero_mul]
  have Z10 : star χ' ⬝ᵥ (onQubit pZ u *ᵥ χ) = 0 := by
    simp only [dotProduct, Pi.star_apply, Z_mulVec, hχ', allX_mulVec]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : pz (flipAll s) = 0
    · rw [hχ0 s (hz4 s hs), mul_zero, mul_zero]
    · rw [hχ0 (flipAll s) hs, star_zero, zero_mul]
  refine ⟨⟨hon, hm0, hm1⟩, ?_, ?_, ?_⟩
  · rw [hPOP, hlog, X00, X01, X10, X11]
    simp [pX]
  · rw [hPOP, hlog, Y00, Y01, Y10, Y11]
    simp [pY]
  · rw [hPOP, hlog, Z00, Z01, Z10, Z11]
    simp [pZ]
