-- Prove2me | solution 1 for QubitTracking.theorem_6_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:16:14.761845+00:00
-- url     : https://prove2.me/submissions/1d14bc7d-7cc8-4c56-a51b-4c416bd57eb8

import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_22.hex_0d.Def_QubitTracking_cosetWinProb
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

/-- inverse matrix of an element of GL -/
def Ui (U : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2) := ((U⁻¹ : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2))

def Um (U : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2) := (U : Matrix (Fin d) (Fin d) (ZMod 2))

lemma Ui_mul (U : GL (Fin d) (ZMod 2)) : Ui U * Um U = 1 := by
  unfold Ui Um; rw [← Units.val_mul]; simp

lemma Um_mul (U : GL (Fin d) (ZMod 2)) : Um U * Ui U = 1 := by
  unfold Ui Um; rw [← Units.val_mul]; simp

lemma Ui_mulVec_Um (U : GL (Fin d) (ZMod 2)) (y : Bits (Fin d)) : Ui U *ᵥ (Um U *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Ui_mul, Matrix.one_mulVec]

lemma Um_mulVec_Ui (U : GL (Fin d) (ZMod 2)) (y : Bits (Fin d)) : Um U *ᵥ (Ui U *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Um_mul, Matrix.one_mulVec]

lemma col_eq (U : GL (Fin d) (ZMod 2)) (j : Fin d) :
    (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) = Um U *ᵥ Pi.single j 1 := by
  ext i; simp [Um, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- membership in `colSpan` in `U⁻¹`-coordinates. -/
lemma mem_colSpan_iff (U : GL (Fin d) (ZMod 2)) (k : ℕ) (s : Bits (Fin d)) :
    s ∈ colSpan U k ↔ ∀ i : Fin d, k ≤ (i : ℕ) → (Ui U *ᵥ s) i = 0 := by
  constructor
  · intro hs
    let P : Submodule (ZMod 2) (Bits (Fin d)) :=
      { carrier := {s | ∀ i : Fin d, k ≤ (i : ℕ) → (Ui U *ᵥ s) i = 0}
        add_mem' := by
          intro a b ha hb i hi
          simp [Matrix.mulVec_add, ha i hi, hb i hi]
        zero_mem' := by intro i _; simp
        smul_mem' := by
          intro c a ha i hi
          simp [Matrix.mulVec_smul, ha i hi] }
    have : colSpan U k ≤ P := by
      unfold colSpan
      rw [Submodule.span_le]
      rintro x ⟨j, hj, rfl⟩
      intro i hi
      show (Ui U *ᵥ _) i = 0
      rw [col_eq, Ui_mulVec_Um]
      have : i ≠ j := by
        intro h; subst h; omega
      simp [Pi.single_apply, this]
    exact this hs
  · intro h
    have hs : s = ∑ j : Fin d, (Ui U *ᵥ s) j • (fun i => (U : Matrix (Fin d) (Fin d) (ZMod 2)) i j) := by
      ext i
      conv_lhs => rw [← Um_mulVec_Ui U s]
      simp [Um, Matrix.mulVec, dotProduct, mul_comm]
    rw [hs]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    by_cases hj : (j : ℕ) < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [h j (by omega)]; simp

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

section blk
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d)

end blk

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

lemma sgn_one : sgn (1 : ZMod 2) = -1 := by
  unfold sgn
  have : (1 : ZMod 2).val = 1 := rfl
  rw [this]; simp

lemma sgn_zero : sgn (0 : ZMod 2) = 1 := by
  unfold sgn
  have : (0 : ZMod 2).val = 0 := rfl
  rw [this]; simp

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [h11, sgn_zero, sgn_one]

lemma sum_zero_of_flip (f : Bits (Fin d) → ℂ) (e : Bits (Fin d)) (h : ∀ c, f (c + e) = - f c) :
    ∑ c, f c = 0 := by
  have h1 : ∑ c, f (c + e) = ∑ c, f c :=
    Fintype.sum_equiv (Equiv.addRight e) (fun c => f (c + e)) f (fun c => rfl)
  have h2 : ∑ c, f (c + e) = - ∑ c, f c := by simp [h]
  have : (2 : ℂ) * ∑ c, f c = 0 := by linear_combination (-1 : ℂ) * h1 + h2
  simpa using this

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

section
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d)

end

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

lemma card_bits (n : ℕ) : (Fintype.card (Bits (Fin n)) : ℂ) = 2 ^ n := by
  simp [Fintype.card_fun, ZMod.card]

lemma zmod2_add_eq_zero (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

lemma char_sum (n : ℕ) (a : Bits (Fin n)) :
    ∑ p : Bits (Fin n), sgn (a ⬝ᵥ p) = if a = 0 then (2 : ℂ) ^ n else 0 := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [sgn_zero, card_bits]
  · rw [if_neg ha]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra h; push Not at h; exact ha (funext h)
    have hk1 : a k = 1 := by rcases zmod2_cases (a k) with h | h; exact absurd h hk; exact h
    apply sum_zero_of_flip _ (Pi.single k 1)
    intro p
    rw [dotProduct_add, dotProduct_single, hk1, sgn_add]
    simp [sgn_one]

end QubitTracking.Dev.F45
end

section
/-! Abstract core of the coset monogamy bound: an overlap lemma between two families of coset
states and a Schur-test bound on the average. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713Core

open QubitTracking.Dev.F45

/-! ### elementary facts on `normSq`, `inner'` -/

section basic

variable {ι : Type*} [Fintype ι]

lemma normSq_nonneg' (f : ι → ℂ) : 0 ≤ normSq f :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma normSq_eq_sum_norm (f : ι → ℂ) : normSq f = ∑ i, ‖f i‖ ^ 2 :=
  Finset.sum_congr rfl fun _ _ => Complex.normSq_eq_norm_sq _

lemma inner'_self (f : ι → ℂ) : inner' f f = (normSq f : ℂ) := by
  unfold inner' normSq
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]; rfl

lemma norm_inner'_le (f g : ι → ℂ) :
    ‖inner' f g‖ ≤ Real.sqrt (normSq f) * Real.sqrt (normSq g) := by
  rw [normSq_eq_sum_norm, normSq_eq_sum_norm]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖f i‖) (fun i => ‖g i‖))
  rw [norm_mul, norm_star]

lemma inner'_mulVec_left (M : Matrix ι ι ℂ) (f g : ι → ℂ) :
    inner' (M *ᵥ f) g = inner' f (Mᴴ *ᵥ g) := by
  show star (M *ᵥ f) ⬝ᵥ g = star f ⬝ᵥ (Mᴴ *ᵥ g)
  rw [star_mulVec, dotProduct_mulVec]

lemma inner'_sum_right {κ : Type*} (s : Finset κ) (f : ι → ℂ) (g : κ → ι → ℂ) :
    inner' f (∑ k ∈ s, g k) = ∑ k ∈ s, inner' f (g k) := by
  show star f ⬝ᵥ (∑ k ∈ s, g k) = ∑ k ∈ s, star f ⬝ᵥ g k
  rw [dotProduct_sum]

lemma inner'_sum_left {κ : Type*} (s : Finset κ) (f : κ → ι → ℂ) (g : ι → ℂ) :
    inner' (∑ k ∈ s, f k) g = ∑ k ∈ s, inner' (f k) g := by
  show star (∑ k ∈ s, f k) ⬝ᵥ g = ∑ k ∈ s, star (f k) ⬝ᵥ g
  rw [star_sum, sum_dotProduct]

lemma sum_sqrt_le {κ : Type*} (s : Finset κ) (a : κ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∑ k ∈ s, Real.sqrt (a k) ≤ Real.sqrt (s.card * ∑ k ∈ s, a k) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1:ℝ)) (fun k => Real.sqrt (a k))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  refine h.trans (le_of_eq ?_)
  congr 2
  exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (ha k)

end basic

lemma sum_prod_fn {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    normSq f = ∑ x : α, normSq (fun d => f (x, d)) := by
  unfold normSq; rw [Fintype.sum_prod_type]

/-! ### coset states in adapted coordinates -/

variable {N m : ℕ}

abbrev G (m : ℕ) := Bits (Fin m)

noncomputable def kap (m : ℕ) : ℂ := ((Real.sqrt 2 : ℂ) ^ m)⁻¹

noncomputable def cst (e : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) (s t : G m) : Bits (Fin N) → ℂ :=
  fun x => if (e x).2 = s then kap m * sgn (t ⬝ᵥ (e x).1) else 0

lemma star_kap : star (kap m) = kap m := by
  unfold kap
  simp [Complex.conj_ofReal]

lemma kap_sq : kap m * kap m = ((2 : ℂ) ^ m)⁻¹ := by
  unfold kap
  rw [← mul_inv, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma star_sgn' (z : ZMod 2) : star (sgn z) = sgn z := by
  rcases zmod2_cases z with rfl | rfl <;> simp [sgn_zero, sgn_one]

lemma star_cst (e : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) (s t : G m) (x : Bits (Fin N)) :
    star (cst e s t x) = cst e s t x := by
  unfold cst
  split
  · rw [star_mul', star_kap, star_sgn']
  · simp

lemma sum_via (e : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) {M : Type*} [AddCommMonoid M]
    (f : G m × G m → M) : ∑ x, f (e x) = ∑ y : G m, ∑ s : G m, f (y, s) := by
  rw [← Fintype.sum_prod_type (f := f)]
  exact Equiv.sum_comp e.toEquiv f

lemma card_G_real : (Fintype.card (G m) : ℝ) = 2 ^ m := by
  simp [G, Fintype.card_fun, ZMod.card]

/-- Parseval for the characters of `𝔽₂^m`. -/
lemma parseval (a : G m → ℂ) :
    ∑ y : G m, Complex.normSq (∑ t : G m, sgn (t ⬝ᵥ y) * a t)
      = 2 ^ m * ∑ t, Complex.normSq (a t) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, map_sum, map_mul]
  have hs : ∀ z : ZMod 2, (starRingEnd ℂ) (sgn z) = sgn z := fun z => star_sgn' z
  simp only [hs, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  have key : ∀ t' : G m, ∑ y : G m,
      sgn (t ⬝ᵥ y) * (starRingEnd ℂ) (a t) * (sgn (t' ⬝ᵥ y) * a t')
      = (if t = t' then (2:ℂ) ^ m else 0) * ((starRingEnd ℂ) (a t) * a t') := by
    intro t'
    have : ∀ y : G m, sgn (t ⬝ᵥ y) * (starRingEnd ℂ) (a t) * (sgn (t' ⬝ᵥ y) * a t')
        = sgn ((t + t') ⬝ᵥ y) * ((starRingEnd ℂ) (a t) * a t') := by
      intro y; rw [add_dotProduct, sgn_add]; ring
    simp only [this]
    rw [← Finset.sum_mul, char_sum]
    congr 1
    have : (t + t' = 0) ↔ t = t' := by
      constructor
      · intro h; funext i
        exact (zmod2_add_eq_zero _ _).1 (congrFun h i)
      · intro h; subst h; funext i
        exact (zmod2_add_eq_zero _ _).2 rfl
    simp only [this]
  simp only [key, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

lemma normSq_kap : Complex.normSq (kap m) = ((2:ℝ) ^ m)⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self]
  have : (starRingEnd ℂ) (kap m) = kap m := star_kap
  rw [this, kap_sq]
  push_cast; ring

lemma normSq_sgn' (z : ZMod 2) : Complex.normSq (sgn z) = 1 := by
  rcases zmod2_cases z with rfl | rfl <;> simp [sgn_zero, sgn_one]

/-- orthonormality, fixed `s` -/
lemma orth_s {D : Type*} [Fintype D] (e : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) (s : G m)
    (a : G m → D → ℂ) :
    ∑ x, normSq (fun d => ∑ t, cst e s t x * a t d) = ∑ t, normSq (a t) := by
  unfold normSq
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold cst
  rw [sum_via e (fun p => Complex.normSq (∑ t, (if p.2 = s then kap m * sgn (t ⬝ᵥ p.1) else 0) * a t d))]
  have h1 : ∀ y : G m, (∑ s' : G m,
      Complex.normSq (∑ t, (if s' = s then kap m * sgn (t ⬝ᵥ y) else 0) * a t d))
      = ((2:ℝ)^m)⁻¹ * Complex.normSq (∑ t, sgn (t ⬝ᵥ y) * a t d) := by
    intro y
    rw [Finset.sum_eq_single s]
    · simp only [if_true, mul_assoc]
      rw [← Finset.mul_sum, Complex.normSq_mul, normSq_kap]
    · intro s' _ hs'; simp [hs']
    · simp
  simp only [h1]
  rw [← Finset.mul_sum, parseval (fun t => a t d), ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- orthonormality, fixed `t` -/
lemma orth_t {D : Type*} [Fintype D] (e : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) (t : G m)
    (a : G m → D → ℂ) :
    ∑ x, normSq (fun d => ∑ s, cst e s t x * a s d) = ∑ s, normSq (a s) := by
  have h1 : ∀ x, normSq (fun d => ∑ s, cst e s t x * a s d)
      = ((2:ℝ)^m)⁻¹ * normSq (a (e x).2) := by
    intro x
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only
    rw [Finset.sum_eq_single (e x).2]
    · unfold cst
      rw [if_pos rfl, Complex.normSq_mul, Complex.normSq_mul, normSq_kap, normSq_sgn', mul_one]
    · intro s _ hs; unfold cst; rw [if_neg (Ne.symm hs), zero_mul]
    · simp
  simp only [h1]
  rw [sum_via e (fun p => ((2:ℝ)^m)⁻¹ * normSq (a p.2))]
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_G_real, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-! ### the overlap lemma -/

/-- `|A ∩ A'|` -/
def kk (e e' : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) : ℕ :=
  (Finset.univ.filter fun x => (e x).2 = 0 ∧ (e' x).2 = 0).card

noncomputable def del (e e' : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) : ℝ :=
  Real.sqrt ((kk e e' : ℝ) / 2 ^ m)

lemma kk_symm (e e' : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) : kk e e' = kk e' e := by
  unfold kk
  congr 1
  ext x
  simp [and_comm]

lemma del_symm (e e' : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) : del e e' = del e' e := by
  unfold del; rw [kk_symm]

lemma coset_sum_le (e e' : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) (s : G m)
    (β : Bits (Fin N) → ℝ) (hβ : ∀ x, 0 ≤ β x)
    (hinv : ∀ x a, (e' a).2 = 0 → β (x + a) = β x) :
    ∑ x ∈ Finset.univ.filter (fun x => (e x).2 = s), β x
      ≤ (kk e e' : ℝ) / 2 ^ m * ∑ x, β x := by
  classical
  let a : G m → Bits (Fin N) := fun y => e'.symm (y, 0)
  have ha : ∀ y, (e' (a y)).2 = 0 := fun y => by simp [a]
  have ainj : Function.Injective a := by
    intro y y' h
    have := e'.symm.injective h
    exact (Prod.ext_iff.1 this).1
  have h1 : (2:ℝ)^m * ∑ x ∈ Finset.univ.filter (fun x => (e x).2 = s), β x
      = ∑ y : G m, ∑ x, if (e x).2 = s then β (x + a y) else 0 := by
    rw [← card_G_real, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hinv x (a y) (ha y)]
  have h2 : ∀ y : G m, (∑ x, if (e x).2 = s then β (x + a y) else 0)
      = ∑ z, if (e (z - a y)).2 = s then β z else 0 := by
    intro y
    refine Fintype.sum_equiv (Equiv.addRight (a y)) _ _ fun x => ?_
    simp
  have h3 : ∀ z, (∑ y : G m, if (e (z - a y)).2 = s then β z else 0)
      ≤ (kk e e' : ℝ) * β z := by
    intro z
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hβ z)
    rw [Nat.cast_le]
    set S := Finset.univ.filter (fun y : G m => (e (z - a y)).2 = s) with hS
    rcases S.eq_empty_or_nonempty with h | ⟨y0, hy0⟩
    · simp [h]
    · refine Finset.card_le_card_of_injOn (fun y => a y - a y0) ?_ ?_
      · intro y hy
        have hy : (e (z - a y)).2 = s := by simpa [hS] using hy
        have hy0 : (e (z - a y0)).2 = s := by simpa [hS] using hy0
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        constructor
        · show (e (a y - a y0)).2 = 0
          have e1 : a y - a y0 = (z - a y0) - (z - a y) := by abel
          rw [e1, map_sub, Prod.snd_sub, hy, hy0, sub_self]
        · show (e' (a y - a y0)).2 = 0
          rw [map_sub, Prod.snd_sub, ha, ha, sub_self]
      · intro y _ y' _ h
        exact ainj (sub_left_injective h)
  have h4 : (2:ℝ)^m * ∑ x ∈ Finset.univ.filter (fun x => (e x).2 = s), β x
      ≤ (kk e e' : ℝ) * ∑ x, β x := by
    rw [h1]
    simp only [h2]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => h3 z
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact h4

lemma overlap {D : Type*} [Fintype D] (e e' : Bits (Fin N) ≃ₗ[ZMod 2] G m × G m) (s t : G m)
    (a b : Bits (Fin N) → D → ℂ)
    (ha : ∀ x, (e x).2 ≠ s → a x = 0)
    (hb : ∀ x y, (e' y).2 = 0 → b (x + y) = sgn (t ⬝ᵥ (e' y).1) • b x) :
    ‖∑ x, inner' (a x) (b x)‖
      ≤ del e e' * (Real.sqrt (∑ x, normSq (a x)) * Real.sqrt (∑ x, normSq (b x))) := by
  classical
  set S := Finset.univ.filter (fun x => (e x).2 = s) with hS
  have h1 : ‖∑ x, inner' (a x) (b x)‖
      ≤ ∑ x ∈ S, Real.sqrt (normSq (a x)) * Real.sqrt (normSq (b x)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [hS, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split
    · exact norm_inner'_le _ _
    · rename_i h
      rw [ha x h]
      simp [inner']
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt S (fun x => Real.sqrt (normSq (a x)))
    (fun x => Real.sqrt (normSq (b x)))
  simp only [Real.sq_sqrt (normSq_nonneg' _)] at h2
  have h3 : ∑ x ∈ S, normSq (a x) ≤ ∑ x, normSq (a x) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => normSq_nonneg' _
  have h4 : ∑ x ∈ S, normSq (b x) ≤ (kk e e' : ℝ) / 2 ^ m * ∑ x, normSq (b x) := by
    refine coset_sum_le e e' s _ (fun _ => normSq_nonneg' _) fun x y hy => ?_
    rw [hb x y hy]
    unfold normSq
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, normSq_sgn', one_mul]
  refine h1.trans (h2.trans ?_)
  refine (mul_le_mul (Real.sqrt_le_sqrt h3) (Real.sqrt_le_sqrt h4)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), del]
  ring

/-! ### the main bound -/

section main

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {Ω : Type*} [Fintype Ω]

structure Setup (N m : ℕ) (D Ω : Type*) [Fintype D] where
  e : Ω → (Bits (Fin N) ≃ₗ[ZMod 2] G m × G m)
  MS : Ω → G m → Matrix D D ℂ
  KT : Ω → G m → Matrix D D ℂ
  MS_h : ∀ U s, (MS U s)ᴴ = MS U s
  KT_h : ∀ U t, (KT U t)ᴴ = KT U t
  MS_P : ∀ U (f : D → ℂ), ∑ s, normSq (MS U s *ᵥ f) ≤ normSq f
  KT_P : ∀ U (f : D → ℂ), ∑ t, normSq (KT U t *ᵥ f) ≤ normSq f
  comm : ∀ U U' s t, MS U s * KT U' t = KT U' t * MS U s

variable (S : Setup N m D Ω)

noncomputable def Zs (U : Ω) (w : G m × G m → D → ℂ) : Bits (Fin N) × D → ℂ :=
  fun p => ∑ s, ∑ t, cst (S.e U) s t p.1 * ((S.MS U s * S.KT U t) *ᵥ w (s, t)) p.2

lemma MS_le (U : Ω) (s : G m) (f : D → ℂ) : normSq (S.MS U s *ᵥ f) ≤ normSq f :=
  (Finset.single_le_sum (f := fun s => normSq (S.MS U s *ᵥ f))
    (fun _ _ => normSq_nonneg' _) (Finset.mem_univ s)).trans (S.MS_P U f)

lemma KT_le (U : Ω) (t : G m) (f : D → ℂ) : normSq (S.KT U t *ᵥ f) ≤ normSq f :=
  (Finset.single_le_sum (f := fun t => normSq (S.KT U t *ᵥ f))
    (fun _ _ => normSq_nonneg' _) (Finset.mem_univ t)).trans (S.KT_P U f)

lemma cross_bound (U U' : Ω) (w w' : G m × G m → D → ℂ) :
    ‖inner' (Zs S U w) (Zs S U' w')‖
      ≤ del (S.e U) (S.e U') *
        (Real.sqrt (∑ p, normSq (w p)) * Real.sqrt (∑ p, normSq (w' p))) := by
  classical
  let u : G m → Bits (Fin N) → D → ℂ := fun s x d =>
    ∑ t, cst (S.e U) s t x * (S.KT U t *ᵥ w (s, t)) d
  let v : G m → Bits (Fin N) → D → ℂ := fun t x d =>
    ∑ s, cst (S.e U') s t x * (S.MS U' s *ᵥ w' (s, t)) d
  have hu : ∀ x, (fun d => Zs S U w (x, d)) = ∑ s, S.MS U s *ᵥ u s x := by
    intro x
    have : ∀ s, u s x = ∑ t, cst (S.e U) s t x • (S.KT U t *ᵥ w (s, t)) := by
      intro s; funext d; simp [u, Finset.sum_apply]
    funext d
    simp only [this, mulVec_sum, mulVec_smul, mulVec_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Zs]
  have hv : ∀ x, (fun d => Zs S U' w' (x, d)) = ∑ t, S.KT U' t *ᵥ v t x := by
    intro x
    have : ∀ t, v t x = ∑ s, cst (S.e U') s t x • (S.MS U' s *ᵥ w' (s, t)) := by
      intro t; funext d; simp [v, Finset.sum_apply]
    funext d
    simp only [this, mulVec_sum, mulVec_smul, mulVec_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Zs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [S.comm U' U' s t]
  have hexp : inner' (Zs S U w) (Zs S U' w')
      = ∑ p : G m × G m, ∑ x, inner' (S.KT U' p.2 *ᵥ u p.1 x) (S.MS U p.1 *ᵥ v p.2 x) := by
    have h0 : inner' (Zs S U w) (Zs S U' w')
        = ∑ x, inner' (fun d => Zs S U w (x, d)) (fun d => Zs S U' w' (x, d)) := by
      unfold inner'; rw [Fintype.sum_prod_type]
    rw [h0]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hu, hv, inner'_sum_left, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [inner'_sum_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [inner'_mulVec_left, inner'_mulVec_left, S.MS_h, S.KT_h, mulVec_mulVec, mulVec_mulVec,
      S.comm U U' s t]
  let α : G m × G m → ℝ := fun p => ∑ x, normSq (S.KT U' p.2 *ᵥ u p.1 x)
  let β : G m × G m → ℝ := fun p => ∑ x, normSq (S.MS U p.1 *ᵥ v p.2 x)
  have hα0 : ∀ p, 0 ≤ α p := fun p => Finset.sum_nonneg fun _ _ => normSq_nonneg' _
  have hβ0 : ∀ p, 0 ≤ β p := fun p => Finset.sum_nonneg fun _ _ => normSq_nonneg' _
  have hov : ∀ p : G m × G m,
      ‖∑ x, inner' (S.KT U' p.2 *ᵥ u p.1 x) (S.MS U p.1 *ᵥ v p.2 x)‖
        ≤ del (S.e U) (S.e U') * (Real.sqrt (α p) * Real.sqrt (β p)) := by
    intro p
    refine overlap (S.e U) (S.e U') p.1 p.2 _ _ ?_ ?_
    · intro x hx
      have : u p.1 x = 0 := by
        funext d; simp [u, cst, hx]
      rw [this, mulVec_zero]
    · intro x y hy
      have : v p.2 (x + y) = sgn (p.2 ⬝ᵥ (S.e U' y).1) • v p.2 x := by
        funext d
        simp only [v, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have : cst (S.e U') s p.2 (x + y) = sgn (p.2 ⬝ᵥ (S.e U' y).1) * cst (S.e U') s p.2 x := by
          unfold cst
          rw [map_add, Prod.snd_add, Prod.fst_add, hy, add_zero, dotProduct_add, sgn_add]
          split
          · ring
          · ring
        rw [this, mul_assoc]
      rw [this, mulVec_smul]
  have hα : ∑ p, α p ≤ ∑ p, normSq (w p) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 : ∑ t, α (s, t) ≤ ∑ x, normSq (u s x) := by
      simp only [α]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun x _ => S.KT_P U' _
    refine h1.trans ?_
    have h2 : ∑ x, normSq (u s x) = ∑ t, normSq (S.KT U t *ᵥ w (s, t)) :=
      orth_s (S.e U) s (fun t => S.KT U t *ᵥ w (s, t))
    rw [h2]
    exact Finset.sum_le_sum fun t _ => KT_le S U t _
  have hβ : ∑ p, β p ≤ ∑ p, normSq (w' p) := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 : ∑ s, β (s, t) ≤ ∑ x, normSq (v t x) := by
      simp only [β]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun x _ => S.MS_P U _
    refine h1.trans ?_
    have h2 : ∑ x, normSq (v t x) = ∑ s, normSq (S.MS U' s *ᵥ w' (s, t)) :=
      orth_t (S.e U') t (fun s => S.MS U' s *ᵥ w' (s, t))
    rw [h2]
    exact Finset.sum_le_sum fun s _ => MS_le S U' s _
  rw [hexp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => hov p).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => Real.sqrt (α p))
    (fun p => Real.sqrt (β p))
  simp only [Real.sq_sqrt (hα0 _), Real.sq_sqrt (hβ0 _)] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hα) (Real.sqrt_le_sqrt hβ)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

noncomputable def ww (V : Matrix D (Bits (Fin N)) ℂ) (U : Ω) : G m × G m → D → ℂ :=
  fun p => (S.MS U p.1 * S.KT U p.2) *ᵥ (V *ᵥ cst (S.e U) p.1 p.2)

lemma main_bound (V : Matrix D (Bits (Fin N)) ℂ) (hV : Vᴴ * V = 1) (D0 : ℝ) (hD0 : 0 ≤ D0)
    (hD : ∀ U, ∑ U', del (S.e U) (S.e U') ≤ D0) :
    ∑ U, ∑ p, normSq (ww S V U p) ≤ D0 * Fintype.card (Bits (Fin N)) := by
  classical
  set A : Ω → ℝ := fun U => ∑ p, normSq (ww S V U p) with hA
  have hA0 : ∀ U, 0 ≤ A U := fun U => Finset.sum_nonneg fun _ _ => normSq_nonneg' _
  let φ : Bits (Fin N) × D → ℂ := fun q => V q.2 q.1
  have hφ : normSq φ = Fintype.card (Bits (Fin N)) := by
    have h1 : ∀ x : Bits (Fin N), normSq (fun d => V d x) = 1 := by
      intro x
      have h2 := congrFun (congrFun hV x) x
      rw [one_apply_eq] at h2
      have h3 : inner' (fun d => V d x) (fun d => V d x) = 1 := by
        rw [← h2]; rfl
      rw [inner'_self] at h3
      exact_mod_cast h3
    rw [sum_prod_fn]
    simp only [φ, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpair : ∀ U, inner' φ (Zs S U (ww S V U)) = (A U : ℂ) := by
    intro U
    have h1 : inner' φ (Zs S U (ww S V U))
        = ∑ s, ∑ t, inner' (V *ᵥ cst (S.e U) s t)
            ((S.MS U s * S.KT U t) *ᵥ ww S V U (s, t)) := by
      have sw : ∀ F : D → Bits (Fin N) → G m → G m → ℂ,
          ∑ d, ∑ x, ∑ s, ∑ t, F d x s t = ∑ s, ∑ t, ∑ d, ∑ x, F d x s t := by
        intro F
        calc ∑ d, ∑ x, ∑ s, ∑ t, F d x s t = ∑ d, ∑ s, ∑ t, ∑ x, F d x s t := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
          _ = ∑ s, ∑ d, ∑ t, ∑ x, F d x s t := Finset.sum_comm
          _ = ∑ s, ∑ t, ∑ d, ∑ x, F d x s t :=
              Finset.sum_congr rfl fun s _ => Finset.sum_comm
      unfold inner' Zs
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.mul_sum]
      rw [sw]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      have h2 : star ((V *ᵥ cst (S.e U) s t) d) = ∑ x, star (V d x) * cst (S.e U) s t x := by
        simp only [mulVec, dotProduct, star_sum, star_mul', star_cst]
      rw [h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [φ]; ring
    rw [h1, hA]
    simp only
    rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    have hh : (S.MS U s * S.KT U t)ᴴ = S.MS U s * S.KT U t := by
      rw [conjTranspose_mul, S.MS_h, S.KT_h, S.comm]
    have h3 := inner'_mulVec_left (S.MS U s * S.KT U t) (V *ᵥ cst (S.e U) s t)
      (ww S V U (s, t))
    rw [hh] at h3
    rw [← h3, ← inner'_self]
    rfl
  set T := ∑ U, A U with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun U _ => hA0 U
  set W := ∑ U, Zs S U (ww S V U) with hW
  have h1 : inner' φ W = (T : ℂ) := by
    rw [hW, inner'_sum_right, hT]
    push_cast
    exact Finset.sum_congr rfl fun U _ => hpair U
  have h2 : T ≤ Real.sqrt (normSq φ) * Real.sqrt (normSq W) := by
    have := norm_inner'_le φ W
    rwa [h1, Complex.norm_real, Real.norm_of_nonneg hT0] at this
  have h3 : normSq W ≤ D0 * T := by
    have e1 : normSq W = ‖inner' W W‖ := by
      rw [inner'_self, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg' _)]
    have e2 : inner' W W
        = ∑ U, ∑ U', inner' (Zs S U (ww S V U)) (Zs S U' (ww S V U')) := by
      conv_lhs => rw [hW]
      rw [inner'_sum_left]
      exact Finset.sum_congr rfl fun U _ => inner'_sum_right _ _ _
    have e3 : ‖inner' W W‖ ≤ ∑ U, ∑ U', del (S.e U) (S.e U') * ((A U + A U') / 2) := by
      rw [e2]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun U' _ => ?_)
      refine (cross_bound S U U' _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      change Real.sqrt (A U) * Real.sqrt (A U') ≤ _
      nlinarith [sq_nonneg (Real.sqrt (A U) - Real.sqrt (A U')), Real.sq_sqrt (hA0 U),
        Real.sq_sqrt (hA0 U')]
    have e4 : ∑ U, ∑ U', del (S.e U) (S.e U') * ((A U + A U') / 2)
        = ∑ U, A U * ∑ U', del (S.e U) (S.e U') := by
      have f1 : ∑ U, ∑ U', del (S.e U) (S.e U') * A U'
          = ∑ U, ∑ U', del (S.e U) (S.e U') * A U := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun U' _ => ?_
        rw [del_symm]
      have f2 : ∀ U U', del (S.e U) (S.e U') * ((A U + A U') / 2)
          = (del (S.e U) (S.e U') * A U + del (S.e U) (S.e U') * A U') / 2 := by
        intros; ring
      simp only [f2, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [f1]
      have f3 : ∑ U, ∑ U', del (S.e U) (S.e U') * A U
          = ∑ U, A U * ∑ U', del (S.e U) (S.e U') := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [← Finset.sum_mul, mul_comm]
      rw [f3]; ring
    rw [e1]
    refine e3.trans (e4.le.trans ?_)
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun U _ => ?_
    rw [mul_comm D0]
    exact mul_le_mul_of_nonneg_left (hD U) (hA0 U)
  rw [← hφ]
  rcases hT0.eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg hD0 (normSq_nonneg' _)
  · have h4 : T ^ 2 ≤ normSq φ * (D0 * T) := by
      have := pow_le_pow_left₀ hT0 h2 2
      rw [mul_pow, Real.sq_sqrt (normSq_nonneg' _), Real.sq_sqrt (normSq_nonneg' _)] at this
      exact this.trans (mul_le_mul_of_nonneg_left h3 (normSq_nonneg' _))
    nlinarith

end main

end QubitTracking.Dev.Q713Core
end

section
/-! Coset monogamy: instantiation of the abstract bound. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace QubitTracking.Dev.Q713Game

open QubitTracking.Dev.F45 QubitTracking.Dev.Q713Core

/-! ### effects, their Fourier transforms -/

section effects

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def Ob (P : Matrix I I ℂ) : Matrix I I ℂ := 1 - (P + P)

lemma Ob_herm {P : Matrix I I ℂ} (hP : IsEffect P) : (Ob P)ᴴ = Ob P := by
  unfold Ob
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_add, hP.1.isHermitian.eq]

lemma Ob_contr {P : Matrix I I ℂ} (hP : IsEffect P) (f : I → ℂ) :
    normSq (Ob P *ᵥ f) ≤ normSq f := by
  have hPh : Pᴴ = P := hP.1.isHermitian.eq
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hpsd : (P - P * P).PosSemidef := by
    have h1 := hP.2.mul_mul_conjTranspose_same P
    have h2 := hP.1.mul_mul_conjTranspose_same (1 - P)
    rw [hPh] at h1
    rw [hQh] at h2
    have e : P - P * P = P * (1 - P) * P + (1 - P) * P * (1 - P) := by
      noncomm_ring
    rw [e]; exact h1.add h2
  have h0 := hpsd.re_dotProduct_nonneg f
  have e : (Ob P)ᴴ * Ob P
      = 1 - ((P - P * P) + (P - P * P) + (P - P * P) + (P - P * P)) := by
    rw [Ob_herm hP]; unfold Ob; noncomm_ring
  have h1 : inner' (Ob P *ᵥ f) (Ob P *ᵥ f)
      = inner' f (((Ob P)ᴴ * Ob P) *ᵥ f) := by
    rw [inner'_mulVec_left, mulVec_mulVec]
  rw [inner'_self, e, sub_mulVec, one_mulVec, add_mulVec, add_mulVec, add_mulVec] at h1
  have h2 : inner' f (f - ((P - P * P) *ᵥ f + (P - P * P) *ᵥ f + (P - P * P) *ᵥ f
        + (P - P * P) *ᵥ f))
      = (normSq f : ℂ) - 4 * (star f ⬝ᵥ ((P - P * P) *ᵥ f)) := by
    rw [← inner'_self]
    show star f ⬝ᵥ _ = star f ⬝ᵥ f - _
    rw [dotProduct_sub, dotProduct_add, dotProduct_add, dotProduct_add]
    ring
  rw [h2] at h1
  have h3 := congrArg Complex.re h1
  rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, Complex.mul_re] at h3
  have h4 : (4 : ℂ).re = 4 := by norm_num
  have h5 : (4 : ℂ).im = 0 := by norm_num
  rw [h4, h5, zero_mul, sub_zero] at h3
  have h6 : 0 ≤ (star f ⬝ᵥ ((P - P * P) *ᵥ f)).re := h0
  linarith

variable {N : ℕ}

noncomputable def Mx (O : Bits (Fin N) → Matrix I I ℂ) (v : Bits (Fin N)) : Matrix I I ℂ :=
  ((2 : ℂ) ^ N)⁻¹ • ∑ r, sgn (r ⬝ᵥ v) • O r

lemma Mx_herm (O : Bits (Fin N) → Matrix I I ℂ) (hO : ∀ r, (O r)ᴴ = O r) (v : Bits (Fin N)) :
    (Mx O v)ᴴ = Mx O v := by
  unfold Mx
  rw [conjTranspose_smul, conjTranspose_sum]
  have : star (((2 : ℂ) ^ N)⁻¹) = ((2 : ℂ) ^ N)⁻¹ := by simp
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [conjTranspose_smul, hO, star_sgn']

lemma Mx_parseval (O : Bits (Fin N) → Matrix I I ℂ)
    (hO : ∀ r f, normSq (O r *ᵥ f) ≤ normSq f) (f : I → ℂ) :
    ∑ v, normSq (Mx O v *ᵥ f) ≤ normSq f := by
  have h1 : ∀ v, normSq (Mx O v *ᵥ f)
      = (((2:ℝ) ^ N)⁻¹) ^ 2 * ∑ i, Complex.normSq (∑ r, sgn (r ⬝ᵥ v) * (O r *ᵥ f) i) := by
    intro v
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Mx O v *ᵥ f) i = ((2 : ℂ) ^ N)⁻¹ * ∑ r, sgn (r ⬝ᵥ v) * (O r *ᵥ f) i := by
      unfold Mx
      rw [smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [this, Complex.normSq_mul]
    congr 1
    have : ((2 : ℂ) ^ N)⁻¹ = ((((2:ℝ) ^ N)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.normSq_ofReal, sq]
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ i, ∑ v : Bits (Fin N), Complex.normSq (∑ r, sgn (r ⬝ᵥ v) * (O r *ᵥ f) i)
      = 2 ^ N * ∑ r, Complex.normSq ((O r *ᵥ f) i) :=
    fun i => parseval (m := N) (fun r => (O r *ᵥ f) i)
  simp only [h2]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∑ r : Bits (Fin N), ∑ i, Complex.normSq ((O r *ᵥ f) i) ≤ 2 ^ N * normSq f := by
    refine (Finset.sum_le_sum fun r _ => hO r f).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_G_real (m := N)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
    (by positivity)).trans (le_of_eq ?_)
  field_simp

end effects

section kron

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

lemma normSq_kron_left (M : Matrix L L ℂ) (f : L × R → ℂ) :
    normSq ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ f) = ∑ y, normSq (M *ᵥ fun x => f (x, y)) := by
  unfold normSq
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp [kroneckerMap_apply, one_apply]

lemma normSq_kron_right (M : Matrix R R ℂ) (f : L × R → ℂ) :
    normSq (((1 : Matrix L L ℂ) ⊗ₖ M) *ᵥ f) = ∑ x, normSq (M *ᵥ fun y => f (x, y)) := by
  unfold normSq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp [kroneckerMap_apply, one_apply]

end kron

/-! ### adapted coordinates -/

section coords

variable {m : ℕ}

abbrev GLm (m : ℕ) := GL (Fin (m + m)) (ZMod 2)

def eU (U : GLm m) : Bits (Fin (m + m)) ≃ₗ[ZMod 2] G m × G m where
  toFun x := (fun j => (Ui U *ᵥ x) (Fin.castAdd m j), fun j => (Ui U *ᵥ x) (Fin.natAdd m j))
  invFun p := Um U *ᵥ Fin.append p.1 p.2
  map_add' x y := by
    ext j <;> simp [mulVec_add]
  map_smul' c x := by
    ext j <;> simp [mulVec_smul]
  left_inv x := by
    have : Fin.append (fun j => (Ui U *ᵥ x) (Fin.castAdd m j))
        (fun j => (Ui U *ᵥ x) (Fin.natAdd m j)) = Ui U *ᵥ x := Fin.append_castAdd_natAdd
    simp only [this, Um_mulVec_Ui]
  right_inv p := by
    ext j <;> simp only [Ui_mulVec_Um, Fin.append_left, Fin.append_right]

lemma eU_symm_apply (U : GLm m) (p : G m × G m) :
    (eU U).symm p = Um U *ᵥ Fin.append p.1 p.2 := rfl

lemma eU_snd (U : GLm m) (x : Bits (Fin (m + m))) (j : Fin m) :
    (eU U x).2 j = (Ui U *ᵥ x) (Fin.natAdd m j) := rfl

lemma eU_fst (U : GLm m) (x : Bits (Fin (m + m))) (j : Fin m) :
    (eU U x).1 j = (Ui U *ᵥ x) (Fin.castAdd m j) := rfl

lemma mem_iff (U : GLm m) (x : Bits (Fin (m + m))) :
    x ∈ colSpan U m ↔ (eU U x).2 = 0 := by
  rw [mem_colSpan_iff]
  constructor
  · intro h; funext j
    exact h _ (by simp)
  · intro h i hi
    have h2 : (i : ℕ) - m < m := by omega
    have := congrFun h ⟨(i : ℕ) - m, h2⟩
    rw [eU_snd] at this
    have e : Fin.natAdd m ⟨(i : ℕ) - m, h2⟩ = i := by
      ext; simp; omega
    rwa [e] at this

noncomputable def sig (U : GLm m) (s : G m) : Bits (Fin (m + m)) := (eU U).symm (0, s)

noncomputable def tau (U : GLm m) (t : G m) : Bits (Fin (m + m)) := (Ui U)ᵀ *ᵥ Fin.append t 0

lemma e_sig (U : GLm m) (s : G m) : eU U (sig U s) = (0, s) := by
  unfold sig; exact (eU U).apply_symm_apply _

lemma sig_inj (U : GLm m) : Function.Injective (sig U) := by
  intro a b h
  exact (Prod.ext_iff.1 ((eU U).symm.injective h)).2

lemma UmT_tau (U : GLm m) (t : G m) : (Um U)ᵀ *ᵥ tau U t = Fin.append t 0 := by
  unfold tau
  rw [mulVec_mulVec, ← transpose_mul, Ui_mul, transpose_one, one_mulVec]

lemma tau_inj (U : GLm m) : Function.Injective (tau U) := by
  intro a b h
  have := congrArg (fun v => (Um U)ᵀ *ᵥ v) h
  simp only [UmT_tau] at this
  funext j
  have := congrFun this (Fin.castAdd m j)
  simpa using this

lemma canA_eq (U : GLm m) (s : Bits (Fin (m + m))) :
    canA U m s = sig U (eU U s).2 := by
  unfold canA sig
  rw [eU_symm_apply]
  show Um U *ᵥ _ = Um U *ᵥ _
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · rw [Fin.append_right, eU_snd, if_neg (by simp)]
    rfl

lemma canPerp_eq (U : GLm m) (s : Bits (Fin (m + m))) :
    canPerp U m s = tau U (fun j => ((Um U)ᵀ *ᵥ s) (Fin.castAdd m j)) := by
  unfold canPerp tau
  show (Ui U)ᵀ *ᵥ _ = (Ui U)ᵀ *ᵥ _
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, if_pos (by simp)]
    rfl
  · rw [Fin.append_right, if_neg (by simp)]
    rfl

lemma csA_eq (U : GLm m) : csA U m = Finset.univ.image (sig U) := by
  unfold csA
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (canA_eq U s).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨sig U s, by rw [canA_eq, e_sig]⟩

lemma csPerp_eq (U : GLm m) : csPerp U m = Finset.univ.image (tau U) := by
  unfold csPerp
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (canPerp_eq U s).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨tau U t, ?_⟩
    rw [canPerp_eq]
    congr 1
    funext j
    rw [UmT_tau, Fin.append_left]

lemma card_G (m : ℕ) : Fintype.card (G m) = 2 ^ m := by
  simp [G, ZMod.card]

lemma card_colSpan (U : GLm m) : Nat.card (colSpan U m) = 2 ^ m := by
  have : colSpan U m ≃ G m :=
    { toFun := fun x => (eU U x.1).1
      invFun := fun y => ⟨(eU U).symm (y, 0), by
        rw [mem_iff, LinearEquiv.apply_symm_apply]⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rw [mem_iff] at hx
        apply Subtype.ext
        apply (eU U).injective
        dsimp only
        rw [LinearEquiv.apply_symm_apply]
        exact Prod.ext rfl hx.symm
      right_inv := by
        intro y
        simp }
  rw [Nat.card_congr this, Nat.card_eq_fintype_card, card_G]

lemma cosetState_eq (U : GLm m) (s t : G m) :
    cosetState (colSpan U m) (sig U s) (tau U t) = cst (eU U) s t := by
  funext z
  unfold cosetState cst
  have hc : (z - sig U s ∈ colSpan U m) ↔ (eU U z).2 = s := by
    rw [mem_iff, map_sub, Prod.snd_sub, e_sig, sub_eq_zero]
  by_cases h : (eU U z).2 = s
  · rw [if_pos (hc.2 h), if_pos h]
    congr 1
    · unfold kap
      rw [card_colSpan]
      have : Real.sqrt ((2 ^ m : ℕ) : ℝ) = Real.sqrt 2 ^ m := by
        have h2 : ((2 ^ m : ℕ) : ℝ) = (Real.sqrt 2 ^ m) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
          push_cast; ring
        rw [h2, Real.sqrt_sq (by positivity)]
      rw [this]; push_cast; rfl
    · congr 1
      unfold tau
      rw [dotProduct_mulVec, vecMul_transpose]
      have h1 : ∀ j : Fin m, (Ui U *ᵥ (z - sig U s)) (Fin.castAdd m j) = (eU U z).1 j := by
        intro j
        rw [← eU_fst, map_sub, Prod.fst_sub, e_sig]
        simp
      unfold dotProduct
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, h1, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]

/-! ### counting -/

noncomputable def cnt (x : Bits (Fin (m + m))) : ℕ :=
  (Finset.univ.filter fun U : GLm m => (eU U x).2 = 0).card

lemma exists_dot (x y : Bits (Fin (m + m))) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : Bits (Fin (m + m)), f ⬝ᵥ x = 1 ∧ f ⬝ᵥ y = 1 := by
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  by_cases h : ∃ i, x i = 1 ∧ y i = 1
  · obtain ⟨i, h1, h2⟩ := h
    exact ⟨Pi.single i 1, by simp [h1], by simp [h2]⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
    have hi1 : x i = 1 := one _ hi
    have hj1 : y j = 1 := one _ hj
    have hyi : y i = 0 := by
      by_contra hc; exact h ⟨i, hi1, one _ hc⟩
    have hxj : x j = 0 := by
      by_contra hc; exact h ⟨j, one _ hc, hj1⟩
    exact ⟨Pi.single i 1 + Pi.single j 1, by simp [add_dotProduct, hi1, hxj],
      by simp [add_dotProduct, hyi, hj1]⟩

lemma exists_GL (x y : Bits (Fin (m + m))) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : GLm m, Um g *ᵥ x = y := by
  by_cases hxy : x = y
  · exact ⟨1, by simp [Um, hxy]⟩
  obtain ⟨f, h1, h2⟩ := exists_dot x y hx hy
  set M : Matrix (Fin (m + m)) (Fin (m + m)) (ZMod 2) := vecMulVec (y - x) f with hM
  have hf : f ⬝ᵥ (y - x) = 0 := by rw [dotProduct_sub, h1, h2, sub_self]
  have hMM : M * M = 0 := by
    rw [hM, vecMulVec_mul_vecMulVec, hf, zero_smul]
    ext; simp [vecMulVec_apply]
  have h2M : M + M = 0 := by
    ext i j
    exact CharTwo.add_self_eq_zero _
  have hg : (1 + M) * (1 + M) = 1 := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hMM, add_zero, add_assoc, h2M,
      add_zero]
  refine ⟨⟨1 + M, 1 + M, hg, hg⟩, ?_⟩
  show (1 + M) *ᵥ x = y
  rw [add_mulVec, one_mulVec]
  have : M *ᵥ x = y - x := by
    funext i
    rw [hM]
    simp only [mulVec, dotProduct, vecMulVec_apply, mul_assoc]
    rw [← Finset.mul_sum]
    have : ∑ j, f j * x j = 1 := h1
    rw [this, mul_one]
  rw [this]; abel

lemma cnt_eq (x y : Bits (Fin (m + m))) (hx : x ≠ 0) (hy : y ≠ 0) : cnt x = cnt y := by
  obtain ⟨g, hg⟩ := exists_GL x y hx hy
  unfold cnt
  have key : ∀ U : GLm m, (eU (g * U) y).2 = (eU U x).2 := by
    intro U
    have : Ui (g * U) *ᵥ y = Ui U *ᵥ x := by
      have h1 : Ui (g * U) = Ui U * Ui g := by
        unfold Ui; rw [_root_.mul_inv_rev, Units.val_mul]
      rw [h1, ← mulVec_mulVec, ← hg, Ui_mulVec_Um]
    funext j
    rw [eU_snd, eU_snd, this]
  refine Finset.card_equiv (Equiv.mulLeft g) fun U => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, key]

lemma card_filter_mem (U : GLm m) :
    (Finset.univ.filter fun x : Bits (Fin (m + m)) => (eU U x).2 = 0).card = 2 ^ m := by
  have : (Finset.univ.filter fun x : Bits (Fin (m + m)) => (eU U x).2 = 0)
      = Finset.univ.image (fun y : G m => (eU U).symm (y, 0)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨(eU U x).1, ?_⟩
      rw [LinearEquiv.symm_apply_eq]
      exact Prod.ext rfl h.symm
    · rintro ⟨y, rfl⟩
      simp
  rw [this, Finset.card_image_of_injective, Finset.card_univ, card_G]
  intro a b h
  exact (Prod.ext_iff.1 ((eU U).symm.injective h)).1

lemma cnt_bound (x : Bits (Fin (m + m))) (hx : x ≠ 0) :
    (cnt x : ℝ) * (2 ^ m + 1) = Fintype.card (GLm m) := by
  have hsum : ∑ y : Bits (Fin (m + m)), cnt y = Fintype.card (GLm m) * 2 ^ m := by
    unfold cnt
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [← Finset.card_filter, card_filter_mem, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have h0 : cnt (0 : Bits (Fin (m + m))) = Fintype.card (GLm m) := by
    unfold cnt
    rw [Finset.filter_true_of_mem, Finset.card_univ]
    intro U _
    rw [map_zero]; rfl
  have hsplit : ∑ y : Bits (Fin (m + m)), cnt y
      = Fintype.card (GLm m) + (2 ^ (m + m) - 1) * cnt x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Bits (Fin (m + m)))), h0]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => cnt x), Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · congr 2
      simp [ZMod.card]
    · intro y hy
      exact cnt_eq y x (Finset.mem_erase.1 hy).1 hx
  have hm : m ≠ 0 := by
    intro h
    apply hx
    funext i
    exact absurd i.isLt (by omega)
  have h2 : (2:ℝ) ^ m - 1 ≠ 0 := by
    have : (1:ℝ) < 2 ^ m := one_lt_pow₀ (by norm_num) hm
    linarith
  have h3 := congrArg (fun k : ℕ => (k : ℝ)) (hsplit.symm.trans hsum)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one] at h3
  have h4 : ((2:ℝ) ^ m - 1) * ((cnt x : ℝ) * (2 ^ m + 1) - Fintype.card (GLm m)) = 0 := by
    rw [pow_add] at h3
    linear_combination h3
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h h2
  · linarith

lemma sum_kk (U : GLm m) :
    ∑ U' : GLm m, (kk (eU U) (eU U') : ℝ) ≤ 2 * Fintype.card (GLm m) := by
  set S := Finset.univ.filter (fun x : Bits (Fin (m + m)) => (eU U x).2 = 0) with hS
  have h1 : ∑ U' : GLm m, kk (eU U) (eU U') = ∑ x ∈ S, cnt x := by
    have : ∀ U' : GLm m, kk (eU U) (eU U') = ∑ x ∈ S, if (eU U' x).2 = 0 then 1 else 0 := by
      intro U'
      unfold kk
      rw [← Finset.card_filter, hS, Finset.filter_filter]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold cnt
    rw [Finset.card_filter]
  have h2 : (∑ U' : GLm m, (kk (eU U) (eU U') : ℝ)) = ∑ x ∈ S, (cnt x : ℝ) := by
    exact_mod_cast h1
  rw [h2]
  have h0S : (0 : Bits (Fin (m + m))) ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [map_zero]; rfl⟩
  rw [← Finset.add_sum_erase _ _ h0S, two_mul]
  refine add_le_add ?_ ?_
  · rw [Nat.cast_le]
    exact Finset.card_le_univ _
  · have hb : ∀ x ∈ S.erase 0, (cnt x : ℝ) ≤ Fintype.card (GLm m) / (2 ^ m + 1) := by
      intro x hx
      rw [le_div_iff₀ (by positivity)]
      exact (cnt_bound x (Finset.mem_erase.1 hx).1).le
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((S.erase 0).card : ℝ) ≤ 2 ^ m + 1 := by
      have h3 : (S.erase 0).card ≤ 2 ^ m := by
        refine (Finset.card_erase_le).trans (le_of_eq ?_)
        rw [hS]; exact card_filter_mem U
      have h4 : ((S.erase 0).card : ℝ) ≤ 2 ^ m := by exact_mod_cast h3
      linarith
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq ?_)
    field_simp

lemma sum_del (U : GLm m) :
    ∑ U' : GLm m, del (eU U) (eU U') ≤ Fintype.card (GLm m) * Real.sqrt (2 / 2 ^ m) := by
  unfold del
  refine (sum_sqrt_le _ _ (fun _ => by positivity)).trans ?_
  have h1 : (Real.sqrt ((Fintype.card (GLm m) : ℝ) ^ 2 * (2 / 2 ^ m)))
      = Fintype.card (GLm m) * Real.sqrt (2 / 2 ^ m) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [← h1]
  refine Real.sqrt_le_sqrt ?_
  rw [← Finset.sum_div, Finset.card_univ]
  have := sum_kk U
  have h2 : (∑ U' : GLm m, (kk (eU U) (eU U') : ℝ)) / 2 ^ m
      ≤ (2 * Fintype.card (GLm m)) / 2 ^ m := by gcongr
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  ring

end coords

/-! ### the game -/

section game

variable {m : ℕ} {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

lemma outcome_sum (P : Matrix L L ℂ) (Q : Matrix R R ℂ) (c : ZMod 2) :
    (∑ bl : ZMod 2, ∑ br : ZMod 2,
      if bl + br = c then outcomeEffect P bl ⊗ₖ outcomeEffect Q br else 0)
      = (2 : ℂ)⁻¹ • (1 + sgn c • (Ob P ⊗ₖ Ob Q)) := by
  have h2 : ∀ f : ZMod 2 → Matrix (L × R) (L × R) ℂ, ∑ b, f b = f 0 + f 1 :=
    fun f => Fin.sum_univ_two f
  have h00 : (0 : ZMod 2) + 0 = 0 := rfl
  have h01 : (0 : ZMod 2) + 1 = 1 := rfl
  have h10 : (1 : ZMod 2) + 0 = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have n1 : (0 : ZMod 2) ≠ 1 := by decide
  have n2 : (1 : ZMod 2) ≠ 0 := by decide
  have e0 : ∀ {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ),
      outcomeEffect M 0 = 1 - M := fun M => if_neg n1
  have e1 : ∀ {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ),
      outcomeEffect M 1 = M := fun M => if_pos rfl
  rcases zmod2_cases c with rfl | rfl
  · simp only [h2, h00, h01, h10, h11, if_true, if_neg n1, if_neg n2, e0, e1, sgn_zero]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, kroneckerMap_apply, Ob,
      Matrix.sub_apply, one_apply, Prod.mk.injEq, ite_and, smul_eq_mul]
    split_ifs <;> ring
  · simp only [h2, h00, h01, h10, h11, if_true, if_neg n1, if_neg n2, e0, e1, sgn_one]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, kroneckerMap_apply, Ob,
      Matrix.sub_apply, one_apply, Prod.mk.injEq, ite_and, smul_eq_mul]
    split_ifs <;> ring

lemma card_bits' (N : ℕ) : Fintype.card (Bits (Fin N)) = 2 ^ N := by
  simp [ZMod.card]

lemma Mx_kron (O : Bits (Fin (m + m)) → Matrix L L ℂ) (O' : Bits (Fin (m + m)) → Matrix R R ℂ)
    (s t : Bits (Fin (m + m))) :
    ((Fintype.card (Bits (Fin (m + m)) × Bits (Fin (m + m))) : ℂ))⁻¹ •
        ∑ r : Bits (Fin (m + m)) × Bits (Fin (m + m)),
          (sgn (r.1 ⬝ᵥ s) * sgn (r.2 ⬝ᵥ t)) • (O r.1 ⊗ₖ O' r.2)
      = (Mx O s ⊗ₖ (1 : Matrix R R ℂ)) * ((1 : Matrix L L ℂ) ⊗ₖ Mx O' t) := by
  rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  unfold Mx
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply, smul_eq_mul]
  rw [Fintype.card_prod, card_bits']
  have : ∀ x y z w : ℂ, x * y * (z * w) = (x * z) * (y * w) := by intros; ring
  rw [this, Finset.sum_mul_sum, Fintype.sum_prod_type]
  push_cast
  rw [mul_inv]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma round_value (PL : Bits (Fin (m + m)) → Matrix L L ℂ)
    (PR : Bits (Fin (m + m)) → Matrix R R ℂ) (ψ : L × R → ℂ) (hψ : normSq ψ = 1)
    (s t : Bits (Fin (m + m))) :
    (avg fun r : Bits (Fin (m + m)) × Bits (Fin (m + m)) =>
      ∑ bl : ZMod 2, ∑ br : ZMod 2,
        if bl + br = r.1 ⬝ᵥ s + r.2 ⬝ᵥ t then
          (inner' ψ (kroneckerMap (· * ·) (outcomeEffect (PL r.1) bl)
            (outcomeEffect (PR r.2) br) *ᵥ ψ)).re
        else 0)
      = 1 / 2 + 1 / 2 * (inner' ψ
          (((Mx (fun r => Ob (PL r)) s ⊗ₖ (1 : Matrix R R ℂ)) *
            ((1 : Matrix L L ℂ) ⊗ₖ Mx (fun r => Ob (PR r)) t)) *ᵥ ψ)).re := by
  set K : Bits (Fin (m + m)) × Bits (Fin (m + m)) → Matrix (L × R) (L × R) ℂ :=
    fun r => (sgn (r.1 ⬝ᵥ s) * sgn (r.2 ⬝ᵥ t)) • (Ob (PL r.1) ⊗ₖ Ob (PR r.2)) with hK
  have h1 : ∀ r : Bits (Fin (m + m)) × Bits (Fin (m + m)),
      (∑ bl : ZMod 2, ∑ br : ZMod 2,
        if bl + br = r.1 ⬝ᵥ s + r.2 ⬝ᵥ t then
          (inner' ψ (kroneckerMap (· * ·) (outcomeEffect (PL r.1) bl)
            (outcomeEffect (PR r.2) br) *ᵥ ψ)).re
        else 0)
      = 1 / 2 + 1 / 2 * (inner' ψ (K r *ᵥ ψ)).re := by
    intro r
    have hif : ∀ (p : Prop) [Decidable p] (M : Matrix (L × R) (L × R) ℂ),
        (if p then (inner' ψ (M *ᵥ ψ)).re else 0)
          = (inner' ψ ((if p then M else 0) *ᵥ ψ)).re := by
      intro p _ M
      split
      · rfl
      · simp [inner']
    simp only [hif]
    simp only [← Complex.re_sum, ← inner'_sum_right, ← sum_mulVec]
    rw [outcome_sum, sgn_add]
    have : inner' ψ (((2 : ℂ)⁻¹ • (1 + K r)) *ᵥ ψ)
        = (2 : ℂ)⁻¹ * (1 + inner' ψ (K r *ᵥ ψ)) := by
      show star ψ ⬝ᵥ _ = _
      rw [smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
      have : star ψ ⬝ᵥ ψ = 1 := by
        show inner' ψ ψ = 1
        rw [inner'_self, hψ, Complex.ofReal_one]
      rw [this]; rfl
    refine (congrArg Complex.re this).trans ?_
    have h2 : (2 : ℂ)⁻¹ = ((1/2 : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
    ring
  simp only [h1]
  rw [← Mx_kron]
  unfold avg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : (inner' ψ ((((Fintype.card (Bits (Fin (m + m)) × Bits (Fin (m + m))) : ℂ))⁻¹ •
        ∑ r, K r) *ᵥ ψ)).re
      = ((Fintype.card (Bits (Fin (m + m)) × Bits (Fin (m + m))) : ℝ))⁻¹ *
          ∑ r, (inner' ψ (K r *ᵥ ψ)).re := by
    have : inner' ψ ((((Fintype.card (Bits (Fin (m + m)) × Bits (Fin (m + m))) : ℂ))⁻¹ •
          ∑ r, K r) *ᵥ ψ)
        = ((((Fintype.card (Bits (Fin (m + m)) × Bits (Fin (m + m))) : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ r, inner' ψ (K r *ᵥ ψ) := by
      rw [smul_mulVec, sum_mulVec]
      show star ψ ⬝ᵥ _ = _
      rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
      push_cast
      rfl
    rw [this, Complex.re_ofReal_mul, Complex.re_sum]
  rw [show (∑ r : Bits (Fin (m + m)) × Bits (Fin (m + m)),
      (sgn (r.1 ⬝ᵥ s) * sgn (r.2 ⬝ᵥ t)) • (Ob (PL r.1) ⊗ₖ Ob (PR r.2))) = ∑ r, K r from rfl, h3]
  have hc : (Fintype.card (Bits (Fin (m + m)) × Bits (Fin (m + m))) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma avgOn_image {α β : Type*} [Fintype α] [DecidableEq β] (σ : α → β)
    (hσ : Function.Injective σ) (f : β → ℝ) :
    avgOn (Finset.univ.image σ) f = avg fun a => f (σ a) := by
  unfold avgOn avg
  rw [Finset.card_image_of_injective _ hσ, Finset.sum_image fun a _ b _ h => hσ h,
    Finset.card_univ]

lemma normSq_cst (e : Bits (Fin (m + m)) ≃ₗ[ZMod 2] G m × G m) (s t : G m) :
    normSq (cst e s t) = 1 := by
  have h := orth_s (D := Unit) e s (fun t' _ => if t' = t then 1 else 0)
  have h1 : ∀ x, (∑ t', cst e s t' x * (if t' = t then (1:ℂ) else 0)) = cst e s t x := by
    intro x
    simp
  simp only [h1] at h
  unfold normSq at h ⊢
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [h]
  simp [apply_ite Complex.normSq]

lemma normSq_iso {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (V : Matrix β α ℂ)
    (hV : Vᴴ * V = 1) (f : α → ℂ) : normSq (V *ᵥ f) = normSq f := by
  have h : inner' (V *ᵥ f) (V *ᵥ f) = inner' f f := by
    show star (V *ᵥ f) ⬝ᵥ (V *ᵥ f) = star f ⬝ᵥ f
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV, vecMul_one]
  rw [inner'_self, inner'_self] at h
  exact_mod_cast h

lemma win_bound (V : Matrix (L × R) (Bits (Fin (m + m))) ℂ) (hV : Vᴴ * V = 1)
    (PL : GLm m → Bits (Fin (m + m)) → Matrix L L ℂ)
    (PR : GLm m → Bits (Fin (m + m)) → Matrix R R ℂ)
    (hPL : ∀ U r, IsEffect (PL U r)) (hPR : ∀ U r, IsEffect (PR U r)) :
    cosetWinProb (m + m) V PL PR ≤ 1 / 2 + 1 / 2 * Real.sqrt (Real.sqrt (2 / 2 ^ m)) := by
  let ML : GLm m → Bits (Fin (m + m)) → Matrix L L ℂ := fun U => Mx (fun r => Ob (PL U r))
  let MR : GLm m → Bits (Fin (m + m)) → Matrix R R ℂ := fun U => Mx (fun r => Ob (PR U r))
  have hML : ∀ U v, (ML U v)ᴴ = ML U v := fun U v => Mx_herm _ (fun r => Ob_herm (hPL U r)) v
  have hMR : ∀ U v, (MR U v)ᴴ = MR U v := fun U v => Mx_herm _ (fun r => Ob_herm (hPR U r)) v
  let S : Setup (m + m) m (L × R) (GLm m) :=
    { e := eU
      MS := fun U s => ML U (sig U s) ⊗ₖ (1 : Matrix R R ℂ)
      KT := fun U t => (1 : Matrix L L ℂ) ⊗ₖ MR U (tau U t)
      MS_h := fun U s => by rw [conjTranspose_kronecker, hML, conjTranspose_one]
      KT_h := fun U t => by rw [conjTranspose_kronecker, hMR, conjTranspose_one]
      MS_P := fun U f => by
        simp only [normSq_kron_left]
        rw [Finset.sum_comm]
        have : normSq f = ∑ y, normSq (fun x => f (x, y)) := by
          unfold normSq
          rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [this]
        refine Finset.sum_le_sum fun y _ => ?_
        have h := Mx_parseval (fun r => Ob (PL U r)) (fun r g => Ob_contr (hPL U r) g)
          (fun x => f (x, y))
        refine le_trans ?_ h
        rw [← Finset.sum_image (f := fun v => normSq (ML U v *ᵥ fun x => f (x, y)))
          (g := sig U) (s := Finset.univ) (fun a _ b _ h => sig_inj U h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => normSq_nonneg' _)
      KT_P := fun U f => by
        simp only [normSq_kron_right]
        rw [Finset.sum_comm]
        have : normSq f = ∑ x, normSq (fun y => f (x, y)) := by
          unfold normSq
          rw [Fintype.sum_prod_type]
        rw [this]
        refine Finset.sum_le_sum fun x _ => ?_
        have h := Mx_parseval (fun r => Ob (PR U r)) (fun r g => Ob_contr (hPR U r) g)
          (fun y => f (x, y))
        refine le_trans ?_ h
        rw [← Finset.sum_image (f := fun v => normSq (MR U v *ᵥ fun y => f (x, y)))
          (g := tau U) (s := Finset.univ) (fun a _ b _ h => tau_inj U h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => normSq_nonneg' _)
      comm := fun U U' s t => by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_one, Matrix.one_mul] }
  have hmain := main_bound S V hV (Fintype.card (GLm m) * Real.sqrt (2 / 2 ^ m))
    (by positivity) (fun U => sum_del U)
  set X : GLm m → G m × G m → ℝ := fun U p =>
    (inner' (V *ᵥ cst (eU U) p.1 p.2) (ww S V U p)).re with hX
  set a : GLm m → G m × G m → ℝ := fun U p => normSq (ww S V U p) with ha
  have hXa : ∀ U p, X U p ≤ Real.sqrt (a U p) := by
    intro U p
    refine (Complex.re_le_norm _).trans ((norm_inner'_le _ _).trans (le_of_eq ?_))
    rw [normSq_iso V hV, normSq_cst, Real.sqrt_one, one_mul]
  have hwin : cosetWinProb (m + m) V PL PR
      = avg fun U : GLm m => avg fun s : G m => avg fun t : G m =>
          1 / 2 + 1 / 2 * X U (s, t) := by
    unfold cosetWinProb
    have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf]
    congr 1
    funext U
    rw [csA_eq, csPerp_eq, avgOn_image _ (sig_inj U)]
    congr 1
    funext s
    rw [avgOn_image _ (tau_inj U)]
    congr 1
    funext t
    rw [cosetState_eq]
    exact round_value (PL U) (PR U) _ (by rw [normSq_iso V hV, normSq_cst]) _ _
  rw [hwin]
  have hΩ : (0:ℝ) < Fintype.card (GLm m) := by exact_mod_cast Fintype.card_pos
  have hG : (0:ℝ) < Fintype.card (G m) := by exact_mod_cast Fintype.card_pos
  have havg : (avg fun U : GLm m => avg fun s : G m => avg fun t : G m =>
        1 / 2 + 1 / 2 * X U (s, t))
      = 1 / 2 + 1 / 2 * (((Fintype.card (GLm m) : ℝ) * (Fintype.card (G m)) ^ 2)⁻¹ *
          ∑ q : GLm m × (G m × G m), X q.1 q.2) := by
    unfold avg
    rw [Fintype.sum_prod_type (f := fun q : GLm m × (G m × G m) => X q.1 q.2)]
    have h1 : ∀ U : GLm m, ((Fintype.card (G m) : ℝ))⁻¹ * ∑ s : G m,
          ((Fintype.card (G m) : ℝ))⁻¹ * ∑ t : G m, (1 / 2 + 1 / 2 * X U (s, t))
        = 1 / 2 + 1 / 2 * (((Fintype.card (G m) : ℝ) ^ 2)⁻¹ * ∑ p, X U p) := by
      intro U
      rw [Fintype.sum_prod_type (f := fun p => X U p)]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      field_simp
    simp only [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp
  rw [havg]
  have hsum : ∑ q : GLm m × (G m × G m), X q.1 q.2
      ≤ ((Fintype.card (GLm m) : ℝ) * (Fintype.card (G m)) ^ 2) *
          Real.sqrt (Real.sqrt (2 / 2 ^ m)) := by
    refine (Finset.sum_le_sum fun q _ => hXa q.1 q.2).trans ?_
    refine (sum_sqrt_le _ _ (fun q => normSq_nonneg' _)).trans ?_
    have h1 : ∑ q : GLm m × (G m × G m), a q.1 q.2
        ≤ (Fintype.card (GLm m) * Real.sqrt (2 / 2 ^ m)) * (Fintype.card (G m)) ^ 2 := by
      rw [Fintype.sum_prod_type (f := fun q : GLm m × (G m × G m) => a q.1 q.2)]
      refine hmain.trans (le_of_eq ?_)
      congr 1
      rw [card_bits', card_G]
      push_cast; ring
    have h2 : ((Finset.univ : Finset (GLm m × (G m × G m))).card : ℝ)
        = (Fintype.card (GLm m) : ℝ) * (Fintype.card (G m)) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
      push_cast; ring
    rw [h2]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 (by positivity))).trans (le_of_eq ?_)
    have e : (Fintype.card (GLm m) : ℝ) * (Fintype.card (G m)) ^ 2 *
          ((Fintype.card (GLm m) * Real.sqrt (2 / 2 ^ m)) * (Fintype.card (G m)) ^ 2)
        = ((Fintype.card (GLm m) : ℝ) * (Fintype.card (G m)) ^ 2) ^ 2 *
          Real.sqrt (2 / 2 ^ m) := by ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hpos : (0:ℝ) < (Fintype.card (GLm m) : ℝ) * (Fintype.card (G m)) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)
  rw [inv_mul_cancel_left₀ hpos.ne'] at this
  linarith

end game

end QubitTracking.Dev.Q713Game
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713Game

lemma negligible_two_rpow :
    PPADSIS.SubexpSIS.Negligible (fun l : ℕ => (2 : ℝ) ^ (-(l : ℝ) / 8)) := by
  refine ⟨fun l => Real.rpow_nonneg (by norm_num) _, fun c hc => ?_⟩
  have hb : (0:ℝ) < Real.log 2 / 8 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c _ hb).comp
    tendsto_natCast_atTop_atTop
  have h' := h.eventually_le_const (show (0:ℝ) < 1 by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h'.and (Filter.eventually_ge_atTop 1))
  refine ⟨N, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := hN l hl
  have hl0 : (0:ℝ) < l := by exact_mod_cast h2
  have e : (2 : ℝ) ^ (-(l : ℝ) / 8) = Real.exp (-(Real.log 2 / 8) * l) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1; ring
  simp only [Function.comp_apply] at h1
  show (2 : ℝ) ^ (-(l : ℝ) / 8) ≤ (l : ℝ) ^ (-c)
  rw [e, Real.rpow_neg hl0.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hl0 _), mul_comm]
  exact h1

lemma final_arith (m : ℕ) :
    1 / 2 * Real.sqrt (Real.sqrt (2 / 2 ^ m)) ≤ (2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 8) := by
  have h1 : (2 : ℝ) / 2 ^ m = (2 : ℝ) ^ ((1 : ℝ) - m) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
  rw [h1, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity)]
  have h2 : (1:ℝ) / 2 = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; norm_num
  rw [h2, ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  linarith

end QubitTracking.Dev.Q713Game

namespace QubitTracking

theorem chk_theorem_6_2 (n : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hnl : ∀ l, l ≤ n l ∧ Even (n l)) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ (l : ℕ) (L R : Type) [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
        (V : Matrix (L × R) (Bits (Fin (n l))) ℂ), IsIsometry V →
        ∀ (PL : GL (Fin (n l)) (ZMod 2) → Bits (Fin (n l)) → Matrix L L ℂ)
          (PR : GL (Fin (n l)) (ZMod 2) → Bits (Fin (n l)) → Matrix R R ℂ),
          (∀ U r, IsEffect (PL U r)) → (∀ U r, IsEffect (PR U r)) →
          cosetWinProb (n l) V PL PR ≤ 1 / 2 + ν l := by
  refine ⟨_, Dev.Q713Game.negligible_two_rpow, ?_⟩
  intro l L R _ _ _ _ V hV PL PR hPL hPR
  have main : ∀ N : ℕ, Even N → l ≤ N →
      ∀ (V : Matrix (L × R) (Bits (Fin N)) ℂ), IsIsometry V →
      ∀ (PL : GL (Fin N) (ZMod 2) → Bits (Fin N) → Matrix L L ℂ)
        (PR : GL (Fin N) (ZMod 2) → Bits (Fin N) → Matrix R R ℂ),
        (∀ U r, IsEffect (PL U r)) → (∀ U r, IsEffect (PR U r)) →
        cosetWinProb N V PL PR ≤ 1 / 2 + (2 : ℝ) ^ (-(l : ℝ) / 8) := by
    intro N hN hl V hV PL PR hPL hPR
    obtain ⟨m, rfl⟩ := hN
    refine (Dev.Q713Game.win_bound V hV PL PR hPL hPR).trans (add_le_add le_rfl ?_)
    refine (Dev.Q713Game.final_arith m).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (l : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast hl
    linarith
  exact main (n l) (hnl l).2 (hnl l).1 V hV PL PR hPL hPR

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_theorem_6_2 := @QubitTracking.chk_theorem_6_2
