-- Prove2me | solution 1 for BPQMLDPC.corollary_31
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:08:09.921544+00:00
-- url     : https://prove2.me/submissions/062f5434-970a-4c52-9770-b5f810bc72fe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
import Definitions.hex_e2.hex_a0.Def_BPQMLDPC_Circuit
import Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder
import Definitions.hex_41.hex_90.Def_BPQMLDPC_Ensembles
import Theorems.hex_4a.hex_c6.Thm_BPQMLDPC_theorem_30


open BPQMLDPC
open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology


namespace L21

/-! ### Roots of unity -/

lemma rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [rou_eq, rou_eq, rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (prim q).pow_eq_one).symm

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [rou_eq, ZMod.val_zero, pow_zero]

lemma rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [rou_eq]
  intro h
  have hdvd := (prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- The additive character `j ↦ ω^{c j}`. -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, rou_add]

lemma sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this

lemma rou_norm (q : ℕ) [NeZero q] (k : ZMod q) : ‖rou q k‖ = 1 := by
  rw [rou_eq, norm_pow, (prim q).norm'_eq_one (NeZero.ne q), one_pow]

lemma rou_neg_mul (q : ℕ) [NeZero q] (k : ZMod q) : rou q (-k) * rou q k = 1 := by
  rw [← rou_add, neg_add_cancel, rou_zero]

lemma conj_rou (q : ℕ) [NeZero q] (k : ZMod q) : (starRingEnd ℂ) (rou q k) = rou q (-k) := by
  have h1 : (starRingEnd ℂ) (rou q k) * rou q k = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, rou_norm]; simp
  have h2 := rou_neg_mul q k
  have hne : rou q k ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; exact zero_ne_one h2
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma sqrtq_sq (q : ℕ) : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = q := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]; simp

lemma q_ne (q : ℕ) [NeZero q] : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)

/-! ### Coordinates of the Fourier vectors, of `Γ_j` and of the canonical states -/

lemma sum_fourier_apply (q : ℕ) [NeZero q] (f : ZMod q → ℂ) (a : ZMod q) :
    (∑ m : ZMod q, f m • fourierVec q m) a = ∑ m, f m * fourierFn q m a := by
  simp [fourierVec]

/-- The canonical PGM vector `|Γ_j⟩` is the computational basis vector `|j⟩`. -/
lemma gamma_apply (q : ℕ) [NeZero q] (j a : ZMod q) :
    (gammaVec q j) a = if a = j then 1 else 0 := by
  rw [gammaVec, sum_fourier_apply]
  have hterm : ∀ m : ZMod q, rou q (-(j * m)) / ((Real.sqrt q : ℝ) : ℂ) * fourierFn q m a =
      rou q ((a - j) * m) / q := by
    intro m
    rw [fourierFn, div_mul_div_comm, ← rou_add, sqrtq_sq]
    congr 2
    ring
  rw [Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.sum_div, sum_rou]
  by_cases h : a = j
  · subst h; simp [q_ne q]
  · have : a - j ≠ 0 := sub_ne_zero.mpr h
    simp [this, h]

/-- Coordinates of the canonical states: `ψ_u(a) = (1/q) Σ_m √λ_m ω^{(a-u)m}`. -/
lemma canon_apply (q : ℕ) [NeZero q] (lam : ZMod q → ℝ) (u a : ZMod q) :
    (canonState lam u) a =
      (1 / (q : ℂ)) * ∑ m : ZMod q, ((Real.sqrt (lam m) : ℝ) : ℂ) * rou q ((a - u) * m) := by
  rw [canonState, sum_fourier_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [fourierFn]
  have hs := sqrtq_sq q
  have hsne : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h, mul_zero] at hs; exact q_ne q hs.symm
  have : rou q ((a - u) * m) = rou q (-(u * m)) * rou q (a * m) := by
    rw [← rou_add]; congr 1; ring
  rw [this, div_mul_div_comm, hs]
  ring

/-- `s(λ) = (1/q) Σ_m √λ_m`. -/
noncomputable def sval (q : ℕ) [NeZero q] (lam : ZMod q → ℝ) : ℝ := (1 / (q : ℝ)) * ∑ m : ZMod q, Real.sqrt (lam m)

lemma canon_apply_self (q : ℕ) [NeZero q] (lam : ZMod q → ℝ) (u : ZMod q) :
    (canonState lam u) u = ((sval q lam : ℝ) : ℂ) := by
  rw [canon_apply, sval]
  simp [rou_zero]


/-! ### The shift unitary in the computational basis -/

lemma ketbra_apply {ι ι' : Type} (a : EuclideanSpace ℂ ι) (b : EuclideanSpace ℂ ι') (i : ι)
    (j : ι') : ketbra a b i j = a i * (starRingEnd ℂ) (b j) := rfl

lemma fourierVec_apply (q : ℕ) (m j : ZMod q) :
    (fourierVec q m) j = rou q (j * m) / ((Real.sqrt q : ℝ) : ℂ) := rfl

/-- `U_d` is the cyclic shift `|y⟩ ↦ |y + d⟩` of the computational basis. -/
lemma shiftU_apply (q : ℕ) [NeZero q] (d x y : ZMod q) :
    shiftU q d x y = if x = y + d then 1 else 0 := by
  have hterm : ∀ j : ZMod q, (rou q (-(d * j)) • ketbra (fourierVec q j) (fourierVec q j)) x y =
      rou q ((x - y - d) * j) / q := by
    intro j
    rw [Matrix.smul_apply, ketbra_apply, fourierVec_apply, fourierVec_apply, smul_eq_mul,
      map_div₀, conj_rou, Complex.conj_ofReal, div_mul_div_comm, sqrtq_sq, mul_div_assoc']
    congr 1
    rw [← rou_add, ← rou_add]
    congr 1
    ring
  rw [shiftU, Matrix.sum_apply, Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_div,
    sum_rou]
  by_cases h : x = y + d
  · rw [if_pos (by rw [h]; ring), if_pos h, div_self (q_ne q)]
  · rw [if_neg (fun h2 => h (by linear_combination h2)), if_neg h, zero_div]

lemma shiftU_conjTranspose (q : ℕ) [NeZero q] (d : ZMod q) : (shiftU q d)ᴴ = shiftU q (-d) := by
  ext x y
  rw [Matrix.conjTranspose_apply, shiftU_apply, shiftU_apply]
  by_cases h : y = x + d
  · rw [if_pos h, if_pos (by rw [h]; ring), star_one]
  · rw [if_neg h, if_neg (fun h2 => h (by rw [h2]; ring)), star_zero]

lemma shiftU_mul (q : ℕ) [NeZero q] (d e : ZMod q) :
    shiftU q d * shiftU q e = shiftU q (d + e) := by
  ext x y
  rw [Matrix.mul_apply, shiftU_apply]
  simp only [shiftU_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (y + e)]
  · simp only [if_true]
    by_cases h : x = y + e + d
    · rw [if_pos h, if_pos (by rw [h]; ring)]
    · rw [if_neg h, if_neg (fun h2 => h (by rw [h2]; ring))]
  · intro z _ hz
    rw [if_neg hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma shiftU_zero (q : ℕ) [NeZero q] : shiftU q 0 = 1 := by
  ext x y
  rw [shiftU_apply, Matrix.one_apply, add_zero]

lemma shiftU_unitary (q : ℕ) [NeZero q] (d : ZMod q) :
    shiftU q d * (shiftU q d)ᴴ = 1 ∧ (shiftU q d)ᴴ * shiftU q d = 1 := by
  rw [shiftU_conjTranspose, shiftU_mul, shiftU_mul, add_neg_cancel, neg_add_cancel, shiftU_zero]
  exact ⟨rfl, rfl⟩

/-- `W(u + d) = U_d W(u) U_d†` on the canonical states (Eq. (4)). -/
lemma pureDM_canon_shift (q : ℕ) [NeZero q] (lam : ZMod q → ℝ) (u d : ZMod q) :
    pureDM (canonState lam (u + d)) =
      shiftU q d * pureDM (canonState lam u) * (shiftU q d)ᴴ := by
  ext a b
  rw [shiftU_conjTranspose, Matrix.mul_apply]
  simp only [Matrix.mul_apply, shiftU_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (b - d)]
  · rw [if_pos (by ring), Finset.sum_eq_single (a - d)]
    · rw [if_pos (by ring)]
      simp only [pureDM, canon_apply, show a - d - u = a - (u + d) from by ring,
        show b - d - u = b - (u + d) from by ring]
    · intro z _ hz
      rw [if_neg (fun h => hz (by rw [h]; ring))]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [if_neg (fun h => hz (by rw [h]; ring))]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Tensor products of one-qudit operators -/

section PiKron

variable {K : Type} [Fintype K] [DecidableEq K] {q : ℕ}

lemma piKron_mul (A B : K → Matrix (ZMod q) (ZMod q) ℂ) [NeZero q] :
    piKron (α := fun _ => ZMod q) A * piKron (α := fun _ => ZMod q) B =
      piKron (α := fun _ => ZMod q) (fun k => A k * B k) := by
  ext x y
  simp only [piKron, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma piKron_conjTranspose (A : K → Matrix (ZMod q) (ZMod q) ℂ) :
    (piKron (α := fun _ => ZMod q) A)ᴴ = piKron (α := fun _ => ZMod q) (fun k => (A k)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, piKron, star_prod]

lemma piKron_one [NeZero q] :
    piKron (α := fun _ => ZMod q) (fun _ : K => (1 : Matrix (ZMod q) (ZMod q) ℂ)) = 1 := by
  ext x y
  simp only [piKron, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg hk])

end PiKron

/-! ### Two-qudit gates in the computational basis -/

lemma tensorVec_apply {ι₁ ι₂ : Type} (a : EuclideanSpace ℂ ι₁) (b : EuclideanSpace ℂ ι₂)
    (x : ι₁ × ι₂) : (tensorVec a b) x = a x.1 * b x.2 := rfl

lemma fourier_pair (q : ℕ) [NeZero q] (m m' x y : ZMod q) :
    (fourierVec q m) x * (starRingEnd ℂ) ((fourierVec q m') y) =
      rou q (x * m - y * m') / q := by
  rw [fourierVec_apply, fourierVec_apply, map_div₀, conj_rou, Complex.conj_ofReal,
    div_mul_div_comm, sqrtq_sq, ← rou_add]
  congr 2
  ring

lemma sum_rou' (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) / q = if c = 0 then 1 else 0 := by
  rw [← Finset.sum_div, sum_rou]
  split_ifs
  · exact div_self (q_ne q)
  · exact zero_div _

/-- `U_{×a} |y⟩ = |a y⟩`. -/
lemma Umul_apply (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (x y : ZMod q) :
    Umul q (u : ZMod q) x y = if x = (u : ZMod q) * y then 1 else 0 := by
  have hterm : ∀ j : ZMod q, (ketbra (fourierVec q ((u : ZMod q)⁻¹ * j)) (fourierVec q j)) x y =
      rou q ((x * (u : ZMod q)⁻¹ - y) * j) / q := by
    intro j
    rw [ketbra_apply, fourier_pair]
    congr 2
    ring
  rw [Umul, Matrix.sum_apply, Finset.sum_congr rfl (fun j _ => hterm j), sum_rou']
  have hiff : x * (u : ZMod q)⁻¹ - y = 0 ↔ x = (u : ZMod q) * y := by
    rw [sub_eq_zero, ZMod.inv_coe_unit]
    constructor
    · intro h
      rw [← h, mul_comm x, ← mul_assoc, Units.mul_inv, one_mul]
    · intro h
      rw [h, mul_comm (u : ZMod q) y, mul_assoc, Units.mul_inv, mul_one]
  by_cases h : x = (u : ZMod q) * y
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h2 => h (hiff.mp h2)), if_neg h]

lemma Umul_neg_one_apply (q : ℕ) [NeZero q] (x y : ZMod q) :
    Umul q (-1) x y = if x = -1 * y then 1 else 0 := by
  have := Umul_apply q (-1) x y
  simpa using this

lemma UcheckTilde_apply (q : ℕ) [NeZero q] (a b c d : ZMod q) :
    UcheckTilde q (a, b) (c, d) = if c = a ∧ d = a - b then 1 else 0 := by
  have hterm : ∀ j j' : ZMod q,
      (ketbra (tensorVec (fourierVec q (j + j')) (fourierVec q (-j')))
        (tensorVec (fourierVec q j) (fourierVec q j'))) (a, b) (c, d) =
      (rou q ((a - c) * j) / q) * (rou q ((a - b - d) * j') / q) := by
    intro j j'
    rw [ketbra_apply, tensorVec_apply, tensorVec_apply, map_mul]
    have e : fourierVec q (j + j') a * fourierVec q (-j') b *
        ((starRingEnd ℂ) (fourierVec q j c) * (starRingEnd ℂ) (fourierVec q j' d)) =
        ((fourierVec q (j + j')) a * (starRingEnd ℂ) ((fourierVec q j) c)) *
        ((fourierVec q (-j')) b * (starRingEnd ℂ) ((fourierVec q j') d)) := by ring
    simp only at e ⊢
    rw [e, fourier_pair, fourier_pair, div_mul_div_comm, div_mul_div_comm, ← rou_add, ← rou_add]
    congr 2
    ring
  rw [UcheckTilde, Matrix.sum_apply]
  simp only [Matrix.sum_apply]
  simp only [hterm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_rou']
  have e1 : (a - c = 0) ↔ c = a := by rw [sub_eq_zero, eq_comm]
  have e2 : (a - b - d = 0) ↔ d = a - b := by rw [sub_eq_zero, eq_comm]
  simp only [e1, e2]
  by_cases h1 : c = a <;> by_cases h2 : d = a - b <;> simp [h1, h2]

lemma swap_mul_apply (q : ℕ) (M : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (a b : ZMod q) (y : ZMod q × ZMod q) [NeZero q] : (swapMat q * M) (a, b) y = M (b, a) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a)]
  · simp [swapMat]
  · intro z _ hz
    simp only [swapMat, Prod.swap_prod_mk]
    rw [if_neg hz, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Entries of the check-node unitary: `U^⊞ |c, d⟩ = ω^{-c b}/√q` summed over `b`, on `a = c - d`. -/
lemma Ucheck_apply (q : ℕ) [NeZero q] (a b c d : ZMod q) :
    Ucheck q (a, b) (c, d) = if d = c - a then rou q (-(c * b)) / ((Real.sqrt q : ℝ) : ℂ) else 0 := by
  rw [Ucheck, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (a, c)]
  · rw [swap_mul_apply, UcheckTilde_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      one_mul, Matrix.conjTranspose_apply]
    by_cases h : d = c - a
    · rw [if_pos ⟨rfl, h⟩, if_pos h, mul_one]
      simp only [dftMat, fourierFn]
      rw [star_div₀, Complex.star_def, conj_rou, Complex.conj_ofReal, mul_comm c b]
    · rw [if_neg (fun h2 => h h2.2), if_neg h, mul_zero]
  · rintro ⟨a', b'⟩ _ hne
    rw [swap_mul_apply, UcheckTilde_apply, Matrix.kroneckerMap_apply]
    by_cases ha : a = a'
    · subst ha
      have hb : b' ≠ c := fun h => hne (by rw [h])
      rw [if_neg (fun h2 => hb h2.1.symm), mul_zero]
    · rw [Matrix.one_apply_ne ha, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Covariance of `U^⊞`: `U^⊞ (U_u ⊗ U_v) = (U_{u-v} ⊗ F†U_uF) U^⊞`, in entries. -/
lemma Ucheck_cov (q : ℕ) [NeZero q] (a b c d u v : ZMod q) :
    Ucheck q (a, b) (c + u, d + v) = rou q (-(u * b)) * Ucheck q (a - u + v, b) (c, d) := by
  rw [Ucheck_apply, Ucheck_apply]
  by_cases h : d = c - (a - u + v)
  · rw [if_pos (by rw [h]; ring), if_pos h, mul_div_assoc', ← rou_add]
    congr 2
    ring
  · rw [if_neg (fun h2 => h (by linear_combination h2)), if_neg h, mul_zero]

lemma Uplus_apply (q : ℕ) [NeZero q] (a b c d : ZMod q) :
    Uplus q (a, b) (c, d) = if a = c ∧ b = d - a then 1 else 0 := by
  have hterm : ∀ j j' : ZMod q,
      (ketbra (tensorVec (fourierVec q (j + j')) (fourierVec q j'))
        (tensorVec (fourierVec q j) (fourierVec q j'))) (a, b) (c, d) =
      (rou q ((a - c) * j) / q) * (rou q ((a + b - d) * j') / q) := by
    intro j j'
    rw [ketbra_apply, tensorVec_apply, tensorVec_apply, map_mul]
    have e : fourierVec q (j + j') a * fourierVec q j' b *
        ((starRingEnd ℂ) (fourierVec q j c) * (starRingEnd ℂ) (fourierVec q j' d)) =
        ((fourierVec q (j + j')) a * (starRingEnd ℂ) ((fourierVec q j) c)) *
        ((fourierVec q j') b * (starRingEnd ℂ) ((fourierVec q j') d)) := by ring
    simp only at e ⊢
    rw [e, fourier_pair, fourier_pair, div_mul_div_comm, div_mul_div_comm, ← rou_add, ← rou_add]
    congr 2
    ring
  rw [Uplus, Matrix.sum_apply]
  simp only [Matrix.sum_apply]
  simp only [hterm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_rou']
  have e1 : (a - c = 0) ↔ a = c := sub_eq_zero
  have e2 : (a + b - d = 0) ↔ b = d - a := by
    constructor
    · intro h; linear_combination h
    · intro h; rw [h]; ring
  simp only [e1, e2]
  by_cases h1 : a = c <;> by_cases h2 : b = d - a <;> simp [h1, h2]

/-! ### The bit-node unitary: `U_{λ₁,λ₂}(U_u ⊗ U_u) = (U_u ⊗ I) U_{λ₁,λ₂}` -/

lemma proj_mul_proj (q : ℕ) [NeZero q] (j k : ZMod q) :
    ketbra (fourierVec q j) (fourierVec q j) * ketbra (fourierVec q k) (fourierVec q k) =
      if j = k then ketbra (fourierVec q k) (fourierVec q k) else 0 := by
  have hinner : ∑ z : ZMod q, (starRingEnd ℂ) (fourierVec q j z) * fourierVec q k z =
      if j = k then 1 else 0 := by
    have : ∀ z : ZMod q, (starRingEnd ℂ) (fourierVec q j z) * fourierVec q k z =
        rou q ((k - j) * z) / q := by
      intro z
      rw [mul_comm, fourier_pair]
      congr 2
      ring
    rw [Finset.sum_congr rfl (fun z _ => this z)]
    simp only [mul_comm (k - j)]
    have h2 := sum_rou' q (k - j)
    simp only [mul_comm (k - j)] at h2
    rw [h2]
    by_cases h : j = k
    · rw [if_pos (by rw [h]; ring), if_pos h]
    · rw [if_neg (fun h3 => h (by linear_combination -h3)), if_neg h]
  ext x y
  rw [Matrix.mul_apply]
  simp only [ketbra_apply]
  have e : ∀ z : ZMod q, fourierVec q j x * (starRingEnd ℂ) (fourierVec q j z) *
      (fourierVec q k z * (starRingEnd ℂ) (fourierVec q k y)) =
      (fourierVec q j x * (starRingEnd ℂ) (fourierVec q k y)) *
        ((starRingEnd ℂ) (fourierVec q j z) * fourierVec q k z) := fun z => by ring
  rw [Finset.sum_congr rfl (fun z _ => e z), ← Finset.mul_sum, hinner]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, if_pos rfl, mul_one, ketbra_apply]
  · rw [if_neg h, if_neg h, mul_zero, Matrix.zero_apply]

lemma shiftU_mul_proj (q : ℕ) [NeZero q] (u k : ZMod q) :
    shiftU q u * ketbra (fourierVec q k) (fourierVec q k) =
      rou q (-(u * k)) • ketbra (fourierVec q k) (fourierVec q k) := by
  rw [shiftU, Finset.sum_mul]
  simp only [Matrix.smul_mul, proj_mul_proj, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq']
  simp

lemma proj_mul_shiftU (q : ℕ) [NeZero q] (u k : ZMod q) :
    ketbra (fourierVec q k) (fourierVec q k) * shiftU q u =
      rou q (-(u * k)) • ketbra (fourierVec q k) (fourierVec q k) := by
  rw [shiftU, Finset.mul_sum]
  simp only [Matrix.mul_smul, proj_mul_proj, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma Ucontrol_comm (q : ℕ) [NeZero q] (lam₁ lam₂ : ZMod q → ℝ) (u : ZMod q) :
    (shiftU q u ⊗ₖ (1 : Matrix (ZMod q) (ZMod q) ℂ)) * Ucontrol lam₁ lam₂ =
      Ucontrol lam₁ lam₂ * (shiftU q u ⊗ₖ (1 : Matrix (ZMod q) (ZMod q) ℂ)) := by
  rw [Ucontrol, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, shiftU_mul_proj, proj_mul_shiftU,
    Matrix.one_mul, Matrix.mul_one]

lemma mul_shift1_apply (q : ℕ) [NeZero q] (M : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (u : ZMod q) (x : ZMod q × ZMod q) (c d : ZMod q) :
    (M * (shiftU q u ⊗ₖ (1 : Matrix (ZMod q) (ZMod q) ℂ))) x (c, d) = M x (c + u, d) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (c + u, d)]
  · rw [Matrix.kroneckerMap_apply, shiftU_apply, if_pos rfl, Matrix.one_apply_eq, mul_one, mul_one]
  · rintro ⟨c', d'⟩ _ hne
    rw [Matrix.kroneckerMap_apply, shiftU_apply]
    by_cases h1 : c' = c + u
    · have h2 : d' ≠ d := fun h => hne (by rw [h1, h])
      rw [Matrix.one_apply_ne h2, mul_zero, mul_zero]
    · rw [if_neg h1, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma shift1_mul_apply (q : ℕ) [NeZero q] (M : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (u : ZMod q) (a b : ZMod q) (y : ZMod q × ZMod q) :
    ((shiftU q u ⊗ₖ (1 : Matrix (ZMod q) (ZMod q) ℂ)) * M) (a, b) y = M (a - u, b) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a - u, b)]
  · rw [Matrix.kroneckerMap_apply, shiftU_apply, if_pos (by ring), Matrix.one_apply_eq, mul_one,
      one_mul]
  · rintro ⟨a', b'⟩ _ hne
    rw [Matrix.kroneckerMap_apply, shiftU_apply]
    by_cases h1 : a = a' + u
    · have h2 : b ≠ b' := fun h => hne (by rw [h1, h]; simp)
      rw [Matrix.one_apply_ne h2, mul_zero, zero_mul]
    · rw [if_neg h1, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma Ucontrol_cov (q : ℕ) [NeZero q] (lam₁ lam₂ : ZMod q → ℝ) (u a b c d : ZMod q) :
    Ucontrol lam₁ lam₂ (a, b) (c + u, d) = Ucontrol lam₁ lam₂ (a - u, b) (c, d) := by
  calc Ucontrol lam₁ lam₂ (a, b) (c + u, d)
      = (Ucontrol lam₁ lam₂ * (shiftU q u ⊗ₖ (1 : Matrix (ZMod q) (ZMod q) ℂ))) (a, b) (c, d) :=
        (mul_shift1_apply q _ u (a, b) c d).symm
    _ = ((shiftU q u ⊗ₖ (1 : Matrix (ZMod q) (ZMod q) ℂ)) * Ucontrol lam₁ lam₂) (a, b) (c, d) := by
        rw [Ucontrol_comm]
    _ = Ucontrol lam₁ lam₂ (a - u, b) (c, d) := shift1_mul_apply q _ u a b (c, d)

lemma Uplus_cov (q : ℕ) [NeZero q] (u a b c d : ZMod q) :
    Uplus q (a, b) (c + u, d + u) = Uplus q (a - u, b) (c, d) := by
  rw [Uplus_apply, Uplus_apply]
  by_cases h1 : a = c + u
  · by_cases h2 : b = d + u - a
    · rw [if_pos ⟨h1, h2⟩, if_pos ⟨by rw [h1]; ring, by rw [h2]; ring⟩]
    · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 (by rw [h.2]; ring))]
  · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 (by rw [← h.1]; ring))]

/-- Covariance of the bit-node unitary, in entries. -/
lemma Ubit_cov (q : ℕ) [NeZero q] (lam₁ lam₂ : ZMod q → ℝ) (u a b c d : ZMod q) :
    Ubit lam₁ lam₂ (a, b) (c + u, d + u) = Ubit lam₁ lam₂ (a - u, b) (c, d) := by
  rw [Ubit, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∀ z : ZMod q × ZMod q, Ucontrol lam₁ lam₂ (a, b) z * Uplus q z (c + u, d + u) =
      Ucontrol lam₁ lam₂ (a, b) z * Uplus q (z.1 - u, z.2) (c, d) := by
    rintro ⟨z1, z2⟩
    rw [Uplus_cov]
  rw [Finset.sum_congr rfl (fun z _ => h1 z)]
  rw [← (Equiv.prodCongr (Equiv.addRight u) (Equiv.refl (ZMod q))).sum_comp]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  obtain ⟨z1, z2⟩ := z
  simp only [Equiv.prodCongr_apply, Equiv.coe_addRight, Equiv.refl_apply, Prod.map_apply,
    add_sub_cancel_right]
  rw [Ucontrol_cov]

/-! ### Patterns: a shift followed by a diagonal phase -/

section Pattern

variable {q : ℕ} [NeZero q] {P : Type} [Fintype P] [DecidableEq P]

/-- `Pat e φ = Sh(e) · diag(φ)`, entries `[x = y + e] φ(y)`. -/
def Pat (e : P → ZMod q) (φ : (P → ZMod q) → ℂ) : Matrix (P → ZMod q) (P → ZMod q) ℂ :=
  fun x y => if x = y + e then φ y else 0

/-- `g · Pat e φ = Pat e' φ' · g`. -/
def CovM (g : Matrix (P → ZMod q) (P → ZMod q) ℂ) (e : P → ZMod q) (φ : (P → ZMod q) → ℂ)
    (e' : P → ZMod q) (φ' : (P → ZMod q) → ℂ) : Prop :=
  g * Pat e φ = Pat e' φ' * g

/-- `φ` only depends on the registers in `T`. -/
def DepOn (φ : (P → ZMod q) → ℂ) (T : Set P) : Prop :=
  ∀ x y, (∀ p ∈ T, x p = y p) → φ x = φ y

/-- `φ` takes unit-modulus values. -/
def UnitPh (φ : (P → ZMod q) → ℂ) : Prop := ∀ x, φ x * star (φ x) = 1

lemma mul_Pat_apply (g : Matrix (P → ZMod q) (P → ZMod q) ℂ) (e : P → ZMod q)
    (φ : (P → ZMod q) → ℂ) (x y : P → ZMod q) : (g * Pat e φ) x y = g x (y + e) * φ y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y + e)]
  · simp [Pat]
  · intro z _ hz
    simp [Pat, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma Pat_mul_apply (e : P → ZMod q) (φ : (P → ZMod q) → ℂ)
    (g : Matrix (P → ZMod q) (P → ZMod q) ℂ) (x y : P → ZMod q) :
    (Pat e φ * g) x y = φ (x - e) * g (x - e) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x - e)]
  · simp [Pat]
  · intro z _ hz
    have : x ≠ z + e := fun h => hz (by rw [h]; abel)
    simp [Pat, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma covM_iff (g : Matrix (P → ZMod q) (P → ZMod q) ℂ) (e : P → ZMod q) (φ : (P → ZMod q) → ℂ)
    (e' : P → ZMod q) (φ' : (P → ZMod q) → ℂ) :
    CovM g e φ e' φ' ↔ ∀ x y, g x (y + e) * φ y = φ' (x - e') * g (x - e') y := by
  unfold CovM
  constructor
  · intro h x y
    rw [← mul_Pat_apply, ← Pat_mul_apply, h]
  · intro h
    ext x y
    rw [mul_Pat_apply, Pat_mul_apply, h]

lemma covM_comp {g₁ g₂ : Matrix (P → ZMod q) (P → ZMod q) ℂ} {e e' e'' : P → ZMod q}
    {φ φ' φ'' : (P → ZMod q) → ℂ} (h1 : CovM g₁ e φ e' φ') (h2 : CovM g₂ e' φ' e'' φ'') :
    CovM (g₂ * g₁) e φ e'' φ'' := by
  unfold CovM at *
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]

lemma covM_one (e : P → ZMod q) (φ : (P → ZMod q) → ℂ) :
    CovM (1 : Matrix (P → ZMod q) (P → ZMod q) ℂ) e φ e φ := by
  unfold CovM
  rw [Matrix.one_mul, Matrix.mul_one]

lemma sub_update_ne (x e : P → ZMod q) (r p : P) (w : ZMod q) (hp : p ≠ r) :
    (x - Function.update e r w) p = x p - e p := by
  rw [Pi.sub_apply, Function.update_of_ne hp]

lemma sub_update_self (x e : P → ZMod q) (r : P) (w : ZMod q) :
    (x - Function.update e r w) r = x r - w := by
  rw [Pi.sub_apply, Function.update_self]

/-- A one-qudit gate `G` with `G(U_{e_r}) = U_w G` on register `r`. -/
lemma covM_gate1 (r : P) (G : Matrix (ZMod q) (ZMod q) ℂ) (e : P → ZMod q) (w : ZMod q)
    (hG : ∀ a b, G a (b + e r) = G (a - w) b) (T : Set P) (hr : r ∉ T)
    (φ : (P → ZMod q) → ℂ) (hφ : DepOn φ T) :
    CovM (gate1 r G) e φ (Function.update e r w) φ := by
  rw [covM_iff]
  intro x y
  simp only [gate1]
  by_cases hc : ∀ p, p ≠ r → x p = (y + e) p
  · have hc' : ∀ p, p ≠ r → (x - Function.update e r w) p = y p := by
      intro p hp
      rw [sub_update_ne x e r p w hp, hc p hp, Pi.add_apply]
      ring
    rw [if_pos hc, if_pos hc', sub_update_self, Pi.add_apply, hG]
    have : φ (x - Function.update e r w) = φ y :=
      hφ _ _ (fun p hp => hc' p (fun h => hr (h ▸ hp)))
    rw [this, mul_comm]
  · have hc' : ¬ ∀ p, p ≠ r → (x - Function.update e r w) p = y p := by
      intro h
      apply hc
      intro p hp
      rw [Pi.add_apply, ← h p hp, sub_update_ne x e r p w hp]
      ring
    rw [if_neg hc, if_neg hc', zero_mul, mul_zero]

lemma sub_update2_ne (x e : P → ZMod q) (r₁ r₂ p : P) (w : ZMod q) (h1 : p ≠ r₁) (h2 : p ≠ r₂) :
    (x - Function.update (Function.update e r₁ w) r₂ 0) p = x p - e p := by
  rw [Pi.sub_apply, Function.update_of_ne h2, Function.update_of_ne h1]

/-- A herald-controlled two-qudit gate with covariance
`G_x (U_{e_{r₁}} ⊗ U_{e_{r₂}}) = (U_{w₁} ⊗ diag χ) G_x`, whose control does not see the shifts. -/
lemma covM_cgate2 (r₁ r₂ : P) (hr : r₁ ≠ r₂)
    (G : (P → ZMod q) → Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (e : P → ZMod q) (w₁ : ZMod q) (χ : ZMod q → ℂ)
    (hG : ∀ x a b c d, G x (a, b) (c + e r₁, d + e r₂) = χ b * G x (a - w₁, b) (c, d))
    (hinv : ∀ x, G (x - Function.update (Function.update e r₁ w₁) r₂ 0) = G x)
    (T : Set P) (h1 : r₁ ∉ T) (h2 : r₂ ∉ T) (φ : (P → ZMod q) → ℂ) (hφ : DepOn φ T) :
    CovM (cgate2 r₁ r₂ G) e φ (Function.update (Function.update e r₁ w₁) r₂ 0)
      (fun x => φ x * χ (x r₂)) := by
  rw [covM_iff]
  intro x y
  simp only [cgate2]
  set e' := Function.update (Function.update e r₁ w₁) r₂ 0 with he'
  have hx1 : (x - e') r₁ = x r₁ - w₁ := by
    rw [he', Pi.sub_apply, Function.update_of_ne hr, Function.update_self]
  have hx2 : (x - e') r₂ = x r₂ := by
    rw [he', Pi.sub_apply, Function.update_self, sub_zero]
  by_cases hc : ∀ p, p ≠ r₁ → p ≠ r₂ → x p = (y + e) p
  · have hc' : ∀ p, p ≠ r₁ → p ≠ r₂ → (x - e') p = y p := by
      intro p hp1 hp2
      rw [he', sub_update2_ne x e r₁ r₂ p w₁ hp1 hp2, hc p hp1 hp2, Pi.add_apply]
      ring
    rw [if_pos hc, if_pos hc', hx1, hx2, Pi.add_apply, Pi.add_apply, hG, hinv]
    have : φ (x - e') = φ y :=
      hφ _ _ (fun p hp => hc' p (fun h => h1 (h ▸ hp)) (fun h => h2 (h ▸ hp)))
    rw [this]
    ring
  · have hc' : ¬ ∀ p, p ≠ r₁ → p ≠ r₂ → (x - e') p = y p := by
      intro h
      apply hc
      intro p hp1 hp2
      rw [Pi.add_apply, ← h p hp1 hp2, he', sub_update2_ne x e r₁ r₂ p w₁ hp1 hp2]
      ring
    rw [if_neg hc, if_neg hc', zero_mul, mul_zero]

end Pattern

/-! ### The final measurement step and the reduction to the tree -/

section Final

variable {q : ℕ} [NeZero q]

lemma pgmProj_apply (j a b : ZMod q) :
    pgmProj q j a b = if a = j ∧ b = j then 1 else 0 := by
  simp only [pgmProj, pureDM, gamma_apply]
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp [ha, hb]

variable {P : Type} [Fintype P] [DecidableEq P]

lemma conjT_Pat_mul_apply (e : P → ZMod q) (φ : (P → ZMod q) → ℂ)
    (X : Matrix (P → ZMod q) (P → ZMod q) ℂ) (x y : P → ZMod q) :
    ((Pat e φ)ᴴ * X) x y = star (φ x) * X (x + e) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + e)]
  · simp [Pat, Matrix.conjTranspose_apply]
  · intro z _ hz
    simp [Pat, Matrix.conjTranspose_apply, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `rootOnly r e`: the shift `e r` on register `r`, zero elsewhere. -/
def rootOnly (r : P) (e : P → ZMod q) : P → ZMod q := fun p => if p = r then e r else 0

/-- From the circuit covariance to the covariance of the success projector. -/
lemma succProj_of_cov (root : P) (U : Matrix (P → ZMod q) (P → ZMod q) ℂ) (e : P → ZMod q)
    (φ : (P → ZMod q) → ℂ) (T : Set P) (hφ : DepOn φ T) (hroot : root ∉ T) (hu : UnitPh φ)
    (hcov : CovM U e (fun _ => 1) (rootOnly root e) φ) (c : ZMod q) :
    (Pat e (fun _ => 1))ᴴ * (Uᴴ * gate1 root (pgmProj q (c + e root)) * U) * Pat e (fun _ => 1) =
      Uᴴ * gate1 root (pgmProj q c) * U := by
  have hmid : (Pat (rootOnly root e) φ)ᴴ * gate1 root (pgmProj q (c + e root)) *
      Pat (rootOnly root e) φ = gate1 root (pgmProj q c) := by
    ext x y
    rw [mul_Pat_apply, conjT_Pat_mul_apply]
    simp only [gate1, pgmProj_apply]
    have hoff : ∀ z : P → ZMod q, ∀ p, p ≠ root → (z + rootOnly root e) p = z p := by
      intro z p hp
      simp [rootOnly, hp]
    have hon : ∀ z : P → ZMod q, (z + rootOnly root e) root = z root + e root := by
      intro z
      simp [rootOnly]
    by_cases hc : ∀ p, p ≠ root → x p = y p
    · have hc' : ∀ p, p ≠ root → (x + rootOnly root e) p = (y + rootOnly root e) p := by
        intro p hp
        rw [hoff x p hp, hoff y p hp, hc p hp]
      rw [if_pos hc', if_pos hc, hon, hon]
      have hxy : φ x = φ y := hφ _ _ (fun p hp => hc p (fun h => hroot (h ▸ hp)))
      by_cases h1 : x root = c ∧ y root = c
      · rw [if_pos ⟨by rw [h1.1], by rw [h1.2]⟩, if_pos h1, ← hxy, mul_one]
        have := hu x
        rw [mul_comm] at this
        exact this
      · rw [if_neg (fun h => h1 ⟨add_right_cancel h.1, add_right_cancel h.2⟩), if_neg h1,
          mul_zero, zero_mul]
    · have hc' : ¬ ∀ p, p ≠ root → (x + rootOnly root e) p = (y + rootOnly root e) p := by
        intro h
        apply hc
        intro p hp
        have := h p hp
        rw [hoff x p hp, hoff y p hp] at this
        exact this
      rw [if_neg hc', if_neg hc, mul_zero, zero_mul]
  unfold CovM at hcov
  calc (Pat e (fun _ => 1))ᴴ * (Uᴴ * gate1 root (pgmProj q (c + e root)) * U) *
        Pat e (fun _ => 1)
      = (U * Pat e (fun _ => 1))ᴴ * gate1 root (pgmProj q (c + e root)) *
          (U * Pat e (fun _ => 1)) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = Uᴴ * ((Pat (rootOnly root e) φ)ᴴ * gate1 root (pgmProj q (c + e root)) *
          Pat (rootOnly root e) φ) * U := by
        rw [hcov, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = Uᴴ * gate1 root (pgmProj q c) * U := by rw [hmid]

lemma conj_Pat_one_apply (e : P → ZMod q) (X : Matrix (P → ZMod q) (P → ZMod q) ℂ)
    (x y : P → ZMod q) :
    ((Pat e (fun _ => 1))ᴴ * X * Pat e (fun _ => 1)) x y = X (x + e) (y + e) := by
  rw [mul_Pat_apply, conjT_Pat_mul_apply]
  simp

end Final

section Global

variable {q N : ℕ} [NeZero q]

lemma piKron_eq_Pat (V : Fin N → Matrix (ZMod q) (ZMod q) ℂ) (δ : Fin N → ZMod q)
    (hV : ∀ j, V j = shiftU q (δ j)) :
    piKron (α := fun _ => ZMod q) V = Pat δ (fun _ => 1) := by
  ext x y
  simp only [piKron, Pat, hV, shiftU_apply]
  by_cases h : x = y + δ
  · rw [if_pos h]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [if_pos (show x j = y j + δ j from congrFun h j)]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j + δ j := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- Conjugating an operator placed on the registers `f(P)` by shifts supported on `f(P)`. -/
lemma conj_embedOp {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin N)
    (M : Matrix (P → ZMod q) (P → ZMod q) ℂ) (V : Fin N → Matrix (ZMod q) (ZMod q) ℂ)
    (δ : Fin N → ZMod q) (hV : ∀ j, V j = shiftU q (δ j)) (hδ : ∀ j, j ∉ Set.range f → δ j = 0) :
    (piKron (α := fun _ => ZMod q) V)ᴴ * embedOp f M * piKron (α := fun _ => ZMod q) V =
      embedOp f ((Pat (fun p => δ (f p)) (fun _ => 1))ᴴ * M *
        Pat (fun p => δ (f p)) (fun _ => 1)) := by
  rw [piKron_eq_Pat V δ hV]
  ext x y
  rw [conj_Pat_one_apply]
  simp only [embedOp]
  have hoff : ∀ z : Fin N → ZMod q, ∀ j, j ∉ Set.range f → (z + δ) j = z j := by
    intro z j hj
    rw [Pi.add_apply, hδ j hj, add_zero]
  have hcomp : ∀ z : Fin N → ZMod q, (z + δ) ∘ f = z ∘ f + fun p => δ (f p) := by
    intro z
    funext p
    rfl
  by_cases hc : ∀ j, j ∉ Set.range f → x j = y j
  · rw [if_pos (fun j hj => by rw [hoff x j hj, hoff y j hj, hc j hj]), if_pos hc,
      conj_Pat_one_apply, hcomp, hcomp]
  · rw [if_neg (fun h => hc (fun j hj => by
        have := h j hj
        rwa [hoff x j hj, hoff y j hj] at this)), if_neg hc]

end Global

/-! ### Local parity checks of a computation tree -/

section TreeCodeSec

variable {q : ℕ} [NeZero q]

/-- The parity checks of a computation tree, each normalized by its edge toward the root: at every
check, `e(parent) + Σ_s a_{r,s} e(child s) = 0`. -/
def TreeCode : (t : ℕ) → (D : DTree t) → TrajD q t D → (VPosD t D → ZMod q) → Prop
  | 0, _, _, _ => True
  | t + 1, D, a, e =>
    (∀ r : Fin (D.vdeg - 1), e (VPosD.root (t + 1) D) +
      ∑ s : Fin ((D.br r).1 - 1), (((a r s).1 : (ZMod q)ˣ) : ZMod q) *
        e (VPosD.child r s (VPosD.root t ((D.br r).2 s))) = 0) ∧
    ∀ r s, TreeCode t ((D.br r).2 s) (a r s).2 (fun p => e (VPosD.child r s p))

lemma sum_skipIdx {M : Type*} [AddCommMonoid M] (d : ℕ) (o : Fin d) (F : Fin d → M) :
    ∑ k, F k = F o + ∑ r : Fin (d - 1), F (skipIdx o r) := by
  cases d with
  | zero => exact o.elim0
  | succ n =>
    show ∑ k, F k = F o + ∑ r : Fin n, F (skipIdx o r)
    rw [Fin.sum_univ_succAbove F o]
    congr 1

lemma row_sum_sockets {N m : ℕ} (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ) (s : Fin m)
    (c : Fin N → ZMod q) :
    ∑ j, pcm G a s j * c j = ∑ k : Fin (G.degC s),
      ((a (G.sock.symm ⟨s, k⟩) : (ZMod q)ˣ) : ZMod q) * c (G.sock.symm ⟨s, k⟩).1 := by
  simp only [pcm, Finset.sum_mul]
  have h1 : ∀ j, ∑ e ∈ Finset.univ.filter (fun e : G.VSock => e.1 = j ∧ (G.sock e).1 = s),
      ((a e : (ZMod q)ˣ) : ZMod q) * c j =
      ∑ e, if e.1 = j ∧ (G.sock e).1 = s then ((a e : (ZMod q)ˣ) : ZMod q) * c e.1 else 0 := by
    intro j
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs with h
    · rw [h.1]
    · rfl
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
  have h2 : ∀ e : G.VSock, ∑ j, (if e.1 = j ∧ (G.sock e).1 = s then
      ((a e : (ZMod q)ˣ) : ZMod q) * c e.1 else 0) =
      if (G.sock e).1 = s then ((a e : (ZMod q)ˣ) : ZMod q) * c e.1 else 0 := by
    intro e
    rw [Finset.sum_eq_single e.1]
    · simp
    · intro j _ hj
      rw [if_neg (fun h => hj h.1.symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun e _ => h2 e), ← G.sock.symm.sum_comp, Fintype.sum_sigma]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    simp [hs']
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma check_relation {N m : ℕ} (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ) (e₀ : G.VSock)
    (r : Fin (G.degV e₀.1 - 1)) (c : Fin N → ZMod q)
    (h : ∑ j, pcm G a (G.sock ⟨e₀.1, skipIdx e₀.2 r⟩).1 j * c j = 0) :
    ((a ⟨e₀.1, skipIdx e₀.2 r⟩ : (ZMod q)ˣ) : ZMod q) * c e₀.1 +
      ∑ s : Fin (G.degC (G.sock ⟨e₀.1, skipIdx e₀.2 r⟩).1 - 1),
        ((a (childSock G e₀ r s) : (ZMod q)ˣ) : ZMod q) * c (childSock G e₀ r s).1 = 0 := by
  rw [row_sum_sockets, sum_skipIdx _ (G.sock ⟨e₀.1, skipIdx e₀.2 r⟩).2] at h
  simpa [childSock] using h

lemma varAt_root {N m : ℕ} (G : Tanner N m) :
    ∀ (t : ℕ) (e : G.VSock), varAt G t e (VPosD.root t (degTree G t e)) = e.1
  | 0, _ => rfl
  | _ + 1, _ => rfl

lemma treeCode_of_checks {N m : ℕ} (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ)
    (c : Fin N → ZMod q) :
    ∀ (t : ℕ) (e₀ : G.VSock),
      (∀ p : CPosD t (degTree G t e₀), ∑ j, pcm G a (checkAt G t e₀ p) j * c j = 0) →
        TreeCode t (degTree G t e₀) (trajOf G a t e₀) (fun p => c (varAt G t e₀ p))
  | 0, _, _ => trivial
  | t + 1, e₀, hc => by
    refine ⟨fun r => ?_, fun r s => ?_⟩
    · have h := check_relation G a e₀ r c (hc ⟨r, none⟩)
      show c e₀.1 + ∑ s, ((((a ⟨e₀.1, skipIdx e₀.2 r⟩)⁻¹ * a (childSock G e₀ r s) : (ZMod q)ˣ))
        : ZMod q) * c (varAt G t (childSock G e₀ r s) (VPosD.root t _)) = 0
      simp only [varAt_root, Units.val_mul]
      have h2 := congrArg (fun z => (((a ⟨e₀.1, skipIdx e₀.2 r⟩)⁻¹ : (ZMod q)ˣ) : ZMod q) * z) h
      simp only [mul_add, Finset.mul_sum, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h2
      exact h2
    · exact treeCode_of_checks G a c t (childSock G e₀ r s) (fun p => hc ⟨r, some ⟨s, p⟩⟩)

end TreeCodeSec

/-! ### The pieces of the depth-`(t+1)` BPQM circuit -/

noncomputable section Pieces

variable {q : ℕ} [NeZero q] (lam : ZMod q → ℝ) (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D)

def chd (r : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1)) :
    ((VPosD t ((D.br r).2 s) → ZMod q) → ZMod q → ℝ) ×
      Matrix (VPosD t ((D.br r).2 s) → ZMod q) (VPosD t ((D.br r).2 s) → ZMod q) ℂ :=
  bpqm lam t ((D.br r).2 s) (a r s).2

def rstr (x : VPosD (t + 1) D → ZMod q) (r : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1)) :
    VPosD t ((D.br r).2 s) → ZMod q :=
  fun p => x (VPosD.child r s p)

def Rg (r : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1)) : VPosD (t + 1) D :=
  VPosD.child r s (VPosD.root t _)

def msgR (r : Fin (D.vdeg - 1)) : VPosD (t + 1) D :=
  if h : 0 < (D.br r).1 - 1 then Rg t D r ⟨0, h⟩ else VPosD.root (t + 1) D

def termE (r : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1)) (x : VPosD (t + 1) D → ZMod q) :
    ZMod q → ℝ :=
  if s.val = 0 then mulEig (((a r s).1 : (ZMod q)ˣ) : ZMod q) ((chd lam t D a r s).1 (rstr t D x r s))
  else mulEig (-1) (mulEig (((a r s).1 : (ZMod q)ˣ) : ZMod q)
    ((chd lam t D a r s).1 (rstr t D x r s)))

def msgE (r : Fin (D.vdeg - 1)) (x : VPosD (t + 1) D → ZMod q) : ZMod q → ℝ :=
  mulEig (-1) ((List.finRange ((D.br r).1 - 1)).foldl
    (fun acc s => if s.val = 0 then termE lam t D a r s x
      else checkEigen acc (termE lam t D a r s x) (x (Rg t D r s)))
    (fun _ => 0))

def chkG (r : Fin (D.vdeg - 1)) :
    List (Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ) :=
  if 0 < (D.br r).1 - 1 then
    (List.finRange ((D.br r).1 - 1)).map
        (fun s => gate1 (Rg t D r s) (Umul q (((a r s).1 : (ZMod q)ˣ) : ZMod q))) ++
      ((List.finRange ((D.br r).1 - 1)).filter (fun s => s.val ≠ 0)).flatMap
        (fun s => [gate1 (Rg t D r s) (Umul q (-1)),
          cgate2 (msgR t D r) (Rg t D r s) (fun _ => Ucheck q)]) ++
      [gate1 (msgR t D r) (Umul q (-1))]
  else []

def foldStep (st : Option (Fin (D.vdeg - 1)) × ((VPosD (t + 1) D → ZMod q) → ZMod q → ℝ) ×
      List (Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ))
    (r : Fin (D.vdeg - 1)) :
    Option (Fin (D.vdeg - 1)) × ((VPosD (t + 1) D → ZMod q) → ZMod q → ℝ) ×
      List (Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ) :=
  match st.1 with
  | none => (some r, msgE lam t D a r, st.2.2)
  | some r₀ => (some r₀, fun x => bitEigen (st.2.1 x) (msgE lam t D a r x),
      st.2.2 ++ [cgate2 (msgR t D r₀) (msgR t D r) (fun x => Ubit (st.2.1 x) (msgE lam t D a r x))])

def foldR : Option (Fin (D.vdeg - 1)) × ((VPosD (t + 1) D → ZMod q) → ZMod q → ℝ) ×
      List (Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ) :=
  ((List.finRange (D.vdeg - 1)).filter (fun r => 0 < (D.br r).1 - 1)).foldl
    (foldStep lam t D a) (none, fun _ => lam, [])

def outR : ((VPosD (t + 1) D → ZMod q) → ZMod q → ℝ) ×
      List (Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ) :=
  match (foldR lam t D a).1 with
  | none => (fun _ => lam, [])
  | some r₀ => (fun x => bitEigen lam ((foldR lam t D a).2.1 x),
      (foldR lam t D a).2.2 ++ [cgate2 (VPosD.root (t + 1) D) (msgR t D r₀)
        (fun x => Ubit lam ((foldR lam t D a).2.1 x))])

def chPar : Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ := fun x y =>
  if x (VPosD.root (t + 1) D) = y (VPosD.root (t + 1) D) then
    ∏ r, ∏ s, (chd lam t D a r s).2 (rstr t D x r s) (rstr t D y r s)
  else 0

lemma bpqm_succ_eq :
    bpqm lam (t + 1) D a = ((outR lam t D a).1,
      ([chPar lam t D a] ++ (List.finRange (D.vdeg - 1)).flatMap (chkG t D a) ++
        (outR lam t D a).2).reverse.prod) := by
  rw [bpqm]
  rfl

end Pieces

/-! ### Positions of a depth-`(t+1)` tree and what the eigen-list outputs read -/

section Reads

variable {q : ℕ} [NeZero q] (lam : ZMod q → ℝ)

/-- `1 + s` for a child position of child `s`, `0` at the root. -/
def sIdx {t : ℕ} {D : DTree (t + 1)} (p : VPosD (t + 1) D) : ℕ :=
  VPosD.cases p 0 (fun _ s _ => s.val + 1)

/-- `1 + r` for a child position of branch `r`, `0` at the root. -/
def rIdx {t : ℕ} {D : DTree (t + 1)} (p : VPosD (t + 1) D) : ℕ :=
  VPosD.cases p 0 (fun r _ _ => r.val + 1)

/-- Whether a position is the root of a child subtree. -/
def isCR {t : ℕ} {D : DTree (t + 1)} (p : VPosD (t + 1) D) : Prop :=
  VPosD.cases p False (fun r s p' => p' = VPosD.root t ((D.br r).2 s))

lemma child_ne_root {t : ℕ} {D : DTree (t + 1)} (r : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1))
    (p : VPosD t ((D.br r).2 s)) : VPosD.child r s p ≠ VPosD.root (t + 1) D := by
  intro h
  have := congrArg (fun z => rIdx z) h
  simp [rIdx, VPosD.child, VPosD.root, VPosD.cases] at this

lemma child_ne_cr {t : ℕ} {D : DTree (t + 1)} (r : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1))
    (p : VPosD t ((D.br r).2 s)) (hp : p ≠ VPosD.root t _) (r' : Fin (D.vdeg - 1))
    (s' : Fin ((D.br r').1 - 1)) : VPosD.child r s p ≠ VPosD.child r' s' (VPosD.root t _) := by
  intro h
  have h1 : isCR (VPosD.child r s p) := by
    rw [h]
    show VPosD.root t ((D.br r').2 s') = VPosD.root t ((D.br r').2 s')
    rfl
  exact hp h1

lemma Rg_ne_of_s {t : ℕ} {D : DTree (t + 1)} (r r' : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1))
    (s' : Fin ((D.br r').1 - 1)) (h : s.val ≠ s'.val) : Rg t D r s ≠ Rg t D r' s' := by
  intro h2
  have := congrArg (fun z => sIdx z) h2
  simp only [sIdx, Rg, VPosD.child, VPosD.cases] at this
  omega

lemma Rg_ne_of_r {t : ℕ} {D : DTree (t + 1)} (r r' : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1))
    (s' : Fin ((D.br r').1 - 1)) (h : r ≠ r') : Rg t D r s ≠ Rg t D r' s' := by
  intro h2
  have := congrArg (fun z => rIdx z) h2
  simp only [rIdx, Rg, VPosD.child, VPosD.cases] at this
  exact h (Fin.ext (by omega))

lemma Rg_inj {t : ℕ} {D : DTree (t + 1)} (r : Fin (D.vdeg - 1)) (s s' : Fin ((D.br r).1 - 1))
    (h : Rg t D r s = Rg t D r s') : s = s' := by
  by_contra hne
  exact Rg_ne_of_s r r s s' (fun h2 => hne (Fin.ext h2)) h

/-- `x` and `x'` agree away from the root and the message registers `R_{r,0}`. -/
def Agree0 {t : ℕ} {D : DTree (t + 1)} (x x' : VPosD (t + 1) D → ZMod q) : Prop :=
  ∀ p, p ≠ VPosD.root (t + 1) D → (∀ r (h : 0 < (D.br r).1 - 1), p ≠ Rg t D r ⟨0, h⟩) →
    x p = x' p

/-- The eigen-list output of the depth-`t` circuit does not read the root register. -/
theorem out_noroot : ∀ (t : ℕ) (D : DTree t) (a : TrajD q t D) (x x' : VPosD t D → ZMod q),
    (∀ p, p ≠ VPosD.root t D → x p = x' p) → (bpqm lam t D a).1 x = (bpqm lam t D a).1 x'
  | 0, _, _, _, _, _ => rfl
  | t + 1, D, a, x, x', h => by
    rw [bpqm_succ_eq]
    have hA : Agree0 x x' := fun p hp _ => h p hp
    exact outR_inv t D a x x' hA
where
  msgE_inv (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D) (x x' : VPosD (t + 1) D → ZMod q)
      (hA : Agree0 x x') (r : Fin (D.vdeg - 1)) : msgE lam t D a r x = msgE lam t D a r x' := by
    have hterm : ∀ s, termE lam t D a r s x = termE lam t D a r s x' := by
      intro s
      have hc : (chd lam t D a r s).1 (rstr t D x r s) = (chd lam t D a r s).1 (rstr t D x' r s) :=
        out_noroot t _ _ _ _ (fun p hp => hA _ (child_ne_root r s p)
          (fun r' h' => child_ne_cr r s p hp r' ⟨0, h'⟩))
      unfold termE
      rw [hc]
    have hstep : (fun acc (s : Fin ((D.br r).1 - 1)) => if s.val = 0 then termE lam t D a r s x
        else checkEigen acc (termE lam t D a r s x) (x (Rg t D r s))) =
        (fun acc s => if s.val = 0 then termE lam t D a r s x'
        else checkEigen acc (termE lam t D a r s x') (x' (Rg t D r s))) := by
      funext acc s
      by_cases hs : s.val = 0
      · rw [if_pos hs, if_pos hs, hterm]
      · rw [if_neg hs, if_neg hs, hterm, hA (Rg t D r s) (child_ne_root r s _)
          (fun r' h' => by
            by_cases hr : r = r'
            · subst hr
              exact Rg_ne_of_s r r s ⟨0, h'⟩ hs
            · exact Rg_ne_of_r r r' s ⟨0, h'⟩ hr)]
    unfold msgE
    rw [hstep]
  foldl_inv (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D) (x x' : VPosD (t + 1) D → ZMod q)
      (hA : Agree0 x x') : ∀ (L : List (Fin (D.vdeg - 1)))
      (st : Option (Fin (D.vdeg - 1)) × ((VPosD (t + 1) D → ZMod q) → ZMod q → ℝ) ×
        List (Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ)),
      st.2.1 x = st.2.1 x' → (L.foldl (foldStep lam t D a) st).2.1 x =
        (L.foldl (foldStep lam t D a) st).2.1 x'
    | [], _, hst => hst
    | r :: L, st, hst => by
      rw [List.foldl_cons]
      apply foldl_inv t D a x x' hA L
      unfold foldStep
      rcases st with ⟨o, f, gs⟩
      cases o with
      | none => exact msgE_inv t D a x x' hA r
      | some r₀ =>
        show bitEigen (f x) (msgE lam t D a r x) = bitEigen (f x') (msgE lam t D a r x')
        rw [show f x = f x' from hst, msgE_inv t D a x x' hA r]
  outR_inv (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D) (x x' : VPosD (t + 1) D → ZMod q)
      (hA : Agree0 x x') : (outR lam t D a).1 x = (outR lam t D a).1 x' := by
    have hf := foldl_inv t D a x x' hA
      ((List.finRange (D.vdeg - 1)).filter (fun r => 0 < (D.br r).1 - 1)) (none, fun _ => lam, [])
      rfl
    have hf' : (foldR lam t D a).2.1 x = (foldR lam t D a).2.1 x' := hf
    unfold outR
    rcases hfold : foldR lam t D a with ⟨o, f, gs⟩
    rw [hfold] at hf'
    cases o with
    | none => rfl
    | some r₀ =>
      show bitEigen lam (f x) = bitEigen lam (f x')
      rw [show f x = f x' from hf']

end Reads

/-! ### Covariance relations carrying a phase -/

section TransSec

variable {q : ℕ} [NeZero q] {P : Type} [Fintype P] [DecidableEq P]

/-- Every phase depending only on `T` is carried along `g` to a phase depending only on `T'`. -/
def Trans (g : Matrix (P → ZMod q) (P → ZMod q) ℂ) (e e' : P → ZMod q) (T T' : Set P) : Prop :=
  ∀ φ, DepOn φ T → UnitPh φ → ∃ φ', DepOn φ' T' ∧ UnitPh φ' ∧ CovM g e φ e' φ'

/-- The product of a list of gates applied in list order. -/
def seqP (L : List (Matrix (P → ZMod q) (P → ZMod q) ℂ)) : Matrix (P → ZMod q) (P → ZMod q) ℂ :=
  L.reverse.prod

lemma seqP_nil : seqP ([] : List (Matrix (P → ZMod q) (P → ZMod q) ℂ)) = 1 := rfl

lemma seqP_cons (g : Matrix (P → ZMod q) (P → ZMod q) ℂ) (L : List _) :
    seqP (g :: L) = seqP L * g := by
  simp [seqP, List.reverse_cons, List.prod_append]

lemma seqP_append (L₁ L₂ : List (Matrix (P → ZMod q) (P → ZMod q) ℂ)) :
    seqP (L₁ ++ L₂) = seqP L₂ * seqP L₁ := by
  simp [seqP, List.reverse_append, List.prod_append]

lemma trans_comp {g₁ g₂ : Matrix (P → ZMod q) (P → ZMod q) ℂ} {e e' e'' : P → ZMod q}
    {T T' T'' : Set P} (h1 : Trans g₁ e e' T T') (h2 : Trans g₂ e' e'' T' T'') :
    Trans (g₂ * g₁) e e'' T T'' := by
  intro φ hφ hu
  obtain ⟨φ', hφ', hu', hc1⟩ := h1 φ hφ hu
  obtain ⟨φ'', hφ'', hu'', hc2⟩ := h2 φ' hφ' hu'
  exact ⟨φ'', hφ'', hu'', covM_comp hc1 hc2⟩

lemma trans_one (e : P → ZMod q) (T : Set P) :
    Trans (1 : Matrix (P → ZMod q) (P → ZMod q) ℂ) e e T T :=
  fun φ hφ hu => ⟨φ, hφ, hu, covM_one e φ⟩

lemma depOn_mono {φ : (P → ZMod q) → ℂ} {T T' : Set P} (h : DepOn φ T) (hT : T ⊆ T') :
    DepOn φ T' := fun x y hxy => h x y (fun p hp => hxy p (hT hp))

lemma trans_mono {g : Matrix (P → ZMod q) (P → ZMod q) ℂ} {e e' : P → ZMod q}
    {T T' T'' : Set P} (h : Trans g e e' T T') (hT : T' ⊆ T'') : Trans g e e' T T'' := by
  intro φ hφ hu
  obtain ⟨φ', hφ', hu', hc⟩ := h φ hφ hu
  exact ⟨φ', depOn_mono hφ' hT, hu', hc⟩

lemma trans_congr {g : Matrix (P → ZMod q) (P → ZMod q) ℂ} {e e' e'' : P → ZMod q}
    {T T' : Set P} (h : Trans g e e' T T') (he : e' = e'') : Trans g e e'' T T' := he ▸ h

lemma trans_gate1 (r : P) (G : Matrix (ZMod q) (ZMod q) ℂ) (e : P → ZMod q) (w : ZMod q)
    (hG : ∀ a b, G a (b + e r) = G (a - w) b) (T : Set P) (hr : r ∉ T) :
    Trans (gate1 r G) e (Function.update e r w) T T :=
  fun φ hφ hu => ⟨φ, hφ, hu, covM_gate1 r G e w hG T hr φ hφ⟩

lemma trans_cgate2 (r₁ r₂ : P) (hr : r₁ ≠ r₂)
    (G : (P → ZMod q) → Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (e : P → ZMod q) (w₁ : ZMod q) (χ : ZMod q → ℂ) (hχ : ∀ b, χ b * star (χ b) = 1)
    (hG : ∀ x a b c d, G x (a, b) (c + e r₁, d + e r₂) = χ b * G x (a - w₁, b) (c, d))
    (hinv : ∀ x, G (x - Function.update (Function.update e r₁ w₁) r₂ 0) = G x)
    (T T' : Set P) (h1 : r₁ ∉ T) (h2 : r₂ ∉ T)
    (hT' : ∀ φ : (P → ZMod q) → ℂ, DepOn φ T → DepOn (fun x => φ x * χ (x r₂)) T') :
    Trans (cgate2 r₁ r₂ G) e (Function.update (Function.update e r₁ w₁) r₂ 0) T T' := by
  intro φ hφ hu
  refine ⟨fun x => φ x * χ (x r₂), hT' φ hφ, fun x => ?_,
    covM_cgate2 r₁ r₂ hr G e w₁ χ hG hinv T h1 h2 φ hφ⟩
  rw [star_mul', show φ x * χ (x r₂) * (star (φ x) * star (χ (x r₂))) =
    (φ x * star (φ x)) * (χ (x r₂) * star (χ (x r₂))) by ring, hu x, hχ, one_mul]

/-- The check-node gate on `(r₁, r₂)`. -/
lemma trans_check (r₁ r₂ : P) (hr : r₁ ≠ r₂) (e : P → ZMod q) (T : Set P) (h1 : r₁ ∉ T)
    (h2 : r₂ ∉ T) :
    Trans (cgate2 r₁ r₂ (fun _ => Ucheck q)) e
      (Function.update (Function.update e r₁ (e r₁ - e r₂)) r₂ 0) T (insert r₂ T) := by
  refine trans_cgate2 r₁ r₂ hr _ e (e r₁ - e r₂) (fun b => rou q (-(e r₁ * b))) (fun b => ?_)
    (fun x a b c d => ?_) (fun x => rfl) T (insert r₂ T) h1 h2 (fun φ hφ => ?_)
  · rw [Complex.star_def, conj_rou, mul_comm, ← rou_add, neg_neg, add_neg_cancel, rou_zero]
  · rw [Ucheck_cov]
    congr 2
    ring
  · intro x y hxy
    have h := hφ x y (fun p hp => hxy p (Set.mem_insert_of_mem _ hp))
    simp only
    rw [h, hxy r₂ (Set.mem_insert _ _)]

/-- A multiplication gate `U_{×u}` on `r`. -/
lemma trans_mul (r : P) (u : (ZMod q)ˣ) (e : P → ZMod q) (T : Set P) (hr : r ∉ T) :
    Trans (gate1 r (Umul q (u : ZMod q))) e (Function.update e r ((u : ZMod q) * e r)) T T := by
  refine trans_gate1 r _ e _ (fun a b => ?_) T hr
  rw [Umul_apply, Umul_apply]
  by_cases h : a = (u : ZMod q) * (b + e r)
  · rw [if_pos h, if_pos (by rw [h]; ring)]
  · rw [if_neg h, if_neg (fun h2 => h (by rw [mul_add, ← h2]; ring))]

lemma trans_neg (r : P) (e : P → ZMod q) (T : Set P) (hr : r ∉ T) :
    Trans (gate1 r (Umul q (-1))) e (Function.update e r (-e r)) T T := by
  have h := trans_mul r (-1) e T hr
  simp only [Units.val_neg, Units.val_one, neg_one_mul] at h
  exact h

end TransSec

/-! ### Stage 1: the child circuits in parallel -/

section Stage1

variable {q : ℕ} [NeZero q] (lam : ZMod q → ℝ) (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D)

/-- After the child circuits: the root keeps its shift, each child root carries its shift, the
deeper registers none. -/
def lift1 (e : VPosD (t + 1) D → ZMod q) : VPosD (t + 1) D → ZMod q := fun p =>
  VPosD.cases p (e (VPosD.root (t + 1) D))
    (fun r s p' => if p' = VPosD.root t ((D.br r).2 s) then e (VPosD.child r s p') else 0)

/-- The registers strictly below the child roots. -/
def Deep : Set (VPosD (t + 1) D) :=
  {p | VPosD.cases p False (fun r s p' => p' ≠ VPosD.root t ((D.br r).2 s))}

lemma rstr_lift1 (e : VPosD (t + 1) D → ZMod q) (r : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1)) :
    rstr t D (lift1 t D e) r s = rootOnly (VPosD.root t _) (rstr t D e r s) := by
  funext p'
  show (if p' = VPosD.root t ((D.br r).2 s) then e (VPosD.child r s p') else 0) =
    (if p' = VPosD.root t ((D.br r).2 s) then e (VPosD.child r s (VPosD.root t _)) else 0)
  by_cases h : p' = VPosD.root t ((D.br r).2 s)
  · rw [if_pos h, if_pos h, h]
  · rw [if_neg h, if_neg h]

lemma chPar_cov (e : VPosD (t + 1) D → ZMod q)
    (hIH : ∀ r s, ∃ φ : (VPosD t ((D.br r).2 s) → ZMod q) → ℂ,
      DepOn φ {p | p ≠ VPosD.root t ((D.br r).2 s)} ∧ UnitPh φ ∧
      CovM (chd lam t D a r s).2 (rstr t D e r s) (fun _ => 1)
        (rootOnly (VPosD.root t _) (rstr t D e r s)) φ) :
    ∃ φ₁, DepOn φ₁ (Deep t D) ∧ UnitPh φ₁ ∧
      CovM (chPar lam t D a) e (fun _ => 1) (lift1 t D e) φ₁ := by
  choose φs hφs using hIH
  refine ⟨fun x => ∏ r, ∏ s, φs r s (rstr t D x r s), ?_, ?_, ?_⟩
  · intro x y hxy
    refine Finset.prod_congr rfl (fun r _ => Finset.prod_congr rfl (fun s _ => ?_))
    exact (hφs r s).1 _ _ (fun p hp => hxy (VPosD.child r s p) hp)
  · intro x
    rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun r _ => ?_)
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun s _ => (hφs r s).2.1 _)
  · rw [covM_iff]
    intro x y
    have hent : ∀ r s, (chd lam t D a r s).2 (rstr t D x r s) (rstr t D (y + e) r s) =
        φs r s (rstr t D (x - lift1 t D e) r s) *
          (chd lam t D a r s).2 (rstr t D (x - lift1 t D e) r s) (rstr t D y r s) := by
      intro r s
      have h := (covM_iff _ _ _ _ _).mp (hφs r s).2.2 (rstr t D x r s) (rstr t D y r s)
      rw [mul_one] at h
      have e1 : rstr t D (y + e) r s = rstr t D y r s + rstr t D e r s := rfl
      have e2 : rstr t D (x - lift1 t D e) r s =
          rstr t D x r s - rootOnly (VPosD.root t _) (rstr t D e r s) := by
        rw [← rstr_lift1]
        rfl
      rw [e1, h, e2]
    unfold chPar
    have hroot : (x - lift1 t D e) (VPosD.root (t + 1) D) =
        x (VPosD.root (t + 1) D) - e (VPosD.root (t + 1) D) := rfl
    by_cases hc : x (VPosD.root (t + 1) D) = (y + e) (VPosD.root (t + 1) D)
    · rw [if_pos hc, if_pos (by rw [hroot, hc, Pi.add_apply]; ring), mul_one]
      simp only [hent]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      rw [← Finset.prod_mul_distrib]
    · rw [if_neg hc, if_neg (fun h => hc (by rw [Pi.add_apply, ← h, hroot]; ring)), mul_zero,
        zero_mul]

end Stage1

/-! ### Stage 2: the gates of one check branch -/

section Stage2

variable {q : ℕ} [NeZero q] (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D)

/-- The shifts after the multiplication gates `U_{×a_{r,s}}` for `s ∈ L`. -/
def mulChain (r : Fin (D.vdeg - 1)) :
    List (Fin ((D.br r).1 - 1)) → (VPosD (t + 1) D → ZMod q) → (VPosD (t + 1) D → ZMod q)
  | [], e => e
  | s :: L, e => mulChain r L (Function.update e (Rg t D r s)
      ((((a r s).1 : (ZMod q)ˣ) : ZMod q) * e (Rg t D r s)))

lemma trans_mulChain (r : Fin (D.vdeg - 1)) :
    ∀ (L : List (Fin ((D.br r).1 - 1))) (e : VPosD (t + 1) D → ZMod q) (T : Set (VPosD (t + 1) D)),
      (∀ s ∈ L, Rg t D r s ∉ T) →
      Trans (seqP (L.map (fun s => gate1 (Rg t D r s) (Umul q (((a r s).1 : (ZMod q)ˣ) : ZMod q)))))
        e (mulChain t D a r L e) T T
  | [], e, T, _ => trans_one e T
  | s :: L, e, T, hT => by
    rw [List.map_cons, seqP_cons]
    exact trans_comp (trans_mul (Rg t D r s) (a r s).1 e T (hT s List.mem_cons_self))
      (trans_mulChain r L _ T (fun s' hs' => hT s' (List.mem_cons_of_mem s hs')))

lemma mulChain_off (r : Fin (D.vdeg - 1)) :
    ∀ (L : List (Fin ((D.br r).1 - 1))) (e : VPosD (t + 1) D → ZMod q) (p : VPosD (t + 1) D),
      (∀ s ∈ L, p ≠ Rg t D r s) → mulChain t D a r L e p = e p
  | [], _, _, _ => rfl
  | s :: L, e, p, hp => by
    rw [mulChain, mulChain_off r L _ p (fun s' hs' => hp s' (List.mem_cons_of_mem s hs')),
      Function.update_of_ne (hp s List.mem_cons_self)]

lemma mulChain_on (r : Fin (D.vdeg - 1)) :
    ∀ (L : List (Fin ((D.br r).1 - 1))) (e : VPosD (t + 1) D → ZMod q), L.Nodup →
      ∀ s ∈ L, mulChain t D a r L e (Rg t D r s) =
        (((a r s).1 : (ZMod q)ˣ) : ZMod q) * e (Rg t D r s)
  | [], _, _, s, hs => absurd hs List.not_mem_nil
  | s' :: L, e, hnd, s, hs => by
    rw [List.nodup_cons] at hnd
    rw [mulChain]
    rcases List.mem_cons.mp hs with rfl | hs'
    · rw [mulChain_off t D a r L _ _ (fun s'' hs'' h => hnd.1 (by
        rw [← Rg_inj r _ _ h] at hs''
        exact hs'')), Function.update_self]
    · have hne : Rg t D r s ≠ Rg t D r s' := fun h => hnd.1 (by rw [← Rg_inj r _ _ h]; exact hs')
      rw [mulChain_on r L _ hnd.2 s hs', Function.update_of_ne hne]

/-- One herald step: `U_{×(-1)}` on `R_{r,s}`, then `U^⊞` on `(m_r, R_{r,s})`. -/
def herStep (r : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1)) (e : VPosD (t + 1) D → ZMod q) :
    VPosD (t + 1) D → ZMod q :=
  Function.update (Function.update (Function.update e (Rg t D r s) (-e (Rg t D r s))) (msgR t D r)
      ((Function.update e (Rg t D r s) (-e (Rg t D r s))) (msgR t D r) -
        (Function.update e (Rg t D r s) (-e (Rg t D r s))) (Rg t D r s))) (Rg t D r s) 0

def herChain (r : Fin (D.vdeg - 1)) :
    List (Fin ((D.br r).1 - 1)) → (VPosD (t + 1) D → ZMod q) → (VPosD (t + 1) D → ZMod q)
  | [], e => e
  | s :: L, e => herChain r L (herStep t D r s e)

lemma msgR_eq (r : Fin (D.vdeg - 1)) (h : 0 < (D.br r).1 - 1) : msgR t D r = Rg t D r ⟨0, h⟩ := by
  unfold msgR
  rw [dif_pos h]

lemma msgR_ne_Rg (r : Fin (D.vdeg - 1)) (h : 0 < (D.br r).1 - 1) (s : Fin ((D.br r).1 - 1))
    (hs : s.val ≠ 0) : msgR t D r ≠ Rg t D r s := by
  rw [msgR_eq t D r h]
  exact Rg_ne_of_s r r ⟨0, h⟩ s (fun h2 => hs h2.symm)

lemma trans_herChain (r : Fin (D.vdeg - 1)) (hJ : 0 < (D.br r).1 - 1) :
    ∀ (L : List (Fin ((D.br r).1 - 1))) (e : VPosD (t + 1) D → ZMod q) (T : Set (VPosD (t + 1) D)),
      (∀ s ∈ L, s.val ≠ 0) → msgR t D r ∉ T → (∀ s ∈ L, Rg t D r s ∉ T) → L.Nodup →
      Trans (seqP (L.flatMap (fun s => [gate1 (Rg t D r s) (Umul q (-1)),
          cgate2 (msgR t D r) (Rg t D r s) (fun _ => Ucheck q)])))
        e (herChain t D r L e) T (T ∪ {p | ∃ s ∈ L, p = Rg t D r s})
  | [], e, T, _, _, _, _ => by
    have : T ∪ {p | ∃ s ∈ ([] : List (Fin ((D.br r).1 - 1))), p = Rg t D r s} = T := by
      ext p
      simp
    rw [this]
    exact trans_one e T
  | s :: L, e, T, hs0, hm, hT, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, seqP_append, seqP_cons, seqP_cons, seqP_nil, Matrix.one_mul]
    have hms : msgR t D r ≠ Rg t D r s := msgR_ne_Rg t D r hJ s (hs0 s List.mem_cons_self)
    have h1 := trans_neg (Rg t D r s) e T (hT s List.mem_cons_self)
    have h2 := trans_check (msgR t D r) (Rg t D r s) hms
      (Function.update e (Rg t D r s) (-e (Rg t D r s))) T hm (hT s List.mem_cons_self)
    have h3 := trans_herChain r hJ L (herStep t D r s e) (insert (Rg t D r s) T)
      (fun s' hs' => hs0 s' (List.mem_cons_of_mem s hs'))
      (fun h => by
        rcases Set.mem_insert_iff.mp h with h' | h'
        · exact hms h'
        · exact hm h')
      (fun s' hs' h => by
        rcases Set.mem_insert_iff.mp h with h' | h'
        · exact hnd.1 (by rw [Rg_inj r _ _ h'] at hs'; exact hs')
        · exact hT s' (List.mem_cons_of_mem s hs') h')
      hnd.2
    have hset : insert (Rg t D r s) T ∪ {p | ∃ s' ∈ L, p = Rg t D r s'} =
        T ∪ {p | ∃ s' ∈ s :: L, p = Rg t D r s'} := by
      ext p
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_setOf_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨s', hs', h⟩)
        · exact Or.inr ⟨s, Or.inl rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨s', Or.inr hs', h⟩
      · rintro (h | ⟨s', (rfl | hs'), h⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨s', hs', h⟩
    rw [← hset]
    exact trans_comp (trans_comp h1 h2) h3

lemma herChain_off (r : Fin (D.vdeg - 1)) :
    ∀ (L : List (Fin ((D.br r).1 - 1))) (e : VPosD (t + 1) D → ZMod q) (p : VPosD (t + 1) D),
      p ≠ msgR t D r → (∀ s ∈ L, p ≠ Rg t D r s) → herChain t D r L e p = e p
  | [], _, _, _, _ => rfl
  | s :: L, e, p, hpm, hp => by
    rw [herChain, herChain_off r L _ p hpm (fun s' hs' => hp s' (List.mem_cons_of_mem s hs'))]
    unfold herStep
    rw [Function.update_of_ne (hp s List.mem_cons_self), Function.update_of_ne hpm,
      Function.update_of_ne (hp s List.mem_cons_self)]

lemma herChain_her (r : Fin (D.vdeg - 1)) (hJ : 0 < (D.br r).1 - 1) :
    ∀ (L : List (Fin ((D.br r).1 - 1))) (e : VPosD (t + 1) D → ZMod q), (∀ s ∈ L, s.val ≠ 0) →
      ∀ s ∈ L, herChain t D r L e (Rg t D r s) = 0
  | [], _, _, s, hs => absurd hs List.not_mem_nil
  | s' :: L, e, h0, s, hs => by
    rw [herChain]
    by_cases hsL : s ∈ L
    · exact herChain_her r hJ L _ (fun s'' hs'' => h0 s'' (List.mem_cons_of_mem s' hs'')) s hsL
    · have hss : s = s' := by
        rcases List.mem_cons.mp hs with h | h
        · exact h
        · exact absurd h hsL
      subst hss
      rw [herChain_off t D r L _ _ (Ne.symm (msgR_ne_Rg t D r hJ s (h0 s hs)))
        (fun s'' hs'' h => hsL (by rw [Rg_inj r _ _ h]; exact hs''))]
      unfold herStep
      rw [Function.update_self]

lemma herChain_msg (r : Fin (D.vdeg - 1)) (hJ : 0 < (D.br r).1 - 1) :
    ∀ (L : List (Fin ((D.br r).1 - 1))) (e : VPosD (t + 1) D → ZMod q), (∀ s ∈ L, s.val ≠ 0) →
      L.Nodup → herChain t D r L e (msgR t D r) =
        e (msgR t D r) + (L.map (fun s => e (Rg t D r s))).sum
  | [], _, _, _ => by simp [herChain]
  | s :: L, e, h0, hnd => by
    rw [List.nodup_cons] at hnd
    have hms : msgR t D r ≠ Rg t D r s := msgR_ne_Rg t D r hJ s (h0 s List.mem_cons_self)
    rw [herChain, herChain_msg r hJ L _ (fun s' hs' => h0 s' (List.mem_cons_of_mem s hs')) hnd.2]
    have hstep_m : herStep t D r s e (msgR t D r) = e (msgR t D r) + e (Rg t D r s) := by
      unfold herStep
      rw [Function.update_of_ne hms, Function.update_self, Function.update_of_ne hms,
        Function.update_self]
      ring
    have hstep_o : ∀ s' ∈ L, herStep t D r s e (Rg t D r s') = e (Rg t D r s') := by
      intro s' hs'
      have hne : Rg t D r s' ≠ Rg t D r s := fun h => hnd.1 (by rw [← Rg_inj r _ _ h]; exact hs')
      have hne' : Rg t D r s' ≠ msgR t D r := Ne.symm (msgR_ne_Rg t D r hJ s'
        (h0 s' (List.mem_cons_of_mem s hs')))
      unfold herStep
      rw [Function.update_of_ne hne, Function.update_of_ne hne', Function.update_of_ne hne]
    rw [hstep_m, List.map_cons, List.sum_cons]
    rw [List.map_congr_left (fun s' hs' => hstep_o s' hs')]
    ring

end Stage2

/-! ### Stage 2: all check branches -/

section Stage2b

variable {q : ℕ} [NeZero q] (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D)

/-- The herald children `s ≠ 0` of branch `r`. -/
def herL (r : Fin (D.vdeg - 1)) : List (Fin ((D.br r).1 - 1)) :=
  (List.finRange ((D.br r).1 - 1)).filter (fun s => s.val ≠ 0)

/-- The shifts after the gates of branch `r`. -/
def branchOut (r : Fin (D.vdeg - 1)) (e : VPosD (t + 1) D → ZMod q) : VPosD (t + 1) D → ZMod q :=
  if 0 < (D.br r).1 - 1 then
    Function.update (herChain t D r (herL t D r) (mulChain t D a r (List.finRange _) e)) (msgR t D r)
      (-(herChain t D r (herL t D r) (mulChain t D a r (List.finRange _) e)) (msgR t D r))
  else e

lemma herL_mem (r : Fin (D.vdeg - 1)) (s : Fin ((D.br r).1 - 1)) : s ∈ herL t D r ↔ s.val ≠ 0 := by
  simp [herL]

lemma herL_nodup (r : Fin (D.vdeg - 1)) : (herL t D r).Nodup :=
  (List.nodup_finRange _).filter _

lemma trans_chkG (r : Fin (D.vdeg - 1)) (e : VPosD (t + 1) D → ZMod q) (T : Set (VPosD (t + 1) D))
    (hT : ∀ s, Rg t D r s ∉ T) (hm : msgR t D r ∉ T) :
    Trans (seqP (chkG t D a r)) e (branchOut t D a r e) T
      (T ∪ {p | ∃ s ∈ herL t D r, p = Rg t D r s}) := by
  unfold chkG branchOut
  by_cases hJ : 0 < (D.br r).1 - 1
  · rw [if_pos hJ, if_pos hJ, seqP_append, seqP_append]
    have h1 := trans_mulChain t D a r (List.finRange _) e T (fun s _ => hT s)
    have h2 := trans_herChain t D r hJ (herL t D r) (mulChain t D a r (List.finRange _) e) T
      (fun s hs => (herL_mem t D r s).mp hs) hm (fun s _ => hT s) (herL_nodup t D r)
    have h3 := trans_neg (msgR t D r)
      (herChain t D r (herL t D r) (mulChain t D a r (List.finRange _) e))
      (T ∪ {p | ∃ s ∈ herL t D r, p = Rg t D r s}) (fun h => by
        rcases h with h | ⟨s, hs, h⟩
        · exact hm h
        · exact msgR_ne_Rg t D r hJ s ((herL_mem t D r s).mp hs) h)
    have h4 := trans_comp (trans_comp h1 h2) h3
    rw [seqP_cons, seqP_nil, Matrix.one_mul]
    exact h4
  · rw [if_neg hJ, if_neg hJ, seqP_nil]
    have : T ∪ {p | ∃ s ∈ herL t D r, p = Rg t D r s} = T := by
      ext p
      constructor
      · rintro (h | ⟨s, _, _⟩)
        · exact h
        · exact absurd s.isLt (by omega)
      · exact fun h => Or.inl h
    rw [this]
    exact trans_one e T

lemma branchOut_off (r : Fin (D.vdeg - 1)) (e : VPosD (t + 1) D → ZMod q) (p : VPosD (t + 1) D)
    (hp : ∀ s, p ≠ Rg t D r s) : branchOut t D a r e p = e p := by
  unfold branchOut
  by_cases hJ : 0 < (D.br r).1 - 1
  · rw [if_pos hJ]
    have hpm : p ≠ msgR t D r := by rw [msgR_eq t D r hJ]; exact hp _
    rw [Function.update_of_ne hpm, herChain_off t D r _ _ p hpm (fun s _ => hp s),
      mulChain_off t D a r _ _ p (fun s _ => hp s)]
  · rw [if_neg hJ]

lemma branchOut_her (r : Fin (D.vdeg - 1)) (e : VPosD (t + 1) D → ZMod q)
    (s : Fin ((D.br r).1 - 1)) (hs : s.val ≠ 0) : branchOut t D a r e (Rg t D r s) = 0 := by
  have hJ : 0 < (D.br r).1 - 1 := by have := s.isLt; omega
  unfold branchOut
  rw [if_pos hJ, Function.update_of_ne (Ne.symm (msgR_ne_Rg t D r hJ s hs)),
    herChain_her t D r hJ _ _ (fun s' hs' => (herL_mem t D r s').mp hs') s
      ((herL_mem t D r s).mpr hs)]

lemma branchOut_msg (r : Fin (D.vdeg - 1)) (e : VPosD (t + 1) D → ZMod q)
    (hJ : 0 < (D.br r).1 - 1) :
    branchOut t D a r e (msgR t D r) =
      -∑ s, (((a r s).1 : (ZMod q)ˣ) : ZMod q) * e (Rg t D r s) := by
  unfold branchOut
  rw [if_pos hJ, Function.update_self, herChain_msg t D r hJ _ _
    (fun s' hs' => (herL_mem t D r s').mp hs') (herL_nodup t D r)]
  have hm0 : msgR t D r = Rg t D r ⟨0, hJ⟩ := msgR_eq t D r hJ
  rw [hm0, mulChain_on t D a r _ e (List.nodup_finRange _) ⟨0, hJ⟩ (List.mem_finRange _)]
  rw [List.map_congr_left (fun s hs => mulChain_on t D a r _ e (List.nodup_finRange _) s
    (List.mem_finRange s))]
  rw [← List.sum_toFinset _ (herL_nodup t D r)]
  have hfin : (herL t D r).toFinset = Finset.univ.erase ⟨0, hJ⟩ := by
    ext s
    rw [List.mem_toFinset, herL_mem, Finset.mem_erase]
    simp [Fin.ext_iff]
  rw [hfin, Finset.add_sum_erase Finset.univ
    (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q) * e (Rg t D r s)) (Finset.mem_univ _)]

/-- The shifts after the branches in `L`. -/
def brChain : List (Fin (D.vdeg - 1)) → (VPosD (t + 1) D → ZMod q) → (VPosD (t + 1) D → ZMod q)
  | [], e => e
  | r :: L, e => brChain L (branchOut t D a r e)

/-- The heralds of the branches in `L`. -/
def herOf (L : List (Fin (D.vdeg - 1))) : Set (VPosD (t + 1) D) :=
  {p | ∃ r ∈ L, ∃ s ∈ herL t D r, p = Rg t D r s}

lemma trans_brChain : ∀ (L : List (Fin (D.vdeg - 1))) (e : VPosD (t + 1) D → ZMod q)
    (T : Set (VPosD (t + 1) D)), L.Nodup → (∀ r ∈ L, ∀ s, Rg t D r s ∉ T) →
    (∀ r ∈ L, msgR t D r ∉ T) →
    Trans (seqP (L.flatMap (chkG t D a))) e (brChain t D a L e) T (T ∪ herOf t D L)
  | [], e, T, _, _, _ => by
    have : T ∪ herOf t D ([] : List (Fin (D.vdeg - 1))) = T := by
      ext p
      simp [herOf]
    rw [this]
    exact trans_one e T
  | r :: L, e, T, hnd, hT, hm => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, seqP_append]
    have h1 := trans_chkG t D a r e T (hT r List.mem_cons_self) (hm r List.mem_cons_self)
    have h2 := trans_brChain L (branchOut t D a r e) (T ∪ {p | ∃ s ∈ herL t D r, p = Rg t D r s})
      hnd.2
      (fun r' hr' s h => by
        rcases h with h | ⟨s', _, h⟩
        · exact hT r' (List.mem_cons_of_mem r hr') s h
        · exact Rg_ne_of_r r' r s s' (fun h2 => hnd.1 (h2 ▸ hr')) h)
      (fun r' hr' h => by
        rcases h with h | ⟨s', _, h⟩
        · exact hm r' (List.mem_cons_of_mem r hr') h
        · unfold msgR at h
          split_ifs at h with hJ'
          · exact Rg_ne_of_r r' r _ s' (fun h2 => hnd.1 (h2 ▸ hr')) h
          · exact child_ne_root r s' _ h.symm)
    have hset : T ∪ {p | ∃ s ∈ herL t D r, p = Rg t D r s} ∪ herOf t D L = T ∪ herOf t D (r :: L) := by
      ext p
      simp only [herOf, Set.mem_union, Set.mem_setOf_eq, List.mem_cons]
      constructor
      · rintro ((h | ⟨s, hs, h⟩) | ⟨r', hr', s, hs, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨r, Or.inl rfl, s, hs, h⟩
        · exact Or.inr ⟨r', Or.inr hr', s, hs, h⟩
      · rintro (h | ⟨r', (rfl | hr'), s, hs, h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨s, hs, h⟩)
        · exact Or.inr ⟨r', hr', s, hs, h⟩
    rw [← hset]
    exact trans_comp h1 h2

lemma brChain_off : ∀ (L : List (Fin (D.vdeg - 1))) (e : VPosD (t + 1) D → ZMod q)
    (p : VPosD (t + 1) D), (∀ r ∈ L, ∀ s, p ≠ Rg t D r s) → brChain t D a L e p = e p
  | [], _, _, _ => rfl
  | r :: L, e, p, hp => by
    rw [brChain, brChain_off L _ p (fun r' hr' s => hp r' (List.mem_cons_of_mem r hr') s),
      branchOut_off t D a r e p (fun s => hp r List.mem_cons_self s)]

lemma branchOut_local (r : Fin (D.vdeg - 1)) (e e' : VPosD (t + 1) D → ZMod q)
    (he : ∀ s, e' (Rg t D r s) = e (Rg t D r s)) (s : Fin ((D.br r).1 - 1)) :
    branchOut t D a r e' (Rg t D r s) = branchOut t D a r e (Rg t D r s) := by
  by_cases hs : s.val = 0
  · have hJ : 0 < (D.br r).1 - 1 := by have := s.isLt; omega
    have hsm : Rg t D r s = msgR t D r := by
      rw [msgR_eq t D r hJ]
      congr 1
      exact Fin.ext hs
    rw [hsm, branchOut_msg t D a r e' hJ, branchOut_msg t D a r e hJ]
    simp only [he]
  · rw [branchOut_her t D a r e' s hs, branchOut_her t D a r e s hs]

lemma brChain_branch : ∀ (L : List (Fin (D.vdeg - 1))) (e : VPosD (t + 1) D → ZMod q),
    L.Nodup → ∀ r ∈ L, ∀ s, brChain t D a L e (Rg t D r s) = branchOut t D a r e (Rg t D r s)
  | [], _, _, r, hr, _ => absurd hr List.not_mem_nil
  | r₁ :: L, e, hnd, r, hr, s => by
    rw [List.nodup_cons] at hnd
    rw [brChain]
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [brChain_off t D a L _ _ (fun r' hr' s' h => Rg_ne_of_r r r' s s'
        (fun h2 => hnd.1 (h2 ▸ hr')) h)]
    · rw [brChain_branch L _ hnd.2 r hr' s]
      have hne : r ≠ r₁ := fun h => hnd.1 (h ▸ hr')
      exact branchOut_local t D a r e _ (fun s' => branchOut_off t D a r₁ e _
        (fun s'' => Rg_ne_of_r r r₁ s' s'' hne)) s

end Stage2b

/-! ### Stage 3: the bit-node fold -/

section Stage3

variable {q : ℕ} [NeZero q] (lam : ZMod q → ℝ) (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D)

/-- Zero the message registers of the branches in `L`. -/
def zeroCh (L : List (Fin (D.vdeg - 1))) (e : VPosD (t + 1) D → ZMod q) : VPosD (t + 1) D → ZMod q :=
  L.foldl (fun e r => Function.update e (msgR t D r) 0) e

/-- Supported on the root and the message registers. -/
def SuppRM (e : VPosD (t + 1) D → ZMod q) : Prop :=
  ∀ p, p ≠ VPosD.root (t + 1) D → (∀ r (h : 0 < (D.br r).1 - 1), p ≠ Rg t D r ⟨0, h⟩) → e p = 0

lemma agree0_sub (e : VPosD (t + 1) D → ZMod q) (he : SuppRM t D e) (x : VPosD (t + 1) D → ZMod q) :
    Agree0 (x - e) x := by
  intro p hp hr
  rw [Pi.sub_apply, he p hp hr, sub_zero]

lemma suppRM_update (e : VPosD (t + 1) D → ZMod q) (he : SuppRM t D e) (p₀ : VPosD (t + 1) D)
    (v : ZMod q) (hp₀ : p₀ = VPosD.root (t + 1) D ∨ ∃ r h, p₀ = Rg t D r ⟨0, h⟩) :
    SuppRM t D (Function.update e p₀ v) := by
  intro p hp hr
  have hne : p ≠ p₀ := by
    rintro rfl
    rcases hp₀ with h | ⟨r, h, h'⟩
    · exact hp h
    · exact hr r h h'
  rw [Function.update_of_ne hne, he p hp hr]

lemma msgR_eq_or (r : Fin (D.vdeg - 1)) :
    msgR t D r = VPosD.root (t + 1) D ∨ ∃ r' h, msgR t D r = Rg t D r' ⟨0, h⟩ := by
  unfold msgR
  split_ifs with h
  · exact Or.inr ⟨r, h, rfl⟩
  · exact Or.inl rfl

lemma msgR_ne_msgR (r r' : Fin (D.vdeg - 1)) (h : 0 < (D.br r).1 - 1) (h' : 0 < (D.br r').1 - 1)
    (hne : r ≠ r') : msgR t D r ≠ msgR t D r' := by
  rw [msgR_eq t D r h, msgR_eq t D r' h']
  exact Rg_ne_of_r r r' _ _ hne

lemma trans_bit (r₁ r₂ : VPosD (t + 1) D) (hr : r₁ ≠ r₂)
    (f g : (VPosD (t + 1) D → ZMod q) → ZMod q → ℝ) (e : VPosD (t + 1) D → ZMod q)
    (he12 : e r₁ = e r₂)
    (hinv : ∀ x, f (x - Function.update (Function.update e r₁ (e r₁)) r₂ 0) = f x ∧
      g (x - Function.update (Function.update e r₁ (e r₁)) r₂ 0) = g x)
    (T : Set (VPosD (t + 1) D)) (h1 : r₁ ∉ T) (h2 : r₂ ∉ T) :
    Trans (cgate2 r₁ r₂ (fun x => Ubit (f x) (g x))) e (Function.update e r₂ 0) T T := by
  have h := trans_cgate2 r₁ r₂ hr (fun x => Ubit (f x) (g x)) e (e r₁) (fun _ => 1)
    (fun _ => by simp) (fun x a b c d => by rw [← he12, Ubit_cov, one_mul])
    (fun x => by simp only [(hinv x).1, (hinv x).2]) T T h1 h2
    (fun φ hφ => fun x y hxy => by simp only [mul_one]; exact hφ x y hxy)
  rwa [Function.update_eq_self] at h

lemma fold_gen (r₀ : Fin (D.vdeg - 1)) (h₀ : 0 < (D.br r₀).1 - 1) (T : Set (VPosD (t + 1) D)) :
    ∀ (L : List (Fin (D.vdeg - 1))) (f : (VPosD (t + 1) D → ZMod q) → ZMod q → ℝ)
      (gs : List (Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ))
      (e : VPosD (t + 1) D → ZMod q),
      L.Nodup → (∀ r ∈ L, 0 < (D.br r).1 - 1 ∧ r ≠ r₀) →
      (∀ x x', Agree0 x x' → f x = f x') →
      (∀ r ∈ L, e (msgR t D r) = e (msgR t D r₀)) → SuppRM t D e →
      msgR t D r₀ ∉ T → (∀ r ∈ L, msgR t D r ∉ T) →
      ∃ f' gs', L.foldl (foldStep lam t D a) (some r₀, f, gs) = (some r₀, f', gs ++ gs') ∧
        (∀ x x', Agree0 x x' → f' x = f' x') ∧ Trans (seqP gs') e (zeroCh t D L e) T T
  | [], f, gs, e, _, _, hf, _, _, _, _ => ⟨f, [], by simp, hf, trans_one e T⟩
  | r :: L, f, gs, e, hnd, hL, hf, heq, hsupp, hT₀, hT => by
    rw [List.nodup_cons] at hnd
    have hr := hL r List.mem_cons_self
    have hmr : msgR t D r₀ ≠ msgR t D r := msgR_ne_msgR t D r₀ r h₀ hr.1 (Ne.symm hr.2)
    set f₁ : (VPosD (t + 1) D → ZMod q) → ZMod q → ℝ :=
      fun x => bitEigen (f x) (msgE lam t D a r x) with hf₁
    set g : Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ :=
      cgate2 (msgR t D r₀) (msgR t D r) (fun x => Ubit (f x) (msgE lam t D a r x)) with hg
    have hstep : foldStep lam t D a (some r₀, f, gs) r = (some r₀, f₁, gs ++ [g]) := rfl
    have hf₁inv : ∀ x x', Agree0 x x' → f₁ x = f₁ x' := by
      intro x x' hA
      simp only [hf₁]
      rw [hf x x' hA, out_noroot.msgE_inv lam t D a x x' hA r]
    have hsupp₁ : SuppRM t D (Function.update e (msgR t D r) 0) :=
      suppRM_update t D e hsupp _ 0 (msgR_eq_or t D r)
    obtain ⟨f', gs'', hres, hf', htr⟩ := fold_gen r₀ h₀ T L f₁ (gs ++ [g])
      (Function.update e (msgR t D r) 0) hnd.2
      (fun r' hr' => hL r' (List.mem_cons_of_mem r hr')) hf₁inv
      (fun r' hr' => by
        have h1 : msgR t D r' ≠ msgR t D r := msgR_ne_msgR t D r' r
          (hL r' (List.mem_cons_of_mem r hr')).1 hr.1 (fun h => hnd.1 (h ▸ hr'))
        rw [Function.update_of_ne h1, Function.update_of_ne hmr,
          heq r' (List.mem_cons_of_mem r hr')])
      hsupp₁ hT₀ (fun r' hr' => hT r' (List.mem_cons_of_mem r hr'))
    refine ⟨f', g :: gs'', ?_, hf', ?_⟩
    · rw [List.foldl_cons, hstep, hres]
      simp
    · rw [seqP_cons]
      have hsuppE : SuppRM t D (Function.update (Function.update e (msgR t D r₀)
          (e (msgR t D r₀))) (msgR t D r) 0) := by
        rw [Function.update_eq_self]
        exact hsupp₁
      have hg' := trans_bit t D (msgR t D r₀) (msgR t D r) hmr f (msgE lam t D a r) e
        (heq r List.mem_cons_self).symm
        (fun x => ⟨hf _ _ (agree0_sub t D _ hsuppE x),
          out_noroot.msgE_inv lam t D a _ _ (agree0_sub t D _ hsuppE x) r⟩)
        T hT₀ (hT r List.mem_cons_self)
      exact trans_comp hg' htr

lemma zeroCh_apply : ∀ (L : List (Fin (D.vdeg - 1))) (e : VPosD (t + 1) D → ZMod q)
    (p : VPosD (t + 1) D), zeroCh t D L e p = if ∃ r ∈ L, p = msgR t D r then 0 else e p
  | [], e, p => by simp [zeroCh]
  | r :: L, e, p => by
    have : zeroCh t D (r :: L) e = zeroCh t D L (Function.update e (msgR t D r) 0) := rfl
    rw [this, zeroCh_apply L _ p]
    by_cases h1 : ∃ r' ∈ L, p = msgR t D r'
    · rw [if_pos h1, if_pos (by obtain ⟨r', hr', h⟩ := h1; exact ⟨r', List.mem_cons_of_mem r hr', h⟩)]
    · rw [if_neg h1]
      by_cases h2 : p = msgR t D r
      · rw [h2, Function.update_self, if_pos ⟨r, List.mem_cons_self, rfl⟩]
      · rw [Function.update_of_ne h2, if_neg]
        rintro ⟨r', hr', h⟩
        rcases List.mem_cons.mp hr' with rfl | hr''
        · exact h2 h
        · exact h1 ⟨r', hr'', h⟩

end Stage3

/-! ### The covariance of the whole circuit -/

section Main

variable {q : ℕ} [NeZero q] (lam : ZMod q → ℝ)

lemma pos_cases {t : ℕ} {D : DTree (t + 1)} (p : VPosD (t + 1) D) :
    p = VPosD.root (t + 1) D ∨ ∃ r s p', p = VPosD.child r s p' := by
  change Option (Σ r : Fin (D.vdeg - 1), Σ s : Fin ((D.br r).1 - 1), VPosD t ((D.br r).2 s)) at p
  rcases p with _ | ⟨r, s, p'⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨r, s, p', rfl⟩

lemma rootOnly_eq {P : Type} [DecidableEq P] (r : P) (e e' : P → ZMod q) (h : e r = e' r) :
    rootOnly r e = rootOnly r e' := by
  funext p
  unfold rootOnly
  rw [h]

lemma trans_out (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D)
    (e₂ : VPosD (t + 1) D → ZMod q) (u : ZMod q) (hroot : e₂ (VPosD.root (t + 1) D) = u)
    (hmsg : ∀ r (h : 0 < (D.br r).1 - 1), e₂ (msgR t D r) = u) (hsupp : SuppRM t D e₂)
    (T : Set (VPosD (t + 1) D)) (hT : VPosD.root (t + 1) D ∉ T)
    (hTm : ∀ r, 0 < (D.br r).1 - 1 → msgR t D r ∉ T) :
    Trans (seqP (outR lam t D a).2) e₂ (rootOnly (VPosD.root (t + 1) D) e₂) T T := by
  set rs := (List.finRange (D.vdeg - 1)).filter (fun r => 0 < (D.br r).1 - 1) with hrs
  have hmem : ∀ r, r ∈ rs ↔ 0 < (D.br r).1 - 1 := by
    intro r
    simp [hrs]
  have hnd : rs.Nodup := (List.nodup_finRange _).filter _
  have hfold : foldR lam t D a = rs.foldl (foldStep lam t D a) (none, fun _ => lam, []) := rfl
  cases hrs' : rs with
  | nil =>
    have hF : foldR lam t D a = (none, fun _ => lam, []) := by rw [hfold, hrs']; rfl
    have hO : (outR lam t D a).2 = [] := by unfold outR; rw [hF]
    rw [hO, seqP_nil]
    have : rootOnly (VPosD.root (t + 1) D) e₂ = e₂ := by
      funext p
      unfold rootOnly
      by_cases hp : p = VPosD.root (t + 1) D
      · rw [if_pos hp, hp]
      · rw [if_neg hp, hsupp p hp (fun r h => absurd ((hmem r).mpr h) (by rw [hrs']; simp))]
    rw [this]
    exact trans_one e₂ T
  | cons r₀ L' =>
    have h₀ : 0 < (D.br r₀).1 - 1 := (hmem r₀).mp (by rw [hrs']; exact List.mem_cons_self)
    have hnd' : (r₀ :: L').Nodup := hrs' ▸ hnd
    rw [List.nodup_cons] at hnd'
    have hL' : ∀ r ∈ L', 0 < (D.br r).1 - 1 ∧ r ≠ r₀ := fun r hr =>
      ⟨(hmem r).mp (by rw [hrs']; exact List.mem_cons_of_mem _ hr), fun h => hnd'.1 (h ▸ hr)⟩
    obtain ⟨f', gs', hres, hf', htr⟩ := fold_gen lam t D a r₀ h₀ T L' (msgE lam t D a r₀) [] e₂
      hnd'.2 hL' (fun x x' hA => out_noroot.msgE_inv lam t D a x x' hA r₀)
      (fun r hr => by rw [hmsg r (hL' r hr).1, hmsg r₀ h₀]) hsupp (hTm r₀ h₀)
      (fun r hr => hTm r (hL' r hr).1)
    have hF : foldR lam t D a = (some r₀, f', [] ++ gs') := by
      rw [hfold, hrs', List.foldl_cons]
      exact hres
    have hO : (outR lam t D a).2 = ([] ++ gs') ++ [cgate2 (VPosD.root (t + 1) D) (msgR t D r₀)
        (fun x => Ubit lam (f' x))] := by
      unfold outR
      rw [hF]
    rw [hO, List.nil_append, seqP_append, seqP_cons, seqP_nil, Matrix.one_mul]
    set e₃ := zeroCh t D L' e₂ with he₃
    have hz := zeroCh_apply t D L' e₂
    have hroot3 : e₃ (VPosD.root (t + 1) D) = u := by
      rw [he₃, hz, if_neg, hroot]
      rintro ⟨r, hr, h⟩
      rw [msgR_eq t D r (hL' r hr).1] at h
      exact child_ne_root r _ _ h.symm
    have hmsg3 : e₃ (msgR t D r₀) = u := by
      rw [he₃, hz, if_neg, hmsg r₀ h₀]
      rintro ⟨r, hr, h⟩
      exact msgR_ne_msgR t D r₀ r h₀ (hL' r hr).1 (fun h2 => (hL' r hr).2 h2.symm) h
    have hsupp3 : SuppRM t D e₃ := by
      intro p hp hr
      rw [he₃, hz]
      split_ifs
      · rfl
      · exact hsupp p hp hr
    have hmr : VPosD.root (t + 1) D ≠ msgR t D r₀ := by
      rw [msgR_eq t D r₀ h₀]
      exact (child_ne_root r₀ _ _).symm
    have hsuppF : SuppRM t D (Function.update (Function.update e₃ (VPosD.root (t + 1) D)
        (e₃ (VPosD.root (t + 1) D))) (msgR t D r₀) 0) := by
      rw [Function.update_eq_self]
      exact suppRM_update t D e₃ hsupp3 _ 0 (msgR_eq_or t D r₀)
    have hgF := trans_bit t D (VPosD.root (t + 1) D) (msgR t D r₀) hmr (fun _ => lam) f' e₃
      (by rw [hroot3, hmsg3]) (fun x => ⟨rfl, hf' _ _ (agree0_sub t D _ hsuppF x)⟩) T hT (hTm r₀ h₀)
    have hfinal : Function.update e₃ (msgR t D r₀) 0 = rootOnly (VPosD.root (t + 1) D) e₂ := by
      funext p
      unfold rootOnly
      by_cases hp : p = VPosD.root (t + 1) D
      · rw [if_pos hp, hp, Function.update_of_ne hmr, hroot3, hroot]
      · rw [if_neg hp]
        by_cases hp0 : p = msgR t D r₀
        · rw [hp0, Function.update_self]
        · rw [Function.update_of_ne hp0, he₃, hz]
          split_ifs with h
          · rfl
          · refine hsupp p hp (fun r hr hpr => ?_)
            have hrr : r ∈ r₀ :: L' := by rw [← hrs']; exact (hmem r).mpr hr
            rcases List.mem_cons.mp hrr with rfl | hr'
            · exact hp0 (by rw [msgR_eq t D r hr]; exact hpr)
            · exact h ⟨r, hr', by rw [msgR_eq t D r hr]; exact hpr⟩
    rw [← hfinal]
    exact trans_comp htr hgF

/-- **Covariance of the BPQM circuit.** If the shifts `e` satisfy the parity checks of the tree,
then `U Sh(e) = (Sh(e_root) ⊗ diag φ) U` for a phase `φ` not depending on the root register. -/
theorem bpqm_cov : ∀ (t : ℕ) (D : DTree t) (a : TrajD q t D) (e : VPosD t D → ZMod q),
    TreeCode t D a e → ∃ φ, DepOn φ {p | p ≠ VPosD.root t D} ∧ UnitPh φ ∧
      CovM (bpqmU lam t D a) e (fun _ => 1) (rootOnly (VPosD.root t D) e) φ
  | 0, D, a, e, _ => by
    refine ⟨fun _ => 1, fun _ _ _ => rfl, fun _ => by simp, ?_⟩
    have : rootOnly (VPosD.root 0 D) e = e := by
      funext p
      unfold rootOnly
      rw [if_pos (show p = VPosD.root 0 D from rfl)]
      rfl
    rw [this]
    exact covM_one e _
  | t + 1, D, a, e, hTC => by
    have hIH : ∀ r s, ∃ φ : (VPosD t ((D.br r).2 s) → ZMod q) → ℂ,
        DepOn φ {p | p ≠ VPosD.root t ((D.br r).2 s)} ∧ UnitPh φ ∧
        CovM (chd lam t D a r s).2 (rstr t D e r s) (fun _ => 1)
          (rootOnly (VPosD.root t _) (rstr t D e r s)) φ :=
      fun r s => bpqm_cov t ((D.br r).2 s) (a r s).2 (rstr t D e r s) (hTC.2 r s)
    obtain ⟨φ₁, hφ₁, hu₁, hc₁⟩ := chPar_cov lam t D a e hIH
    set e₂ := brChain t D a (List.finRange (D.vdeg - 1)) (lift1 t D e) with he₂
    set T₂ := Deep t D ∪ herOf t D (List.finRange (D.vdeg - 1)) with hT₂
    have hRgDeep : ∀ r s, Rg t D r s ∉ Deep t D := fun r s h => h rfl
    have hrootT : VPosD.root (t + 1) D ∉ T₂ := by
      rintro (h | ⟨r, _, s, _, h⟩)
      · exact h
      · exact child_ne_root r s _ h.symm
    have hmsgT : ∀ r, 0 < (D.br r).1 - 1 → msgR t D r ∉ T₂ := by
      intro r hr h
      rw [msgR_eq t D r hr] at h
      rcases h with h | ⟨r', _, s', hs', h⟩
      · exact hRgDeep r _ h
      · by_cases hrr : r = r'
        · subst hrr
          exact Rg_ne_of_s r r ⟨0, hr⟩ s' (fun h2 => ((herL_mem t D r s').mp hs') h2.symm) h
        · exact Rg_ne_of_r r r' _ s' hrr h
    have h2 := trans_brChain t D a (List.finRange (D.vdeg - 1)) (lift1 t D e) (Deep t D)
      (List.nodup_finRange _) (fun r _ s => hRgDeep r s)
      (fun r _ h => by
        unfold msgR at h
        split_ifs at h
        · exact hRgDeep r _ h
        · exact h)
    -- the shifts after stage 2
    have hroot2 : e₂ (VPosD.root (t + 1) D) = e (VPosD.root (t + 1) D) := by
      rw [he₂, brChain_off t D a _ _ _ (fun r _ s h => child_ne_root r s _ h.symm)]
      rfl
    have hlift : ∀ r s, lift1 t D e (Rg t D r s) = e (Rg t D r s) := by
      intro r s
      show (if VPosD.root t ((D.br r).2 s) = VPosD.root t ((D.br r).2 s) then
        e (VPosD.child r s (VPosD.root t _)) else 0) = _
      rw [if_pos rfl]
      rfl
    have hmsg2 : ∀ r (h : 0 < (D.br r).1 - 1), e₂ (msgR t D r) = e (VPosD.root (t + 1) D) := by
      intro r h
      have hrel := hTC.1 r
      rw [he₂, msgR_eq t D r h, brChain_branch t D a _ _ (List.nodup_finRange _) r
        (List.mem_finRange r), ← msgR_eq t D r h, branchOut_msg t D a r _ h]
      simp only [hlift]
      have : ∑ s, (((a r s).1 : (ZMod q)ˣ) : ZMod q) * e (Rg t D r s) =
          -e (VPosD.root (t + 1) D) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact hrel
      rw [this, neg_neg]
    have hsupp2 : SuppRM t D e₂ := by
      intro p hp hr
      rcases pos_cases p with h | ⟨r, s, p', rfl⟩
      · exact absurd h hp
      · by_cases hp' : p' = VPosD.root t ((D.br r).2 s)
        · subst hp'
          have hs : s.val ≠ 0 := by
            intro hs0
            have hJ : 0 < (D.br r).1 - 1 := by have := s.isLt; omega
            have hs' : s = ⟨0, hJ⟩ := Fin.ext hs0
            subst hs'
            exact hr r hJ rfl
          show e₂ (Rg t D r s) = 0
          rw [he₂, brChain_branch t D a _ _ (List.nodup_finRange _) r (List.mem_finRange r) s]
          exact branchOut_her t D a r _ s hs
        · rw [he₂, brChain_off t D a _ _ _ (fun r' _ s' => child_ne_cr r s p' hp' r' s')]
          show (if p' = VPosD.root t ((D.br r).2 s) then e (VPosD.child r s p') else 0) = 0
          rw [if_neg hp']
    have h3 := trans_out lam t D a e₂ (e (VPosD.root (t + 1) D)) hroot2 hmsg2 hsupp2 T₂ hrootT hmsgT
    obtain ⟨φ₂, hφ₂, hu₂, hc₂⟩ := h2 φ₁ hφ₁ hu₁
    obtain ⟨φ₃, hφ₃, hu₃, hc₃⟩ := h3 φ₂ hφ₂ hu₂
    refine ⟨φ₃, depOn_mono hφ₃ (fun p hp => ?_), hu₃, ?_⟩
    · show p ≠ VPosD.root (t + 1) D
      intro h
      rw [h] at hp
      exact hrootT hp
    · have hU : bpqmU lam (t + 1) D a = seqP (outR lam t D a).2 *
          (seqP ((List.finRange (D.vdeg - 1)).flatMap (chkG t D a)) * chPar lam t D a) := by
        unfold bpqmU
        rw [bpqm_succ_eq]
        show seqP ([chPar lam t D a] ++ (List.finRange (D.vdeg - 1)).flatMap (chkG t D a) ++
          (outR lam t D a).2) = _
        rw [seqP_append, seqP_append, seqP_cons, seqP_nil, Matrix.one_mul]
      rw [hU, rootOnly_eq _ e e₂ hroot2.symm]
      exact covM_comp (covM_comp hc₁ hc₂) hc₃

end Main

/-! ### Unitarity of the BPQM gates -/

section Unitary

variable {q : ℕ} [NeZero q]

/-- `M M† = 1`. -/
def Uni {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : Prop := M * Mᴴ = 1

lemma uni_mul {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} (hA : Uni A)
    (hB : Uni B) : Uni (A * B) := by
  unfold Uni at *
  rw [Matrix.conjTranspose_mul, show A * B * (Bᴴ * Aᴴ) = A * (B * Bᴴ) * Aᴴ by
    simp only [Matrix.mul_assoc], hB, Matrix.mul_one, hA]

lemma uni_one {ι : Type} [Fintype ι] [DecidableEq ι] : Uni (1 : Matrix ι ι ℂ) := by
  unfold Uni
  rw [Matrix.conjTranspose_one, Matrix.one_mul]

lemma uni_conjT {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : Uni A) :
    Aᴴ * A = 1 := mul_eq_one_comm.mp hA

lemma uni_list_prod {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ L : List (Matrix ι ι ℂ), (∀ g ∈ L, Uni g) → Uni L.prod
  | [], _ => uni_one
  | g :: L, h => by
    rw [List.prod_cons]
    exact uni_mul (h g List.mem_cons_self) (uni_list_prod L (fun g' hg' => h g' (List.mem_cons_of_mem g hg')))

lemma uni_seqP {P : Type} [Fintype P] [DecidableEq P]
    (L : List (Matrix (P → ZMod q) (P → ZMod q) ℂ)) (h : ∀ g ∈ L, Uni g) : Uni (seqP L) :=
  uni_list_prod _ (fun g hg => h g (List.mem_reverse.mp hg))

lemma Umul_uni (u : (ZMod q)ˣ) : Uni (Umul q (u : ZMod q)) := by
  unfold Uni
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Umul_apply]
  rw [Finset.sum_eq_single ((u⁻¹ : (ZMod q)ˣ) * x)]
  · rw [if_pos (by rw [← mul_assoc, Units.mul_inv, one_mul]), one_mul]
    by_cases h : x = y
    · subst h
      rw [if_pos (by rw [← mul_assoc, Units.mul_inv, one_mul]), if_pos rfl, star_one]
    · rw [if_neg (fun h2 => h (by rw [h2, ← mul_assoc, Units.mul_inv, one_mul])), if_neg h,
        star_zero]
  · intro z _ hz
    rw [if_neg (fun h => hz (by rw [h, ← mul_assoc, Units.inv_mul, one_mul])), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma Ucheck_uni : Uni (Ucheck q) := by
  unfold Uni
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Ucheck_apply]
  have hterm : ∀ c d : ZMod q, ((if d = c - a then rou q (-(c * b)) / ((Real.sqrt q : ℝ) : ℂ)
      else 0) * star (if d = c - a' then rou q (-(c * b')) / ((Real.sqrt q : ℝ) : ℂ) else 0)) =
      if d = c - a ∧ d = c - a' then rou q ((b' - b) * c) / q else 0 := by
    intro c d
    by_cases h1 : d = c - a
    · by_cases h2 : d = c - a'
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, star_div₀, Complex.star_def, conj_rou,
          Complex.conj_ofReal, div_mul_div_comm, sqrtq_sq, ← rou_add]
        congr 2
        ring
      · rw [if_pos h1, if_neg h2, star_zero, mul_zero,
          if_neg (fun h : d = c - a ∧ d = c - a' => h2 h.2)]
    · rw [if_neg h1, zero_mul, if_neg (fun h : d = c - a ∧ d = c - a' => h1 h.1)]
  simp only [hterm]
  have hinner : ∀ c : ZMod q, ∑ d : ZMod q, (if d = c - a ∧ d = c - a' then
      rou q ((b' - b) * c) / q else 0) = if a = a' then rou q ((b' - b) * c) / q else 0 := by
    intro c
    rw [Finset.sum_eq_single (c - a)]
    · by_cases h : a = a'
      · rw [if_pos ⟨rfl, by rw [h]⟩, if_pos h]
      · rw [if_neg (fun h2 => h (by linear_combination -h2.2)), if_neg h]
    · intro d _ hd
      rw [if_neg (fun h => hd h.1)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hinner]
  by_cases h : a = a'
  · subst h
    simp only [if_true]
    rw [sum_rou']
    by_cases hb : b = b'
    · subst hb
      simp
    · rw [if_neg (sub_ne_zero.mpr (Ne.symm hb)), if_neg (fun h2 => hb (Prod.mk.inj h2).2)]
  · simp only [if_neg h, Finset.sum_const_zero]
    rw [if_neg (fun h2 => h (Prod.mk.inj h2).1)]

lemma Uplus_uni : Uni (Uplus q) := by
  unfold Uni
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (a, b + a)]
  · rw [Uplus_apply, Uplus_apply, if_pos ⟨rfl, by ring⟩, one_mul]
    by_cases h : (a, b) = (a', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [if_pos ⟨rfl, by ring⟩, if_pos rfl, star_one]
    · rw [if_neg h, if_neg, star_zero]
      rintro ⟨h1, h2⟩
      apply h
      rw [Prod.mk.injEq]
      exact ⟨h1.symm, by rw [h2, ← h1]; ring⟩
  · rintro ⟨c, d⟩ _ hcd
    rw [Uplus_apply, if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    apply hcd
    rw [← h1, Prod.mk.injEq]
    exact ⟨rfl, by rw [h2]; ring⟩
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma ketbra_conjT {ι : Type} (u : EuclideanSpace ℂ ι) : (ketbra u u)ᴴ = ketbra u u := by
  ext x y
  simp [ketbra, Matrix.conjTranspose_apply, mul_comm]

lemma ketbra_mul_self {ι : Type} [Fintype ι] (u : EuclideanSpace ℂ ι) :
    ketbra u u * ketbra u u = ((∑ z, (starRingEnd ℂ) (u z) * u z) : ℂ) • ketbra u u := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply]
  simp only [ketbra_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

lemma householder_uni (ζ : EuclideanSpace ℂ (ZMod q)) : Uni (householderToZero ζ) := by
  unfold householderToZero
  split_ifs with h
  · exact uni_one
  · set u : EuclideanSpace ℂ (ZMod q) := (((‖ζ - ket0 q‖)⁻¹ : ℝ) : ℂ) • (ζ - ket0 q) with hu
    have hne : ζ - ket0 q ≠ 0 := sub_ne_zero.mpr h
    have hnorm : ‖u‖ = 1 := by
      rw [hu, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have hsum : (∑ z, (starRingEnd ℂ) (u z) * u z : ℂ) = 1 := by
      have h2 : ‖u‖ ^ 2 = ∑ z, ‖u z‖ ^ 2 := EuclideanSpace.norm_sq_eq u
      rw [hnorm, one_pow] at h2
      have h3 : (∑ z, (starRingEnd ℂ) (u z) * u z : ℂ) = ((∑ z, ‖u z‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      rw [h3, ← h2]
      simp
    have hP : ketbra u u * ketbra u u = ketbra u u := by
      rw [ketbra_mul_self, hsum, one_smul]
    unfold Uni
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      ketbra_conjT]
    simp only [star_ofNat]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, hP]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

lemma proj_conjT (k : ZMod q) :
    (ketbra (fourierVec q k) (fourierVec q k))ᴴ = ketbra (fourierVec q k) (fourierVec q k) :=
  ketbra_conjT _

lemma proj_sum_one : ∑ k : ZMod q, ketbra (fourierVec q k) (fourierVec q k) = 1 := by
  ext x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [ketbra_apply, fourier_pair]
  have : ∀ k : ZMod q, rou q (x * k - y * k) / q = rou q ((x - y) * k) / q := by
    intro k
    congr 2
    ring
  simp only [this, sum_rou', sub_eq_zero]

lemma sum_kron_left {ι κ : Type} [Fintype ι] (A : ZMod q → Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ∑ k, A k ⊗ₖ B = (∑ k, A k) ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

lemma Ucontrol_uni (lam₁ lam₂ : ZMod q → ℝ) : Uni (Ucontrol lam₁ lam₂) := by
  unfold Uni Ucontrol
  rw [Matrix.conjTranspose_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.conjTranspose_kronecker, proj_conjT, ← Matrix.mul_kronecker_mul,
    proj_mul_proj]
  have : ∀ k : ZMod q, ∑ j : ZMod q, (if k = j then ketbra (fourierVec q j) (fourierVec q j) else 0) ⊗ₖ
      (householderToZero (zeta lam₁ lam₂ k) * (householderToZero (zeta lam₁ lam₂ j))ᴴ) =
      ketbra (fourierVec q k) (fourierVec q k) ⊗ₖ (1 : Matrix (ZMod q) (ZMod q) ℂ) := by
    intro k
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl, householder_uni]
    · intro j _ hj
      rw [if_neg (Ne.symm hj), Matrix.zero_kronecker]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun k _ => this k), sum_kron_left, proj_sum_one,
    Matrix.one_kronecker_one]

lemma Ubit_uni (lam₁ lam₂ : ZMod q → ℝ) : Uni (Ubit lam₁ lam₂) :=
  uni_mul (Ucontrol_uni lam₁ lam₂) Uplus_uni

end Unitary

/-! ### Unitarity of placed gates -/

section UnitaryPlaced

variable {q : ℕ} [NeZero q] {P : Type} [Fintype P] [DecidableEq P]

lemma sum_update (x : P → ZMod q) (r : P) (F : (P → ZMod q) → ℂ)
    (hF : ∀ z, F z ≠ 0 → ∀ p, p ≠ r → z p = x p) :
    ∑ z, F z = ∑ w : ZMod q, F (Function.update x r w) := by
  have hinj : Function.Injective (fun w : ZMod q => Function.update x r w) := by
    intro w w' h
    have := congrFun h r
    simpa using this
  rw [← Finset.sum_image (fun w _ w' _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  by_contra hne
  apply hz
  rw [Finset.mem_image]
  refine ⟨z r, Finset.mem_univ _, ?_⟩
  funext p
  by_cases hp : p = r
  · subst hp
    simp
  · rw [Function.update_of_ne hp]
    exact (hF z hne p hp).symm

lemma gate1_mul (r : P) (A B : Matrix (ZMod q) (ZMod q) ℂ) :
    gate1 r A * gate1 r B = gate1 r (A * B) := by
  ext x y
  rw [Matrix.mul_apply]
  rw [sum_update x r _ (fun z hz p hp => by
    simp only [gate1] at hz
    by_contra h
    exact hz (by rw [if_neg (fun h2 => h (h2 p hp).symm), zero_mul]))]
  simp only [gate1]
  by_cases hc : ∀ p, p ≠ r → x p = y p
  · rw [if_pos hc]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [if_pos (fun p hp => by rw [Function.update_of_ne hp]),
      if_pos (fun p hp => by rw [Function.update_of_ne hp]; exact hc p hp), Function.update_self]
  · rw [if_neg hc]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    have h2 : ¬ ∀ p, p ≠ r → Function.update x r w p = y p := fun h => hc (fun p hp => by
      have := h p hp
      rwa [Function.update_of_ne hp] at this)
    rw [if_neg h2, mul_zero]

lemma gate1_conjT (r : P) (A : Matrix (ZMod q) (ZMod q) ℂ) : (gate1 r A)ᴴ = gate1 r Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, gate1]
  by_cases hc : ∀ p, p ≠ r → x p = y p
  · rw [if_pos (fun p hp => (hc p hp).symm), if_pos hc]
  · rw [if_neg (fun h => hc (fun p hp => (h p hp).symm)), if_neg hc, star_zero]

lemma gate1_one (r : P) : gate1 r (1 : Matrix (ZMod q) (ZMod q) ℂ) = 1 := by
  ext x y
  simp only [gate1, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h]
    split_ifs with hc h2
    · exact absurd (funext fun p => by
        by_cases hp : p = r
        · subst hp
          exact h2
        · exact hc p hp) h
    · rfl
    · rfl

lemma gate1_uni (r : P) (G : Matrix (ZMod q) (ZMod q) ℂ) (hG : Uni G) : Uni (gate1 r G) := by
  unfold Uni at *
  rw [gate1_conjT, gate1_mul, hG, gate1_one]

/-- The control of a two-qudit gate does not read its target registers. -/
def CtrlInv (r₁ r₂ : P) (G : (P → ZMod q) → Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ) :
    Prop :=
  ∀ x v₁ v₂, G (Function.update (Function.update x r₁ v₁) r₂ v₂) = G x

lemma sum_update2 (x : P → ZMod q) (r₁ r₂ : P) (hr : r₁ ≠ r₂) (F : (P → ZMod q) → ℂ)
    (hF : ∀ z, F z ≠ 0 → ∀ p, p ≠ r₁ → p ≠ r₂ → z p = x p) :
    ∑ z, F z = ∑ w : ZMod q × ZMod q,
      F (Function.update (Function.update x r₁ w.1) r₂ w.2) := by
  have hinj : Function.Injective
      (fun w : ZMod q × ZMod q => Function.update (Function.update x r₁ w.1) r₂ w.2) := by
    intro w w' h
    have h1 := congrFun h r₁
    have h2 := congrFun h r₂
    simp only [Function.update_self, Function.update_of_ne hr] at h1 h2
    exact Prod.ext h1 h2
  rw [← Finset.sum_image (fun w _ w' _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  by_contra hne
  apply hz
  rw [Finset.mem_image]
  refine ⟨(z r₁, z r₂), Finset.mem_univ _, ?_⟩
  funext p
  by_cases hp2 : p = r₂
  · subst hp2
    simp
  · rw [Function.update_of_ne hp2]
    by_cases hp1 : p = r₁
    · subst hp1
      simp
    · rw [Function.update_of_ne hp1]
      exact (hF z hne p hp1 hp2).symm

lemma cgate2_mul (r₁ r₂ : P) (hr : r₁ ≠ r₂)
    (A B : (P → ZMod q) → Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ) (hB : CtrlInv r₁ r₂ B) :
    cgate2 r₁ r₂ A * cgate2 r₁ r₂ B = cgate2 r₁ r₂ (fun x => A x * B x) := by
  ext x y
  rw [Matrix.mul_apply]
  rw [sum_update2 x r₁ r₂ hr _ (fun z hz p hp1 hp2 => by
    simp only [cgate2] at hz
    by_contra h
    exact hz (by rw [if_neg (fun h2 => h (h2 p hp1 hp2).symm), zero_mul]))]
  simp only [cgate2]
  have e1 : ∀ w : ZMod q × ZMod q,
      (Function.update (Function.update x r₁ w.1) r₂ w.2) r₁ = w.1 := by
    intro w
    rw [Function.update_of_ne hr, Function.update_self]
  have e2 : ∀ w : ZMod q × ZMod q,
      (Function.update (Function.update x r₁ w.1) r₂ w.2) r₂ = w.2 := by
    intro w
    rw [Function.update_self]
  have e3 : ∀ w : ZMod q × ZMod q, ∀ p, p ≠ r₁ → p ≠ r₂ →
      (Function.update (Function.update x r₁ w.1) r₂ w.2) p = x p := by
    intro w p hp1 hp2
    rw [Function.update_of_ne hp2, Function.update_of_ne hp1]
  by_cases hc : ∀ p, p ≠ r₁ → p ≠ r₂ → x p = y p
  · rw [if_pos hc, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [if_pos (fun p hp1 hp2 => (e3 w p hp1 hp2).symm),
      if_pos (fun p hp1 hp2 => by rw [e3 w p hp1 hp2]; exact hc p hp1 hp2), e1, e2,
      hB x w.1 w.2]
  · rw [if_neg hc]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    have h2 : ¬ ∀ p, p ≠ r₁ → p ≠ r₂ →
        Function.update (Function.update x r₁ w.1) r₂ w.2 p = y p := fun h => hc
      (fun p hp1 hp2 => by
        have := h p hp1 hp2
        rwa [e3 w p hp1 hp2] at this)
    rw [if_neg h2, mul_zero]

lemma cgate2_conjT (r₁ r₂ : P) (hr : r₁ ≠ r₂)
    (G : (P → ZMod q) → Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ) (hG : CtrlInv r₁ r₂ G) :
    (cgate2 r₁ r₂ G)ᴴ = cgate2 r₁ r₂ (fun x => (G x)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, cgate2]
  by_cases hc : ∀ p, p ≠ r₁ → p ≠ r₂ → x p = y p
  · have hxy : y = Function.update (Function.update x r₁ (y r₁)) r₂ (y r₂) := by
      funext p
      by_cases hp2 : p = r₂
      · subst hp2
        simp
      · rw [Function.update_of_ne hp2]
        by_cases hp1 : p = r₁
        · subst hp1
          simp
        · rw [Function.update_of_ne hp1]
          exact (hc p hp1 hp2).symm
    have hGy : G y = G x := by
      rw [show G y = G (Function.update (Function.update x r₁ (y r₁)) r₂ (y r₂)) from
        congrArg G hxy]
      exact hG x _ _
    rw [if_pos (fun p hp1 hp2 => (hc p hp1 hp2).symm), if_pos hc, hGy]
  · rw [if_neg (fun h => hc (fun p hp1 hp2 => (h p hp1 hp2).symm)), if_neg hc, star_zero]

lemma cgate2_one (r₁ r₂ : P) (hr : r₁ ≠ r₂) :
    cgate2 r₁ r₂ (fun _ => (1 : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)) = 1 := by
  ext x y
  simp only [cgate2, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h]
    split_ifs with hc h2
    · exact absurd (funext fun p => by
        by_cases hp1 : p = r₁
        · subst hp1
          exact (Prod.mk.inj h2).1
        · by_cases hp2 : p = r₂
          · subst hp2
            exact (Prod.mk.inj h2).2
          · exact hc p hp1 hp2) h
    · rfl
    · rfl

lemma cgate2_uni (r₁ r₂ : P) (hr : r₁ ≠ r₂)
    (G : (P → ZMod q) → Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ) (hG : CtrlInv r₁ r₂ G)
    (hU : ∀ x, Uni (G x)) : Uni (cgate2 r₁ r₂ G) := by
  unfold Uni
  rw [cgate2_conjT r₁ r₂ hr G hG, cgate2_mul r₁ r₂ hr _ _ (fun x v₁ v₂ => by
    show (G _)ᴴ = (G x)ᴴ
    rw [hG x v₁ v₂])]
  simp only [show ∀ x, G x * (G x)ᴴ = 1 from fun x => hU x]
  exact cgate2_one r₁ r₂ hr

end UnitaryPlaced

/-! ### The whole circuit is unitary -/

section CircuitUnitary

variable {q : ℕ} [NeZero q]

/-- The parallel product of a family of child operators. -/
def chParM (t : ℕ) (D : DTree (t + 1))
    (M : ∀ r s, Matrix (VPosD t ((D.br r).2 s) → ZMod q) (VPosD t ((D.br r).2 s) → ZMod q) ℂ) :
    Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ := fun x y =>
  if x (VPosD.root (t + 1) D) = y (VPosD.root (t + 1) D) then
    ∏ r, ∏ s, M r s (rstr t D x r s) (rstr t D y r s)
  else 0

/-- Basis states of a depth-`(t+1)` tree: the root value and the child-subtree states. -/
def splitE (t : ℕ) (D : DTree (t + 1)) :
    (VPosD (t + 1) D → ZMod q) ≃ ZMod q × (∀ r s, VPosD t ((D.br r).2 s) → ZMod q) where
  toFun z := (z (VPosD.root (t + 1) D), fun r s => rstr t D z r s)
  invFun w := fun p => VPosD.cases p w.1 (fun r s p' => w.2 r s p')
  left_inv z := by
    funext p
    rcases pos_cases p with rfl | ⟨r, s, p', rfl⟩
    · rfl
    · rfl
  right_inv w := rfl

lemma sum_pi_prod {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (f : ∀ i, κ i → ℂ) :
    ∑ w : (∀ i, κ i), ∏ i, f i (w i) = ∏ i, ∑ u, f i u := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma chParM_mul (t : ℕ) (D : DTree (t + 1))
    (M N : ∀ r s, Matrix (VPosD t ((D.br r).2 s) → ZMod q) (VPosD t ((D.br r).2 s) → ZMod q) ℂ) :
    chParM t D M * chParM t D N = chParM t D (fun r s => M r s * N r s) := by
  ext x y
  rw [Matrix.mul_apply, ← (splitE t D).symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ (z0 : ZMod q) (w : ∀ r s, VPosD t ((D.br r).2 s) → ZMod q),
      chParM t D M x ((splitE t D).symm (z0, w)) * chParM t D N ((splitE t D).symm (z0, w)) y =
      if x (VPosD.root (t + 1) D) = z0 then (if z0 = y (VPosD.root (t + 1) D) then
        ∏ r, ∏ s, (M r s (rstr t D x r s) (w r s) * N r s (w r s) (rstr t D y r s)) else 0)
      else 0 := by
    intro z0 w
    simp only [chParM]
    have er : ((splitE t D).symm (z0, w)) (VPosD.root (t + 1) D) = z0 := rfl
    have es : ∀ r s, rstr t D ((splitE t D).symm (z0, w)) r s = w r s := fun r s => rfl
    rw [er]
    simp only [es]
    by_cases h1 : x (VPosD.root (t + 1) D) = z0
    · by_cases h2 : z0 = y (VPosD.root (t + 1) D)
      · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun r _ => ?_)
        rw [← Finset.prod_mul_distrib]
      · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, if_neg h1, zero_mul]
  simp only [h1]
  rw [Finset.sum_eq_single (x (VPosD.root (t + 1) D))]
  · rw [Finset.sum_congr rfl (fun w _ => if_pos rfl)]
    unfold chParM
    by_cases h : x (VPosD.root (t + 1) D) = y (VPosD.root (t + 1) D)
    · rw [Finset.sum_congr rfl (fun w _ => if_pos h), if_pos h,
        sum_pi_prod (fun r (u : ∀ s, VPosD t ((D.br r).2 s) → ZMod q) =>
          ∏ s, M r s (rstr t D x r s) (u s) * N r s (u s) (rstr t D y r s))]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      rw [sum_pi_prod (fun s (u : VPosD t ((D.br r).2 s) → ZMod q) =>
          M r s (rstr t D x r s) u * N r s u (rstr t D y r s))]
      refine Finset.prod_congr rfl (fun s _ => ?_)
      exact Matrix.mul_apply.symm
    · rw [Finset.sum_congr rfl (fun w _ => if_neg h), if_neg h, Finset.sum_const_zero]
  · intro z0 _ hz0
    exact Finset.sum_eq_zero (fun w _ => if_neg (Ne.symm hz0))
  · intro hh
    exact absurd (Finset.mem_univ _) hh

lemma chParM_conjT (t : ℕ) (D : DTree (t + 1))
    (M : ∀ r s, Matrix (VPosD t ((D.br r).2 s) → ZMod q) (VPosD t ((D.br r).2 s) → ZMod q) ℂ) :
    (chParM t D M)ᴴ = chParM t D (fun r s => (M r s)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, chParM]
  by_cases h : x (VPosD.root (t + 1) D) = y (VPosD.root (t + 1) D)
  · rw [if_pos h.symm, if_pos h, star_prod]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    rw [star_prod]
  · rw [if_neg (fun h2 => h h2.symm), if_neg h, star_zero]

lemma chParM_one (t : ℕ) (D : DTree (t + 1)) :
    chParM t D (fun r s => (1 : Matrix (VPosD t ((D.br r).2 s) → ZMod q)
      (VPosD t ((D.br r).2 s) → ZMod q) ℂ)) = 1 := by
  ext x y
  simp only [chParM, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    by_cases h : x (VPosD.root (t + 1) D) = y (VPosD.root (t + 1) D)
    · rw [if_pos h]
      have : ∃ r s, rstr t D x r s ≠ rstr t D y r s := by
        by_contra hcon
        push Not at hcon
        apply hxy
        have := (splitE t D).injective (a₁ := x) (a₂ := y) (Prod.ext h (funext fun r =>
          funext fun s => hcon r s))
        exact this
      obtain ⟨r, s, hrs⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ r)
        (Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hrs))
    · rw [if_neg h]

lemma chParM_uni (t : ℕ) (D : DTree (t + 1))
    (M : ∀ r s, Matrix (VPosD t ((D.br r).2 s) → ZMod q) (VPosD t ((D.br r).2 s) → ZMod q) ℂ)
    (hM : ∀ r s, Uni (M r s)) : Uni (chParM t D M) := by
  unfold Uni
  rw [chParM_conjT, chParM_mul]
  simp only [show ∀ r s, M r s * (M r s)ᴴ = 1 from fun r s => hM r s]
  exact chParM_one t D

lemma Umul_neg_uni : Uni (Umul q (-1)) := by
  have h := Umul_uni (q := q) (-1)
  simpa using h

lemma agree0_update {t : ℕ} {D : DTree (t + 1)} (x : VPosD (t + 1) D → ZMod q)
    (p₀ : VPosD (t + 1) D) (v : ZMod q)
    (hp₀ : p₀ = VPosD.root (t + 1) D ∨ ∃ r h, p₀ = Rg t D r ⟨0, h⟩) :
    Agree0 (Function.update x p₀ v) x := by
  intro p hp hr
  have hne : p ≠ p₀ := by
    rintro rfl
    rcases hp₀ with h | ⟨r, h, h'⟩
    · exact hp h
    · exact hr r h h'
  rw [Function.update_of_ne hne]

lemma agree0_trans {t : ℕ} {D : DTree (t + 1)} {x y z : VPosD (t + 1) D → ZMod q}
    (h1 : Agree0 x y) (h2 : Agree0 y z) : Agree0 x z :=
  fun p hp hr => (h1 p hp hr).trans (h2 p hp hr)

lemma ctrlInv_of_agree0 {t : ℕ} {D : DTree (t + 1)} (r₁ r₂ : VPosD (t + 1) D)
    (h₁ : r₁ = VPosD.root (t + 1) D ∨ ∃ r h, r₁ = Rg t D r ⟨0, h⟩)
    (h₂ : r₂ = VPosD.root (t + 1) D ∨ ∃ r h, r₂ = Rg t D r ⟨0, h⟩)
    (G : (VPosD (t + 1) D → ZMod q) → Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (hG : ∀ x x', Agree0 x x' → G x = G x') : CtrlInv r₁ r₂ G :=
  fun x v₁ v₂ => hG _ _ (agree0_trans (agree0_update _ r₂ v₂ h₂) (agree0_update x r₁ v₁ h₁))

variable (lam : ZMod q → ℝ)

lemma chkG_uni (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D) (r : Fin (D.vdeg - 1)) :
    ∀ g ∈ chkG t D a r, Uni g := by
  intro g hg
  unfold chkG at hg
  split_ifs at hg with hJ
  · rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hg
        exact gate1_uni _ _ (Umul_uni _)
      · obtain ⟨s, hs, hg⟩ := List.mem_flatMap.mp hg
        have hs0 : s.val ≠ 0 := by simpa using (List.mem_filter.mp hs).2
        rcases List.mem_cons.mp hg with rfl | hg
        · exact gate1_uni _ _ Umul_neg_uni
        · rw [List.mem_singleton] at hg
          subst hg
          exact cgate2_uni _ _ (msgR_ne_Rg t D r hJ s hs0) _ (fun _ _ _ => rfl)
            (fun _ => Ucheck_uni)
    · rw [List.mem_singleton] at hg
      subst hg
      exact gate1_uni _ _ Umul_neg_uni
  · exact absurd hg List.not_mem_nil

lemma msgR_cases (t : ℕ) (D : DTree (t + 1)) (r : Fin (D.vdeg - 1)) (h : 0 < (D.br r).1 - 1) :
    msgR t D r = VPosD.root (t + 1) D ∨ ∃ r' h', msgR t D r = Rg t D r' ⟨0, h'⟩ :=
  Or.inr ⟨r, h, msgR_eq t D r h⟩

lemma fold_uni (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D) :
    ∀ (L : List (Fin (D.vdeg - 1)))
      (st : Option (Fin (D.vdeg - 1)) × ((VPosD (t + 1) D → ZMod q) → ZMod q → ℝ) ×
        List (Matrix (VPosD (t + 1) D → ZMod q) (VPosD (t + 1) D → ZMod q) ℂ)),
      (∀ r ∈ L, 0 < (D.br r).1 - 1) → L.Nodup →
      (∀ r₀, st.1 = some r₀ → 0 < (D.br r₀).1 - 1 ∧ r₀ ∉ L) → (∀ g ∈ st.2.2, Uni g) →
      (∀ x x', Agree0 x x' → st.2.1 x = st.2.1 x') →
      (∀ g ∈ (L.foldl (foldStep lam t D a) st).2.2, Uni g) ∧
        (∀ x x', Agree0 x x' → (L.foldl (foldStep lam t D a) st).2.1 x =
          (L.foldl (foldStep lam t D a) st).2.1 x') ∧
        (∀ r₀, (L.foldl (foldStep lam t D a) st).1 = some r₀ → 0 < (D.br r₀).1 - 1)
  | [], st, _, _, h1, h2, h3 => ⟨h2, h3, fun r₀ h => (h1 r₀ h).1⟩
  | r :: L, ⟨o, f, gs⟩, hJ, hnd, h1, h2, h3 => by
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons]
    apply fold_uni t D a L
    · exact fun r' hr' => hJ r' (List.mem_cons_of_mem r hr')
    · exact hnd.2
    · cases o with
      | none =>
        intro r₀ h
        simp only [foldStep, Option.some.injEq] at h
        subst h
        exact ⟨hJ r List.mem_cons_self, hnd.1⟩
      | some r₁ =>
        intro r₀ h
        simp only [foldStep, Option.some.injEq] at h
        subst h
        have := h1 r₁ rfl
        exact ⟨this.1, fun h' => this.2 (List.mem_cons_of_mem r h')⟩
    · cases o with
      | none => exact h2
      | some r₁ =>
        intro g hg
        simp only [foldStep] at hg
        rcases List.mem_append.mp hg with hg | hg
        · exact h2 g hg
        · rw [List.mem_singleton] at hg
          subst hg
          have hr₁ := h1 r₁ rfl
          have hne : r₁ ≠ r := fun h => hr₁.2 (h ▸ List.mem_cons_self)
          exact cgate2_uni _ _ (msgR_ne_msgR t D r₁ r hr₁.1 (hJ r List.mem_cons_self) hne) _
            (ctrlInv_of_agree0 _ _ (msgR_cases t D r₁ hr₁.1)
              (msgR_cases t D r (hJ r List.mem_cons_self)) _ (fun x x' hA => by
                show Ubit (f x) (msgE lam t D a r x) = Ubit (f x') (msgE lam t D a r x')
                rw [show f x = f x' from h3 x x' hA, out_noroot.msgE_inv lam t D a x x' hA r]))
            (fun x => Ubit_uni _ _)
    · cases o with
      | none => exact fun x x' hA => out_noroot.msgE_inv lam t D a x x' hA r
      | some r₁ =>
        intro x x' hA
        show bitEigen (f x) (msgE lam t D a r x) = bitEigen (f x') (msgE lam t D a r x')
        rw [show f x = f x' from h3 x x' hA, out_noroot.msgE_inv lam t D a x x' hA r]

lemma outR_uni (t : ℕ) (D : DTree (t + 1)) (a : TrajD q (t + 1) D) :
    ∀ g ∈ (outR lam t D a).2, Uni g := by
  have hf := fold_uni lam t D a ((List.finRange (D.vdeg - 1)).filter (fun r => 0 < (D.br r).1 - 1))
    (none, fun _ => lam, []) (fun r hr => by simpa using (List.mem_filter.mp hr).2)
    ((List.nodup_finRange _).filter _) (fun r₀ h => by simp at h) (fun g hg => by simp at hg)
    (fun _ _ _ => rfl)
  have hf' : (∀ g ∈ (foldR lam t D a).2.2, Uni g) ∧
      (∀ x x', Agree0 x x' → (foldR lam t D a).2.1 x = (foldR lam t D a).2.1 x') ∧
      (∀ r₀, (foldR lam t D a).1 = some r₀ → 0 < (D.br r₀).1 - 1) := hf
  unfold outR
  rcases hF : foldR lam t D a with ⟨o, f, gs⟩
  rw [hF] at hf'
  cases o with
  | none => intro g hg; simp at hg
  | some r₀ =>
    intro g hg
    simp only at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hf'.1 g hg
    · rw [List.mem_singleton] at hg
      subst hg
      have h₀ := hf'.2.2 r₀ rfl
      have hne : VPosD.root (t + 1) D ≠ msgR t D r₀ := by
        rw [msgR_eq t D r₀ h₀]
        exact (child_ne_root r₀ _ _).symm
      exact cgate2_uni _ _ hne _ (ctrlInv_of_agree0 _ _ (Or.inl rfl) (msgR_cases t D r₀ h₀) _
        (fun x x' hA => by
          show Ubit lam (f x) = Ubit lam (f x')
          rw [show f x = f x' from hf'.2.1 x x' hA])) (fun x => Ubit_uni _ _)

/-- The BPQM circuit is unitary. -/
theorem bpqm_uni : ∀ (t : ℕ) (D : DTree t) (a : TrajD q t D), Uni (bpqmU lam t D a)
  | 0, _, _ => uni_one
  | t + 1, D, a => by
    have hU : bpqmU lam (t + 1) D a = seqP ([chPar lam t D a] ++
        (List.finRange (D.vdeg - 1)).flatMap (chkG t D a) ++ (outR lam t D a).2) := by
      unfold bpqmU
      rw [bpqm_succ_eq]
      rfl
    rw [hU]
    apply uni_seqP
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rw [List.mem_singleton] at hg
        subst hg
        exact chParM_uni t D _ (fun r s => bpqm_uni t ((D.br r).2 s) (a r s).2)
      · obtain ⟨r, _, hg⟩ := List.mem_flatMap.mp hg
        exact chkG_uni t D a r g hg
    · exact outR_uni lam t D a g hg

end CircuitUnitary

/-! ### Projectors, contractions and the sign of the block error -/

section Contraction

variable {q : ℕ} [NeZero q]

/-- An orthogonal projector. -/
def IsProj {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : Prop := M * M = M ∧ Mᴴ = M

/-- A contraction for the Euclidean norm. -/
def Contr {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  ∀ v : ι → ℂ, (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)).re ≤ (star v ⬝ᵥ v).re

lemma quad_eq {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

lemma contr_of_proj {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : IsProj M) :
    Contr M := by
  intro v
  have h1 : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (M *ᵥ v) := by rw [quad_eq, hM.2, hM.1]
  have h2 : star ((1 - M) *ᵥ v) ⬝ᵥ ((1 - M) *ᵥ v) = star v ⬝ᵥ ((1 - M) *ᵥ v) := by
    rw [quad_eq]
    congr 2
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hM.2, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hM.1, sub_self, sub_zero]
  have h3 : star v ⬝ᵥ v = star v ⬝ᵥ (M *ᵥ v) + star v ⬝ᵥ ((1 - M) *ᵥ v) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  have h4 : 0 ≤ (star ((1 - M) *ᵥ v) ⬝ᵥ ((1 - M) *ᵥ v)).re :=
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).1
  rw [h1, h3, Complex.add_re]
  rw [h2] at h4
  linarith

lemma contr_one {ι : Type} [Fintype ι] [DecidableEq ι] : Contr (1 : Matrix ι ι ℂ) :=
  fun v => by rw [Matrix.one_mulVec]

lemma contr_mul {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ} (hA : Contr A) (hB : Contr B) :
    Contr (A * B) := fun v => by
  rw [← Matrix.mulVec_mulVec]
  exact (hA _).trans (hB v)

lemma contr_list_prod {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ L : List (Matrix ι ι ℂ), (∀ g ∈ L, Contr g) → Contr L.prod
  | [], _ => contr_one
  | g :: L, h => by
    rw [List.prod_cons]
    exact contr_mul (h g List.mem_cons_self)
      (contr_list_prod L (fun g' hg' => h g' (List.mem_cons_of_mem g hg')))

lemma pgmProj_proj (c : ZMod q) : IsProj (pgmProj q c) := by
  constructor
  · ext a b
    rw [Matrix.mul_apply]
    simp only [pgmProj_apply]
    rw [Finset.sum_eq_single c]
    · by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha, hb]
    · intro z _ hz
      simp [hz]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · ext a b
    rw [Matrix.conjTranspose_apply]
    simp only [pgmProj_apply]
    by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha, hb]

lemma gate1_proj {P : Type} [Fintype P] [DecidableEq P] (r : P) (G : Matrix (ZMod q) (ZMod q) ℂ)
    (hG : IsProj G) : IsProj (gate1 r G) :=
  ⟨by rw [gate1_mul, hG.1], by rw [gate1_conjT, hG.2]⟩

lemma conj_proj {ι : Type} [Fintype ι] [DecidableEq ι] (U G : Matrix ι ι ℂ) (hU : Uni U)
    (hG : IsProj G) : IsProj (Uᴴ * G * U) := by
  constructor
  · calc Uᴴ * G * U * (Uᴴ * G * U) = Uᴴ * G * (U * Uᴴ) * G * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * G * U := by
          rw [show U * Uᴴ = 1 from hU, Matrix.mul_one, Matrix.mul_assoc Uᴴ G G, hG.1]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG.2, Matrix.mul_assoc]

variable {N : ℕ}

/-- Extend a state on the registers `f(P)` by `x` elsewhere. -/
noncomputable def extF {P : Type} (f : P → Fin N) (x : Fin N → ZMod q) (w : P → ZMod q) :
    Fin N → ZMod q := by
  classical
  exact fun j => if h : ∃ p, f p = j then w h.choose else x j

lemma extF_comp {P : Type} (f : P → Fin N) (hf : Function.Injective f) (x : Fin N → ZMod q)
    (w : P → ZMod q) : extF f x w ∘ f = w := by
  funext p
  have h : ∃ p', f p' = f p := ⟨p, rfl⟩
  simp only [Function.comp, extF, dif_pos h]
  rw [hf h.choose_spec]

lemma extF_off {P : Type} (f : P → Fin N) (x : Fin N → ZMod q) (w : P → ZMod q) (j : Fin N)
    (hj : j ∉ Set.range f) : extF f x w j = x j := by
  have h : ¬ ∃ p, f p = j := fun ⟨p, hp⟩ => hj ⟨p, hp⟩
  simp only [extF, dif_neg h]

lemma sum_extF {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin N) (hf : Function.Injective f)
    (x : Fin N → ZMod q) (F : (Fin N → ZMod q) → ℂ)
    (hF : ∀ z, F z ≠ 0 → ∀ j, j ∉ Set.range f → z j = x j) :
    ∑ z, F z = ∑ w : P → ZMod q, F (extF f x w) := by
  classical
  have hinj : Function.Injective (extF f x) := by
    intro w w' h
    have := congrArg (fun z => z ∘ f) h
    simpa [extF_comp f hf] using this
  rw [← Finset.sum_image (fun w _ w' _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  by_contra hne
  apply hz
  rw [Finset.mem_image]
  refine ⟨z ∘ f, Finset.mem_univ _, ?_⟩
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨p, rfl⟩ := hj
    exact congrFun (extF_comp f hf x (z ∘ f)) p
  · rw [extF_off f x _ j hj]
    exact (hF z hne j hj).symm

lemma embedOp_mul {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin N)
    (hf : Function.Injective f) (A B : Matrix (P → ZMod q) (P → ZMod q) ℂ) :
    embedOp f A * embedOp f B = embedOp f (A * B) := by
  classical
  ext x y
  rw [Matrix.mul_apply, sum_extF f hf x _ (fun z hz j hj => by
    simp only [embedOp] at hz
    by_contra h
    exact hz (by rw [if_neg (fun h2 => h (h2 j hj).symm), zero_mul]))]
  simp only [embedOp, extF_comp f hf]
  by_cases hc : ∀ j, j ∉ Set.range f → x j = y j
  · rw [if_pos hc, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [if_pos (fun j hj => (extF_off f x w j hj).symm),
      if_pos (fun j hj => by rw [extF_off f x w j hj]; exact hc j hj)]
  · rw [if_neg hc]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    have h2 : ¬ ∀ j, j ∉ Set.range f → extF f x w j = y j := fun h => hc (fun j hj => by
      have := h j hj
      rwa [extF_off f x w j hj] at this)
    rw [if_neg h2, mul_zero]

lemma embedOp_conjT {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin N)
    (A : Matrix (P → ZMod q) (P → ZMod q) ℂ) : (embedOp f A)ᴴ = embedOp f Aᴴ := by
  classical
  ext x y
  simp only [Matrix.conjTranspose_apply, embedOp]
  by_cases hc : ∀ j, j ∉ Set.range f → x j = y j
  · rw [if_pos (fun j hj => (hc j hj).symm), if_pos hc]
  · rw [if_neg (fun h => hc (fun j hj => (h j hj).symm)), if_neg hc, star_zero]

lemma embedOp_proj {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin N)
    (hf : Function.Injective f) (A : Matrix (P → ZMod q) (P → ZMod q) ℂ) (hA : IsProj A) :
    IsProj (embedOp f A) :=
  ⟨by rw [embedOp_mul f hf, hA.1], by rw [embedOp_conjT, hA.2]⟩

variable (lam : ZMod q → ℝ)

lemma succProj_proj {m : ℕ} (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ) (ℓ : ℕ)
    (out : (i : Fin N) → Fin (G.degV i)) (i : Fin N) (hi : i ∈ goodSet G ℓ out) (c : ZMod q) :
    IsProj (succProj lam G a ℓ out i c) := by
  have hinj : Function.Injective (varAt G ℓ ⟨i, out i⟩) := by
    unfold goodSet at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.1
  exact embedOp_proj _ hinj _ (conj_proj _ _ (bpqm_uni lam ℓ _ _) (gate1_proj _ _ (pgmProj_proj c)))

lemma seqOp_contr {m : ℕ} (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ) (ℓ : ℕ)
    (out : (i : Fin N) → Fin (G.degV i)) (ord : Equiv.Perm (Fin N)) (c : Fin N → ZMod q) :
    Contr (seqOp lam G a ℓ out ord c) := by
  unfold seqOp
  apply contr_list_prod
  intro g hg
  rw [List.mem_reverse, List.mem_map] at hg
  obtain ⟨k, _, rfl⟩ := hg
  split_ifs with hk
  · exact contr_of_proj _ (succProj_proj lam G a ℓ out (ord k) hk _)
  · exact contr_one

lemma trace_bound {ι : Type} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) (hK : Contr K)
    (ψ : ι → ℂ) (hψ : (star ψ ⬝ᵥ ψ).re = 1) :
    (K * Matrix.vecMulVec ψ (star ψ) * Kᴴ).trace.re ≤ 1 := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, ← Matrix.star_mulVec,
    dotProduct_comm]
  exact (hK ψ).trans (le_of_eq hψ)

lemma fourier_orth (j k : ZMod q) :
    ∑ z : ZMod q, (starRingEnd ℂ) (fourierFn q j z) * fourierFn q k z = if j = k then 1 else 0 := by
  have : ∀ z : ZMod q, (starRingEnd ℂ) (fourierFn q j z) * fourierFn q k z =
      rou q ((k - j) * z) / q := by
    intro z
    have h := fourier_pair q k j z z
    rw [fourierVec_apply, fourierVec_apply] at h
    rw [mul_comm, show fourierFn q k z = rou q (z * k) / ((Real.sqrt q : ℝ) : ℂ) from rfl,
      show fourierFn q j z = rou q (z * j) / ((Real.sqrt q : ℝ) : ℂ) from rfl, h]
    congr 2
    ring
  rw [Finset.sum_congr rfl (fun z _ => this z), sum_rou']
  by_cases h : j = k
  · rw [if_pos (by rw [h]; ring), if_pos h]
  · rw [if_neg (fun h2 => h (by linear_combination -h2)), if_neg h]

lemma canon_norm (hlam : IsEigenListVec lam) (u : ZMod q) :
    (star (⇑(canonState lam u)) ⬝ᵥ (⇑(canonState lam u))).re = 1 := by
  set c : ZMod q → ℂ := fun j =>
    ((Real.sqrt (lam j) : ℝ) : ℂ) * rou q (-(u * j)) / ((Real.sqrt q : ℝ) : ℂ) with hc
  have hψ : ∀ a, (canonState lam u) a = ∑ j, c j * fourierFn q j a := by
    intro a
    rw [canonState, sum_fourier_apply]
  have hdot : star (⇑(canonState lam u)) ⬝ᵥ (⇑(canonState lam u)) =
      ∑ j, (starRingEnd ℂ) (c j) * c j := by
    simp only [dotProduct, Pi.star_apply, hψ, star_sum, star_mul', Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    have e : ∀ k, ∑ a : ZMod q, star (c j) * star (fourierFn q j a) * (c k * fourierFn q k a) =
        star (c j) * c k * (if j = k then 1 else 0) := by
      intro k
      rw [← fourier_orth j k, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [Complex.star_def]
      ring
    rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_eq_single j]
    · rw [if_pos rfl, mul_one, Complex.star_def]
    · intro k _ hk
      rw [if_neg (Ne.symm hk), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hcj : ∀ j, (starRingEnd ℂ) (c j) * c j = ((lam j / q : ℝ) : ℂ) := by
    intro j
    rw [Complex.conj_mul', hc]
    simp only
    rw [norm_div, norm_mul, rou_norm, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow, div_pow,
      Real.sq_sqrt (hlam.1 j), Real.sq_sqrt (Nat.cast_nonneg q)]
  rw [hdot, Finset.sum_congr rfl (fun j _ => hcj j), ← Complex.ofReal_sum, Complex.ofReal_re,
    ← Finset.sum_div, hlam.2]
  have : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp

lemma outState_vec (c : Fin N → ZMod q) :
    outState lam c = Matrix.vecMulVec (fun x => ∏ j, canonState lam (c j) (x j))
      (star (fun x => ∏ j, canonState lam (c j) (x j))) := by
  ext x y
  simp only [outState, piKron, pureDM, Matrix.vecMulVec_apply, Pi.star_apply, star_prod,
    ← Finset.prod_mul_distrib, Complex.star_def]

lemma prodState_norm (hlam : IsEigenListVec lam) (c : Fin N → ZMod q) :
    (star (fun x : Fin N → ZMod q => ∏ j, canonState lam (c j) (x j)) ⬝ᵥ
      (fun x : Fin N → ZMod q => ∏ j, canonState lam (c j) (x j))).re = 1 := by
  have e : star (fun x : Fin N → ZMod q => ∏ j, canonState lam (c j) (x j)) ⬝ᵥ
      (fun x : Fin N → ZMod q => ∏ j, canonState lam (c j) (x j)) =
      ∏ j, (star (⇑(canonState lam (c j))) ⬝ᵥ (⇑(canonState lam (c j)))) := by
    simp only [dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
    exact sum_pi_prod (κ := fun _ => ZMod q)
      (fun j a => star (canonState lam (c j) a) * canonState lam (c j) a)
  rw [e]
  have h1 : ∀ j, star (⇑(canonState lam (c j))) ⬝ᵥ (⇑(canonState lam (c j))) = 1 := by
    intro j
    have hre := canon_norm lam hlam (c j)
    have him : (star (⇑(canonState lam (c j))) ⬝ᵥ (⇑(canonState lam (c j)))).im = 0 := by
      have := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (⇑(canonState lam (c j))))).2
      exact this.symm
    exact Complex.ext hre him
  simp [h1]

lemma decErr_nonneg (hlam : IsEigenListVec lam) {m : ℕ} (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ)
    (ℓ : ℕ) (out : (i : Fin N) → Fin (G.degV i)) (ord : Equiv.Perm (Fin N))
    (c : Fin N → ZMod q) : 0 ≤ decErr lam G a ℓ out ord c := by
  have htr := trace_bound _ (seqOp_contr lam G a ℓ out ord c) _ (prodState_norm lam hlam c)
  rw [← outState_vec] at htr
  unfold decErr
  split_ifs
  · linarith
  · simp

lemma condBlockErr_nonneg (hlam : IsEigenListVec lam) {m : ℕ} (G : Tanner N m)
    (a : G.VSock → (ZMod q)ˣ) (ℓ : ℕ) (out : (i : Fin N) → Fin (G.degV i))
    (ord : Equiv.Perm (Fin N)) : 0 ≤ condBlockErr lam G a ℓ out ord := by
  unfold condBlockErr
  exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, Submodule.zero_mem _⟩
    (decErr_nonneg lam hlam G a ℓ out ord 0)

end Contraction

/-! ### Markov's inequality on the regular ensemble -/

section Markov

variable {q : ℕ} [NeZero q]

lemma regAvg_mono {N dv dc : ℕ} (f g : RegSample N dv dc → RegCoef q N dv → ℝ)
    (h : ∀ σ a, f σ a ≤ g σ a) : regAvg (q := q) f ≤ regAvg (q := q) g := by
  unfold regAvg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun a _ => h σ a))

lemma regAvg_div {N dv dc : ℕ} (f : RegSample N dv dc → RegCoef q N dv → ℝ) (c : ℝ) :
    regAvg (q := q) (fun σ a => f σ a / c) = regAvg (q := q) f / c := by
  unfold regAvg
  simp only [← Finset.sum_div]
  ring

lemma regAvg_nonneg {N dv dc : ℕ} (f : RegSample N dv dc → RegCoef q N dv → ℝ)
    (h : ∀ σ a, 0 ≤ f σ a) : 0 ≤ regAvg (q := q) f := by
  unfold regAvg
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun σ _ => Finset.sum_nonneg (fun a _ => h σ a))

lemma markov {N dv dc : ℕ} (X : RegSample N dv dc → RegCoef q N dv → ℝ) (hX : ∀ σ a, 0 ≤ X σ a)
    (ε : ℝ) (hε : 0 < ε) : regProb (q := q) (fun σ a => ε < X σ a) ≤ regAvg (q := q) X / ε := by
  classical
  unfold regProb
  rw [← regAvg_div]
  apply regAvg_mono
  intro σ a
  split_ifs with h
  · rw [le_div_iff₀ hε, one_mul]
    exact h.le
  · exact div_nonneg (hX σ a) hε.le

lemma regProb_nonneg {N dv dc : ℕ} (E : RegSample N dv dc → RegCoef q N dv → Prop) :
    0 ≤ regProb (q := q) E := by
  classical
  unfold regProb
  apply regAvg_nonneg
  intro σ a
  split_ifs <;> norm_num

end Markov

end L21

open L21 in
/-- arXiv:2609.05857v2, Corollary 31, p. 30: under the hypotheses of Theorem 30, for every `ε > 0` the
probability that a code sampled from the `(d_v, d_c)`-regular ensemble has conditional block-error
probability `P(C_N, W) > ε` tends to zero (along admissible `N`). -/
theorem solution {q : ℕ} [NeZero q] (hq : q.Prime) {dv dc : ℕ} (hdv : 3 ≤ dv) (hdc : dv < dc)
    (τ : ℝ) (hτ : 1 / Real.log ((dv : ℝ) - 1) < τ) (lam : ZMod q → ℝ) (hlam : IsEigenListVec lam)
    (hreg : RegBPQM dv dc (canonState lam))
    (out : (N : ℕ) → RegSample N dv dc → Fin N → Fin dv)
    (ord : (N : ℕ) → RegSample N dv dc → Equiv.Perm (Fin N)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => regProb (q := q) (fun σ a =>
        ε < condBlockErr lam (regTanner σ) a (depthLL τ N) (out N σ) (ord N σ)))
      (admFilter dv dc) (𝓝 0) := by
  have h30 := theorem_30 hq hdv hdc τ hτ lam hlam hreg out ord
  have hup : ∀ N, regProb (q := q) (fun σ a =>
      ε < condBlockErr lam (regTanner σ) a (depthLL τ N) (out N σ) (ord N σ)) ≤
        Pblock lam dv dc (depthLL τ N) N (out N) (ord N) / ε := by
    intro N
    exact markov _ (fun σ a => condBlockErr_nonneg lam hlam _ _ _ _ _) ε hε
  have h2 : Tendsto (fun N => Pblock (q := q) lam dv dc (depthLL τ N) N (out N) (ord N) / ε)
      (admFilter dv dc) (𝓝 0) := by
    simpa using h30.div_const ε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun N => regProb_nonneg _) hup
