-- Prove2me | solution 1 for LefebvreVariations.alltop_recovery_one_sparse_five
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T21:36:12.825523+00:00
-- url     : https://prove2.me/submissions/ad55a910-5ad5-4cf2-be0d-7483ac5e1be2

import Mathlib
import Definitions.hex_ee.hex_c9.Def_CompressedSensingRadar_Basic

/-! Proof outline.
* Abstract part: if every atom has `⟨φᵢ, φᵢ⟩ = 1` and `|⟨φᵢ, φⱼ⟩| ≤ 1/2` for `i ≠ j`, then for
  `Φ h = 0` we get `hᵢ = -∑_{j≠i} Gᵢⱼ hⱼ`, so `3|hᵢ| ≤ ‖h‖₁`. For `s` supported on `{i}`,
  `‖s + h‖₁ ≥ ‖s‖₁ + ‖h‖₁ - 2|hᵢ|`, which gives unique BP recovery. OMP picks `i` at step 0
  because `|⟨φⱼ, y⟩| = |Gⱼᵢ||sᵢ| < |sᵢ|`, and the least-squares step leaves a kernel vector
  supported on `{i}`, hence zero.
* Concrete part: `φᵢ(p) = 5^{-1/2} ψ(p a + (p - b)³)` with `a = i mod 5`, `b = i / 5`, ψ the
  standard additive character of `ZMod 5`. Then `Gᵢⱼ = ψ(b³ - b'³)/5 · ∑ₓ ψ(3(b-b')x² + …)`,
  a Gauss sum of modulus `√5` if `b ≠ b'`, and `0` (or `1` on the diagonal) if `b = b'`. -/

open CompressedSensingRadar ComplexConjugate Finset

namespace AlltopRec

section Abstract

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] {Φ : Matrix m ι ℂ}

def G (Φ : Matrix m ι ℂ) (i j : ι) : ℂ := ip (atom Φ i) (atom Φ j)

omit [DecidableEq ι] in
lemma ip_mulVec (i : ι) (h : ι → ℂ) : ip (atom Φ i) (Φ.mulVec h) = ∑ j, G Φ i j * h j := by
  simp only [ip, atom, G, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  ring

lemma ker_bound (h1 : ∀ i, G Φ i i = 1) (hμ : ∀ i j, i ≠ j → ‖G Φ i j‖ ≤ 1 / 2)
    (h : ι → ℂ) (hh : Φ.mulVec h = 0) (i : ι) : 3 * ‖h i‖ ≤ norm1 h := by
  have e := ip_mulVec (Φ := Φ) i h
  rw [hh] at e
  have e0 : ip (atom Φ i) (0 : m → ℂ) = 0 := by simp [ip]
  rw [e0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h1, one_mul] at e
  have hb : ‖h i‖ ≤ ∑ j ∈ univ.erase i, ‖h j‖ / 2 := by
    have : h i = -∑ j ∈ univ.erase i, G Φ i j * h j := by linear_combination -e
    rw [this, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul]
    have := hμ i j (Finset.ne_of_mem_erase hj).symm
    nlinarith [norm_nonneg (h j)]
  have hs : norm1 h = ‖h i‖ + ∑ j ∈ univ.erase i, ‖h j‖ :=
    (Finset.add_sum_erase _ _ (mem_univ i)).symm
  rw [← Finset.sum_div] at hb
  linarith

omit [DecidableEq ι] in
lemma norm1_pos (h : ι → ℂ) (hne : h ≠ 0) : 0 < norm1 h := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact lt_of_lt_of_le (norm_pos_iff.mpr hj)
    (Finset.single_le_sum (fun k _ => norm_nonneg (h k)) (mem_univ j))

lemma norm2_eq_zero (v : m → ℂ) (hv : norm2 v = 0) : v = 0 := by
  unfold norm2 at hv
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => by positivity)] at hv
  funext p
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hv p (mem_univ p)
  simpa using this

omit [DecidableEq ι] in
lemma norm1_single (s : ι → ℂ) (i : ι) (hsupp : ∀ j, j ≠ i → s j = 0) : norm1 s = ‖s i‖ := by
  unfold norm1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hsupp j hj, norm_zero]) (by simp)]

theorem bp (h1 : ∀ i, G Φ i i = 1) (hμ : ∀ i j, i ≠ j → ‖G Φ i j‖ ≤ 1 / 2)
    (s : ι → ℂ) (i : ι) (hsupp : ∀ j, j ≠ i → s j = 0) :
    BPRecovers Φ (Φ.mulVec s) s := by
  have key : ∀ s', Φ.mulVec s' = Φ.mulVec s →
      Φ.mulVec (s' - s) = 0 ∧ norm1 s + (norm1 (s' - s) - 2 * ‖(s' - s) i‖) ≤ norm1 s' := by
    intro s' hs'
    refine ⟨by rw [Matrix.mulVec_sub, hs', sub_self], ?_⟩
    have e1 : norm1 s' = ‖s' i‖ + ∑ j ∈ univ.erase i, ‖s' j‖ :=
      (Finset.add_sum_erase _ _ (mem_univ i)).symm
    have e2 : norm1 (s' - s) = ‖(s' - s) i‖ + ∑ j ∈ univ.erase i, ‖(s' - s) j‖ :=
      (Finset.add_sum_erase _ _ (mem_univ i)).symm
    have e3 : ∑ j ∈ univ.erase i, ‖(s' - s) j‖ = ∑ j ∈ univ.erase i, ‖s' j‖ :=
      Finset.sum_congr rfl fun j hj => by simp [hsupp j (Finset.ne_of_mem_erase hj)]
    have tri : ‖s i‖ ≤ ‖s' i‖ + ‖(s' - s) i‖ := by
      have := norm_sub_le (s' i) ((s' - s) i)
      simpa using this
    rw [norm1_single s i hsupp]
    linarith
  intro s'
  constructor
  · rintro ⟨hs', hmin⟩
    by_contra hne
    obtain ⟨hk, hle⟩ := key s' hs'
    have := ker_bound h1 hμ _ hk i
    have hp := norm1_pos _ (sub_ne_zero.mpr hne)
    have := hmin s rfl
    linarith [norm_nonneg ((s' - s) i)]
  · rintro rfl
    refine ⟨rfl, fun s'' hs'' => ?_⟩
    obtain ⟨hk, hle⟩ := key s'' hs''
    have := ker_bound h1 hμ _ hk i
    linarith [norm_nonneg ((s'' - s') i)]

theorem omp (h1 : ∀ i, G Φ i i = 1) (hμ : ∀ i j, i ≠ j → ‖G Φ i j‖ ≤ 1 / 2)
    (s : ι → ℂ) (hs : IsSparse 1 s) : OMPRecovers Φ (Φ.mulVec s) s := by
  intro lam x hrun
  obtain ⟨hx0, hstep⟩ := hrun
  unfold IsSparse at hs
  interval_cases hc : suppCard s
  · rw [hx0]
    unfold suppCard at hc
    have h0 := (Set.ncard_eq_zero (Set.toFinite _)).mp hc
    funext j
    by_contra hj
    have : j ∈ {i | s i ≠ 0} := Ne.symm hj
    rw [h0] at this
    exact this
  · obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hc
    have hsupp : ∀ j, j ≠ i → s j = 0 := fun j hj => by
      by_contra h
      have : j ∈ {k | s k ≠ 0} := h
      rw [hi] at this
      exact hj this
    have hsi : s i ≠ 0 := by
      have : i ∈ {k | s k ≠ 0} := by rw [hi]; rfl
      exact this
    obtain ⟨hsel, hsup1, hmin⟩ := hstep 0 one_pos
    rw [hx0, Matrix.mulVec_zero, sub_zero] at hsel
    simp only [zero_add] at hsup1 hmin
    have hipj : ∀ j, ip (atom Φ j) (Φ.mulVec s) = G Φ j i * s i := fun j => by
      rw [ip_mulVec, Finset.sum_eq_single i (fun k _ hk => by rw [hsupp k hk, mul_zero])
        (by simp)]
    have hl : lam 0 = i := by
      by_contra hne
      have h2 := hsel i
      rw [hipj, hipj, h1, norm_mul, norm_mul, norm_one, one_mul] at h2
      have := hμ _ _ hne
      have := norm_pos_iff.mpr hsi
      nlinarith [norm_nonneg (G Φ (lam 0) i)]
    have hm := hmin s (fun j hj => hsupp j (fun h => hj 0 le_rfl (hl.trans h.symm)))
    rw [sub_self] at hm
    have hn0 : norm2 (0 : m → ℂ) = 0 := by simp [norm2]
    rw [hn0] at hm
    have hz := norm2_eq_zero _ (le_antisymm hm (Real.sqrt_nonneg _))
    have hk : Φ.mulVec (x 1 - s) = 0 := by
      rw [Matrix.mulVec_sub]
      rw [sub_eq_zero] at hz ⊢
      exact hz.symm
    by_contra hne
    have hb := ker_bound h1 hμ _ hk i
    have hp := norm1_pos _ (sub_ne_zero.mpr hne)
    have hsupp' : ∀ j, j ≠ i → (x 1 - s) j = 0 := fun j hj => by
      have : x 1 j = 0 := hsup1 j (fun l hl0 h => by
        have : l = 0 := by omega
        subst this; exact hj (h.symm.trans hl))
      simp [this, hsupp j hj]
    rw [norm1_single _ i hsupp'] at hb hp
    linarith

end Abstract

section Concrete

open Fin.NatCast

local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod 5) ℂ)

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma sum_lin (b : ZMod 5) : ∑ x : ZMod 5, ψ (b * x) = if b = 0 then (5 : ℂ) else 0 := by
  simp_rw [mul_comm b]
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar 5), ZMod.card]
  split_ifs <;> simp

lemma conj_psi (x : ZMod 5) : conj (ψ x) = ψ (-x) := (AddChar.map_neg_eq_conj _ _).symm

lemma gauss_mul_conj (c d : ZMod 5) (hc : c ≠ 0) :
    (∑ x, ψ (c * x ^ 2 + d * x)) * conj (∑ x, ψ (c * x ^ 2 + d * x)) = 5 := by
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  have key : ∀ y : ZMod 5, ∑ x, ψ (c * x ^ 2 + d * x) * conj (ψ (c * y ^ 2 + d * y)) =
      ∑ t, ψ (c * t ^ 2 + d * t) * ψ ((2 * c * t) * y) := by
    intro y
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [conj_psi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [Equiv.coe_addRight]
    ring
  rw [Finset.sum_congr rfl fun y _ => key y, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_lin]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht
    have h2 : (2 : ZMod 5) ≠ 0 := by decide
    rw [if_neg (mul_ne_zero (mul_ne_zero h2 hc) ht), mul_zero]
  · simp

lemma gauss_norm (c d : ZMod 5) (hc : c ≠ 0) : ‖∑ x, ψ (c * x ^ 2 + d * x)‖ ^ 2 = 5 := by
  have h := gauss_mul_conj c d hc
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

def toZ (p : Fin 5) : ZMod 5 := ((p : ℕ) : ZMod 5)

def eZ : Fin 5 ≃ ZMod 5 where
  toFun := toZ
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv p := by
    ext
    simp [toZ, ZMod.val_natCast, Nat.mod_eq_of_lt p.isLt]
  right_inv x := by simp [toZ]

lemma toZ_sub : ∀ p q : Fin 5, toZ (p - q) = toZ p - toZ q := by decide

lemma toZ_natCast (b : ℕ) : toZ (b : Fin 5) = (b : ZMod 5) := by
  rw [toZ, Fin.val_natCast, ZMod.natCast_mod]

lemma psi_natCast (k : ℕ) : ψ (k : ZMod 5) = Complex.exp (2 * Real.pi * Complex.I * k / 5) := by
  have := ZMod.stdAddChar_coe (N := 5) (k : ℤ)
  push_cast at this
  exact this

lemma omega_pow (k : ℕ) : omega 5 ^ k = ψ (k : ZMod 5) := by
  rw [psi_natCast, omega, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

noncomputable def c0 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)⁻¹

lemma alltop_eq (n : Fin 5) : alltop 5 n = c0 * ψ (toZ n ^ 3) := by
  rw [alltop, show toZ n ^ 3 = (((n : ℕ) ^ 3 : ℕ) : ZMod 5) by simp [toZ], psi_natCast, c0]
  push_cast
  ring_nf

lemma c0_sq : conj c0 * c0 = (5 : ℂ)⁻¹ := by
  rw [c0, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  push_cast; rfl

lemma shift_cond : ∀ p q : Fin 5, ((p : ℕ) = ((q : ℕ) + 1) % 5) ↔ q = p - 1 := by decide

lemma shift_mulVec (v : Fin 5 → ℂ) : (shiftMat 5).mulVec v = fun p => v (p - 1) := by
  funext p
  simp only [shiftMat, Matrix.mulVec, dotProduct, shift_cond, ite_mul, one_mul, zero_mul]
  simp

lemma shiftPow_mulVec (b : ℕ) (v : Fin 5 → ℂ) :
    (shiftMat 5 ^ b).mulVec v = fun p => v (p - b) := by
  induction b generalizing v with
  | zero => funext p; simp
  | succ b ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, shift_mulVec, ih]
    funext p
    congr 1
    push_cast
    rw [sub_sub, add_comm]

def A (i : Fin (5 ^ 2)) : ZMod 5 := (((i : ℕ) % 5 : ℕ) : ZMod 5)
def B (i : Fin (5 ^ 2)) : ZMod 5 := (((i : ℕ) / 5 : ℕ) : ZMod 5)

lemma atom_eq (i : Fin (5 ^ 2)) (p : Fin 5) :
    atom (gaborDict 5 (alltop 5)) i p = c0 * ψ (toZ p * A i + (toZ p - B i) ^ 3) := by
  simp only [atom, gaborDict, tfShift, modMat, Matrix.diagonal_pow, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, shiftPow_mulVec, alltop_eq, Pi.pow_apply, toZ_sub, toZ_natCast]
  rw [← pow_mul, omega_pow, mul_left_comm, ← AddChar.map_add_eq_mul]
  congr 2
  simp [toZ, A, B]

lemma AB_inj : ∀ i j : Fin (5 ^ 2), A i = A j → B i = B j → i = j := by decide

lemma gram (i j : Fin (5 ^ 2)) :
    G (gaborDict 5 (alltop 5)) i j = (5 : ℂ)⁻¹ * ψ (B i ^ 3 - B j ^ 3) *
      ∑ x, ψ (3 * (B i - B j) * x ^ 2 + (3 * (B j ^ 2 - B i ^ 2) + A j - A i) * x) := by
  rw [G, ip, mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Equiv.sum_comp eZ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [atom_eq, atom_eq, star_mul', mul_mul_mul_comm, RCLike.star_def, c0_sq,
    conj_psi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [eZ, Equiv.coe_fn_mk]
  ring

lemma gram_diag (i : Fin (5 ^ 2)) : G (gaborDict 5 (alltop 5)) i i = 1 := by
  rw [gram]
  simp

lemma gram_off (i j : Fin (5 ^ 2)) (hij : i ≠ j) : ‖G (gaborDict 5 (alltop 5)) i j‖ ≤ 1 / 2 := by
  rw [gram]
  by_cases hB : B i = B j
  · have hA : A j - A i ≠ 0 := fun h => hij (AB_inj i j (sub_eq_zero.mp h).symm hB)
    rw [hB]
    simp only [sub_self, mul_zero, zero_mul, zero_add]
    rw [sum_lin, if_neg (by simpa using hA)]
    simp
  · have hc : 3 * (B i - B j) ≠ 0 := mul_ne_zero (by decide) (sub_ne_zero.mpr hB)
    have h5 := gauss_norm _ (3 * (B j ^ 2 - B i ^ 2) + A j - A i) hc
    have hsq : ‖(5 : ℂ)⁻¹ * ψ (B i ^ 3 - B j ^ 3) *
        ∑ x, ψ (3 * (B i - B j) * x ^ 2 + (3 * (B j ^ 2 - B i ^ 2) + A j - A i) * x)‖ ^ 2 ≤
        (1 / 2) ^ 2 := by
      rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one, mul_pow, h5]
      norm_num
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq

lemma synth_eq (s : Fin (5 ^ 2) → ℂ) :
    (tfSynth 5 s).mulVec (alltop 5) = (gaborDict 5 (alltop 5)).mulVec s := by
  rw [tfSynth, Matrix.sum_mulVec]
  funext p
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, gaborDict]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

end Concrete

end AlltopRec

open CompressedSensingRadar in
theorem solution (s : Fin (5 ^ 2) → ℂ) (hs : IsSparse 1 s) :
    BPRecovers (gaborDict 5 (alltop 5)) ((tfSynth 5 s).mulVec (alltop 5)) s ∧
    OMPRecovers (gaborDict 5 (alltop 5)) ((tfSynth 5 s).mulVec (alltop 5)) s := by
  rw [AlltopRec.synth_eq]
  refine ⟨?_, AlltopRec.omp AlltopRec.gram_diag AlltopRec.gram_off s hs⟩
  by_cases h0 : ∃ i, s i ≠ 0
  · obtain ⟨i, hi⟩ := h0
    refine AlltopRec.bp AlltopRec.gram_diag AlltopRec.gram_off s i fun j hj => ?_
    by_contra hsj
    have h2 : ({i, j} : Set (Fin (5 ^ 2))) ⊆ {k | s k ≠ 0} := by
      intro k hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hsj
    have := Set.ncard_le_ncard h2 (Set.toFinite _)
    rw [Set.ncard_pair (Ne.symm hj)] at this
    exact absurd (this.trans hs) (by norm_num)
  · simp only [not_exists, not_not] at h0
    exact AlltopRec.bp AlltopRec.gram_diag AlltopRec.gram_off s 0 fun j _ => h0 j
