-- Prove2me | solution 1 for BPQMLDPC.codeword_independence
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:12:56.499489+00:00
-- url     : https://prove2.me/submissions/dbfd20cb-e72f-4671-822a-f69a3311098e

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
import Definitions.hex_e2.hex_a0.Def_BPQMLDPC_Circuit
import Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder
import Definitions.hex_41.hex_90.Def_BPQMLDPC_Ensembles
import Theorems.hex_ee.hex_38.Thm_BPQMLDPC_lemma_21

open BPQMLDPC
open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

namespace CWInd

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

/-! ### Operators placed on a neighbourhood commute with shifts outside it -/

section Embed

open Classical

variable {q N : ℕ} [NeZero q]

lemma embedOp_mul_piKron {P : Type} [Fintype P] (f : P → Fin N)
    (M : Matrix (P → ZMod q) (P → ZMod q) ℂ) (B : Fin N → Matrix (ZMod q) (ZMod q) ℂ)
    (hB : ∀ j ∈ Set.range f, B j = 1) (x y : Fin N → ZMod q) :
    (embedOp f M * piKron (α := fun _ => ZMod q) B) x y =
      M (x ∘ f) (y ∘ f) * ∏ j, (if j ∈ Set.range f then 1 else B j (x j) (y j)) := by
  set z₀ : Fin N → ZMod q := fun j => if j ∈ Set.range f then y j else x j with hz₀
  rw [Matrix.mul_apply, Finset.sum_eq_single z₀]
  · have hc : ∀ j, j ∉ Set.range f → x j = z₀ j := by
      intro j hj
      rw [hz₀]
      simp only [if_neg hj]
    have hcomp : z₀ ∘ f = y ∘ f := by
      funext p
      simp only [Function.comp, hz₀, if_pos (Set.mem_range_self p)]
    simp only [embedOp]
    rw [if_pos hc, hcomp]
    congr 1
    simp only [piKron]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hj : j ∈ Set.range f
    · rw [if_pos hj]
      have hzj : z₀ j = y j := by rw [hz₀]; simp only [if_pos hj]
      rw [hzj, hB j hj]
      exact Matrix.one_apply_eq (y j)
    · rw [if_neg hj, hz₀]
      simp only [if_neg hj]
  · intro z _ hz
    have : (∃ j, j ∉ Set.range f ∧ x j ≠ z j) ∨ (∃ j, j ∈ Set.range f ∧ z j ≠ y j) := by
      by_contra hcon
      push Not at hcon
      apply hz
      funext j
      rw [hz₀]
      by_cases hj : j ∈ Set.range f
      · simp only [if_pos hj]
        exact hcon.2 j hj
      · simp only [if_neg hj]
        exact (hcon.1 j hj).symm
    rcases this with ⟨j, hj, hne⟩ | ⟨j, hj, hne⟩
    · simp only [embedOp]
      rw [if_neg (fun h => hne (h j hj)), zero_mul]
    · simp only [piKron]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hB j hj, Matrix.one_apply_ne hne]),
        mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma piKron_mul_embedOp {P : Type} [Fintype P] (f : P → Fin N)
    (M : Matrix (P → ZMod q) (P → ZMod q) ℂ) (B : Fin N → Matrix (ZMod q) (ZMod q) ℂ)
    (hB : ∀ j ∈ Set.range f, B j = 1) (x y : Fin N → ZMod q) :
    (piKron (α := fun _ => ZMod q) B * embedOp f M) x y =
      M (x ∘ f) (y ∘ f) * ∏ j, (if j ∈ Set.range f then 1 else B j (x j) (y j)) := by
  set z₁ : Fin N → ZMod q := fun j => if j ∈ Set.range f then x j else y j with hz₁
  rw [Matrix.mul_apply, Finset.sum_eq_single z₁]
  · have hc : ∀ j, j ∉ Set.range f → z₁ j = y j := by
      intro j hj
      rw [hz₁]
      simp only [if_neg hj]
    have hcomp : z₁ ∘ f = x ∘ f := by
      funext p
      simp only [Function.comp, hz₁, if_pos (Set.mem_range_self p)]
    simp only [embedOp]
    rw [if_pos hc, hcomp, mul_comm]
    congr 1
    simp only [piKron]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hj : j ∈ Set.range f
    · rw [if_pos hj]
      have hzj : z₁ j = x j := by rw [hz₁]; simp only [if_pos hj]
      rw [hzj, hB j hj]
      exact Matrix.one_apply_eq (x j)
    · rw [if_neg hj, hz₁]
      simp only [if_neg hj]
  · intro z _ hz
    have : (∃ j, j ∈ Set.range f ∧ x j ≠ z j) ∨ (∃ j, j ∉ Set.range f ∧ z j ≠ y j) := by
      by_contra hcon
      push Not at hcon
      apply hz
      funext j
      rw [hz₁]
      by_cases hj : j ∈ Set.range f
      · simp only [if_pos hj]
        exact (hcon.1 j hj).symm
      · simp only [if_neg hj]
        exact hcon.2 j hj
    rcases this with ⟨j, hj, hne⟩ | ⟨j, hj, hne⟩
    · simp only [piKron]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hB j hj, Matrix.one_apply_ne hne]),
        zero_mul]
    · simp only [embedOp]
      rw [if_neg (fun h => hne (h j hj)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma embedOp_comm {P : Type} [Fintype P] (f : P → Fin N)
    (M : Matrix (P → ZMod q) (P → ZMod q) ℂ) (B : Fin N → Matrix (ZMod q) (ZMod q) ℂ)
    (hB : ∀ j ∈ Set.range f, B j = 1) :
    embedOp f M * piKron (α := fun _ => ZMod q) B = piKron (α := fun _ => ZMod q) B * embedOp f M := by
  ext x y
  rw [embedOp_mul_piKron f M B hB, piKron_mul_embedOp f M B hB]

end Embed

/-! ### Conjugating a product of conjugates -/

lemma list_prod_conj {X ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ)
    (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (F F' : X → Matrix ι ι ℂ) :
    ∀ L : List X, (∀ x ∈ L, F' x = V * F x * Vᴴ) →
      (L.map F').prod = V * (L.map F).prod * Vᴴ := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, Matrix.mul_one]
    exact hV'.symm
  | cons x L ih =>
    intro hL
    simp only [List.map_cons, List.prod_cons]
    rw [hL x List.mem_cons_self, ih (fun y hy => hL y (List.mem_cons_of_mem x hy))]
    calc V * F x * Vᴴ * (V * (List.map F L).prod * Vᴴ)
        = V * F x * (Vᴴ * V) * (List.map F L).prod * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (F x * (List.map F L).prod) * Vᴴ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-! ### The global shift and the decoder -/

section Main

open Classical

variable {q : ℕ} [NeZero q]

/-- The global shift `V = ⊗_j U_{c'_j - c_j}`. -/
noncomputable def Vsh {N : ℕ} (c c' : Fin N → ZMod q) :
    Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ :=
  piKron (α := fun _ => ZMod q) (fun j => shiftU q (c' j - c j))

lemma Vsh_unitary {N : ℕ} (c c' : Fin N → ZMod q) :
    (Vsh c c')ᴴ * Vsh c c' = 1 ∧ Vsh c c' * (Vsh c c')ᴴ = 1 := by
  unfold Vsh
  rw [piKron_conjTranspose, piKron_mul, piKron_mul]
  constructor
  · rw [show (fun k => (shiftU q (c' k - c k))ᴴ * shiftU q (c' k - c k)) = fun _ => 1 from
      funext fun k => (shiftU_unitary q _).2, piKron_one]
  · rw [show (fun k => shiftU q (c' k - c k) * (shiftU q (c' k - c k))ᴴ) = fun _ => 1 from
      funext fun k => (shiftU_unitary q _).1, piKron_one]

lemma outState_shift {N : ℕ} (lam : ZMod q → ℝ) (c c' : Fin N → ZMod q) :
    outState lam c' = Vsh c c' * outState lam c * (Vsh c c')ᴴ := by
  unfold outState Vsh
  rw [piKron_conjTranspose, piKron_mul, piKron_mul]
  congr 1
  funext j
  have h := pureDM_canon_shift q lam (c j) (c' j - c j)
  rw [add_sub_cancel] at h
  exact h

lemma Vsh_split {N : ℕ} (R : Set (Fin N)) [DecidablePred (· ∈ R)] (c c' : Fin N → ZMod q) :
    Vsh c c' = piKron (α := fun _ => ZMod q)
        (fun j => if j ∈ R then shiftU q (c' j - c j) else 1) *
      piKron (α := fun _ => ZMod q) (fun j => if j ∈ R then 1 else shiftU q (c' j - c j)) := by
  unfold Vsh
  rw [piKron_mul]
  congr 1
  funext j
  by_cases hj : j ∈ R
  · rw [if_pos hj, if_pos hj, Matrix.mul_one]
  · rw [if_neg hj, if_neg hj, Matrix.one_mul]

lemma piKron_unitary_of {N : ℕ} (A : Fin N → Matrix (ZMod q) (ZMod q) ℂ)
    (hA : ∀ j, (A j)ᴴ * A j = 1 ∧ A j * (A j)ᴴ = 1) :
    (piKron (α := fun _ => ZMod q) A)ᴴ * piKron (α := fun _ => ZMod q) A = 1 ∧
      piKron (α := fun _ => ZMod q) A * (piKron (α := fun _ => ZMod q) A)ᴴ = 1 := by
  rw [piKron_conjTranspose, piKron_mul, piKron_mul]
  constructor
  · rw [show (fun k => (A k)ᴴ * A k) = fun _ => 1 from funext fun k => (hA k).1, piKron_one]
  · rw [show (fun k => A k * (A k)ᴴ) = fun _ => 1 from funext fun k => (hA k).2, piKron_one]

lemma ite_shift_unitary (P : Prop) [Decidable P] (d : ZMod q) (b : Bool) :
    let A := if P then (if b then shiftU q d else 1) else (if b then 1 else shiftU q d)
    Aᴴ * A = 1 ∧ A * Aᴴ = 1 := by
  intro A
  have h1 : (1 : Matrix (ZMod q) (ZMod q) ℂ)ᴴ * 1 = 1 ∧ (1 : Matrix (ZMod q) (ZMod q) ℂ) * 1ᴴ = 1 := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
    exact ⟨rfl, rfl⟩
  have h2 := shiftU_unitary q d
  simp only [A]
  by_cases hP : P <;> cases b <;> simp only [hP, if_true, if_false, Bool.false_eq_true] <;>
    first | exact h1 | exact ⟨h2.2, h2.1⟩

end Main

section Final

open Classical

variable {q : ℕ} [NeZero q]

lemma row_zero {N m : ℕ} (H : Matrix (Fin m) (Fin N) (ZMod q)) (x : Fin N → ZMod q)
    (hx : x ∈ codeOf H) (s : Fin m) : ∑ j, H s j * x j = 0 := by
  have h := congrFun (LinearMap.mem_ker.mp hx) s
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h

lemma conj_succProj (hq : q.Prime) {N dv dc : ℕ} (hdv : 2 ≤ dv) (hdc : dv < dc)
    (lam : ZMod q → ℝ) (hlam : IsEigenListVec lam) (σ : RegSample N dv dc)
    (a : RegCoef q N dv) (ℓ : ℕ) (out : Fin N → Fin dv) (i : Fin N)
    (hi : i ∈ goodSet (regTanner σ) ℓ out) (c c' : Fin N → ZMod q)
    (hc : c ∈ codeOf (pcm (regTanner σ) a)) (hc' : c' ∈ codeOf (pcm (regTanner σ) a)) :
    succProj lam (regTanner σ) a ℓ out i (c' i) =
      Vsh c c' * succProj lam (regTanner σ) a ℓ out i (c i) * (Vsh c c')ᴴ := by
  have h21 := lemma_21 hq hdv hdc lam hlam σ a ℓ out i hi c c'
    (fun p => row_zero _ c hc _) (fun p => row_zero _ c' hc' _)
  set R := Set.range (varAt (regTanner σ) ℓ ⟨i, out i⟩) with hR
  set Vl := piKron (α := fun _ => ZMod q)
    (fun j => if j ∈ R then shiftU q (c' j - c j) else 1) with hVl
  set Vr := piKron (α := fun _ => ZMod q)
    (fun j => if j ∈ R then 1 else shiftU q (c' j - c j)) with hVr
  set Pz := succProj lam (regTanner σ) a ℓ out i (c i) with hPz
  set Po := succProj lam (regTanner σ) a ℓ out i (c' i) with hPo
  have hsplit : Vsh c c' = Vl * Vr := Vsh_split R c c'
  have hVlu : Vlᴴ * Vl = 1 ∧ Vl * Vlᴴ = 1 :=
    piKron_unitary_of _ (fun j => ite_shift_unitary (j ∈ R) (c' j - c j) true)
  have hVru : Vrᴴ * Vr = 1 ∧ Vr * Vrᴴ = 1 :=
    piKron_unitary_of _ (fun j => ite_shift_unitary (j ∈ R) (c' j - c j) false)
  have hcomm : Pz * Vr = Vr * Pz := by
    rw [hPz, hVr]
    exact embedOp_comm _ _ _ (fun j hj => by rw [if_pos hj])
  have h1 : Po = Vl * Pz * Vlᴴ := by
    rw [← h21]
    calc Po = (Vl * Vlᴴ) * Po * (Vl * Vlᴴ) := by rw [hVlu.2, Matrix.one_mul, Matrix.mul_one]
      _ = Vl * (Vlᴴ * Po * Vl) * Vlᴴ := by simp only [Matrix.mul_assoc]
  have h2 : Vr * Pz * Vrᴴ = Pz := by
    rw [← hcomm, Matrix.mul_assoc, hVru.2, Matrix.mul_one]
  rw [h1, hsplit, Matrix.conjTranspose_mul]
  calc Vl * Pz * Vlᴴ = Vl * (Vr * Pz * Vrᴴ) * Vlᴴ := by rw [h2]
    _ = Vl * Vr * Pz * (Vrᴴ * Vlᴴ) := by simp only [Matrix.mul_assoc]

lemma seqOp_shift (hq : q.Prime) {N dv dc : ℕ} (hdv : 2 ≤ dv) (hdc : dv < dc)
    (lam : ZMod q → ℝ) (hlam : IsEigenListVec lam) (σ : RegSample N dv dc)
    (a : RegCoef q N dv) (ℓ : ℕ) (out : Fin N → Fin dv) (ord : Equiv.Perm (Fin N))
    (c c' : Fin N → ZMod q)
    (hc : c ∈ codeOf (pcm (regTanner σ) a)) (hc' : c' ∈ codeOf (pcm (regTanner σ) a)) :
    seqOp lam (regTanner σ) a ℓ out ord c' =
      Vsh c c' * seqOp lam (regTanner σ) a ℓ out ord c * (Vsh c c')ᴴ := by
  have hV := Vsh_unitary (q := q) c c'
  unfold seqOp
  rw [← List.map_reverse, ← List.map_reverse]
  apply list_prod_conj _ hV.1 hV.2
  intro k _
  by_cases hk : ord k ∈ goodSet (regTanner σ) ℓ out
  · rw [if_pos hk, if_pos hk]
    exact conj_succProj hq hdv hdc lam hlam σ a ℓ out (ord k) hk c c' hc hc'
  · rw [if_neg hk, if_neg hk, Matrix.mul_one, hV.2]

lemma trace_conj {ι : Type} [Fintype ι] [DecidableEq ι] (V X : Matrix ι ι ℂ)
    (hV : Vᴴ * V = 1) : (V * X * Vᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

end Final

end CWInd

open CWInd in
/-- arXiv:2609.05857v2, Section 4.4, p. 21 (codeword independence): substituting the covariance
identities (16) and `W(c'_j) = U_{d_j} W(c_j) U_{d_j}†` into the sequential measurement probability,
the two-stage decoder has the same block-error probability for every transmitted codeword. Stated
for every realized `(d_v, d_c)`-regular Tanner multigraph with nonzero coefficients, depth, choice of
outgoing edges and decoding order. -/
theorem solution {q : ℕ} [NeZero q] (hq : q.Prime) {N dv dc : ℕ} (hdv : 2 ≤ dv)
    (hdc : dv < dc) (lam : ZMod q → ℝ) (hlam : IsEigenListVec lam) (σ : RegSample N dv dc)
    (a : RegCoef q N dv) (ℓ : ℕ) (out : Fin N → Fin dv) (ord : Equiv.Perm (Fin N))
    (c c' : Fin N → ZMod q) (hc : c ∈ codeOf (pcm (regTanner σ) a))
    (hc' : c' ∈ codeOf (pcm (regTanner σ) a)) :
    decErr lam (regTanner σ) a ℓ out ord c = decErr lam (regTanner σ) a ℓ out ord c' := by
  have hV := Vsh_unitary (q := q) c c'
  have hK := seqOp_shift hq hdv hdc lam hlam σ a ℓ out ord c c' hc hc'
  have hρ := outState_shift lam c c'
  set V := Vsh c c' with hVdef
  set K := seqOp lam (regTanner σ) a ℓ out ord c with hKdef
  set ρ := outState lam c with hρdef
  have htr : (seqOp lam (regTanner σ) a ℓ out ord c' * outState lam c' *
      (seqOp lam (regTanner σ) a ℓ out ord c')ᴴ).trace = (K * ρ * Kᴴ).trace := by
    rw [hK, hρ]
    have e : V * K * Vᴴ * (V * ρ * Vᴴ) * (V * K * Vᴴ)ᴴ = V * (K * ρ * Kᴴ) * Vᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc V * K * Vᴴ * (V * ρ * Vᴴ) * (V * (Kᴴ * Vᴴ))
          = V * K * (Vᴴ * V) * ρ * (Vᴴ * V) * Kᴴ * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * (K * ρ * Kᴴ) * Vᴴ := by
            rw [hV.1, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [e, trace_conj V _ hV.1]
  unfold decErr
  rw [htr]
