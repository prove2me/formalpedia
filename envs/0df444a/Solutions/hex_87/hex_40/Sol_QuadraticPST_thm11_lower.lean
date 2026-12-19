-- Prove2me | solution 1 for QuadraticPST.thm11_lower
-- status  : ACCEPTED   (prove)
-- author  : @frederico.cancado
-- created : 2026-12-19T02:06:20.808408+00:00
-- url     : https://prove2.me/submissions/8143bcc0-580d-47c4-9305-1bd862150614

import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic

-- Adapted for Lean 4.33.1 from github.com/frederico-cancado/quadraticPST (8f0e64b), Apache-2.0.
-- Frederico Cançado, Gabriel Coutinho and Thomás Jung Spier.

-- PST.Compress
section
/-!
# Arithmetic of transfer times

Instead of computing a Bézout combination of all spectral gaps, choose the
smallest positive integer g for which gπ/τ is an algebraic integer. Division
with remainder shows it divides every signed gap index.
-/

namespace PST
namespace Time

private theorem integer_scale {r : ℝ} {m : ℤ} (ho : Odd m) (hi : IsIntegral ℤ (r * (m:ℝ))) :
    ∃ g : ℤ, 0 < g ∧ Odd g ∧ IsIntegral ℤ (r * (g:ℝ)) ∧
      ∀ k : ℤ, IsIntegral ℤ (r * (k:ℝ)) → g ∣ k := by
  have hm : m ≠ 0 := by obtain ⟨z, hz⟩ := ho; omega
  let p (k : ℤ) := 0 < k ∧ IsIntegral ℤ (r * (k:ℝ))
  have ex : ∃ k, p k := by
    by_cases hp : 0 < m
    · exact ⟨m, hp, hi⟩
    · exact ⟨-m, by omega, by simpa using hi.neg⟩
  obtain ⟨g, ⟨hg, hgi⟩, hgmin⟩ := Int.exists_least_of_bdd
    (P := p) ⟨0, fun _ h => h.1.le⟩ ex
  have hd : ∀ k : ℤ, IsIntegral ℤ (r * (k:ℝ)) → g ∣ k := by
    intro k hk
    apply Int.dvd_of_emod_eq_zero
    by_contra hn
    have hm0 := Int.emod_nonneg k hg.ne'
    have hmg := Int.emod_lt_of_pos k hg
    apply not_le_of_gt hmg (hgmin (k % g) ⟨by omega, ?_⟩)
    have hq : IsIntegral ℤ ((k / g : ℤ) : ℝ) := isIntegral_algebraMap
    rw [Int.emod_def]
    push_cast
    rw [mul_sub, ← mul_assoc]
    exact hk.sub (hgi.mul hq)
  refine ⟨g, hg, ?_, hgi, hd⟩
  obtain ⟨k, hk⟩ := hd m hi
  exact (Int.odd_mul.mp (hk ▸ ho)).1

private theorem dichotomy {δ : ℝ} (hp : 0 < δ) (hi : IsIntegral ℤ δ)
    (hr : ∃ q : ℚ, δ^2 = (q:ℝ)) : δ = 1 ∨ Real.sqrt 2 ≤ δ := by
  obtain ⟨q, hq⟩ := hr
  have hi' := hi.pow 2
  rw [hq] at hi'
  have hiq : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp hi'
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hiq
  have hz' : δ^2 = (z:ℝ) := by rw [hq, ← hz]; simp
  have hzp : (0:ℝ) < (z:ℝ) := hz' ▸ sq_pos_of_pos hp
  have zp : (0:ℤ) < z := by exact_mod_cast hzp
  by_cases h : z = 1
  · left
    rw [h, Int.cast_one] at hz'
    nlinarith
  · right
    apply Real.sqrt_le_iff.mpr
    rw [hz']
    exact ⟨hp.le, by exact_mod_cast (show (2:ℤ) ≤ z by omega)⟩

private theorem square_rational {S : Finset ℝ} {θ₀ δ : ℝ} (h0 : θ₀ ∈ S)
    (h1 : ∃ θ ∈ S, θ ≠ θ₀)
    (hRat : ∃ q : ℚ, (∑ x ∈ S, ∑ y ∈ S, (x - y)^2) = (q : ℝ))
    (hgap : ∀ x ∈ S, ∃ k : ℤ, x - θ₀ = δ * (k:ℝ)) :
    ∃ q : ℚ, δ^2 = (q:ℝ) := by
  classical
  choose! k hk using hgap
  obtain ⟨q, hq⟩ := hRat
  let r : ℚ := ∑ x ∈ S, ∑ y ∈ S, ((k x:ℚ) - (k y:ℚ))^2
  have hp : 0 < (q:ℝ) := by
    rw [← hq]
    apply Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _)
    obtain ⟨z, hz, hne⟩ := h1
    exact ⟨z, hz, Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨θ₀, h0, sq_pos_of_ne_zero
      (sub_ne_zero.mpr hne)⟩⟩
  have hr : (q:ℝ) = δ^2 * (r:ℝ) := by
    rw [← hq]
    unfold r
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have he : x-y = δ*((k x:ℝ)-(k y:ℝ)) := by rw [mul_sub, ← hk _ hx, ← hk _ hy]; ring
    rw [he, mul_pow]
  have hr0 : (r:ℝ) ≠ 0 := by intro he; rw [hr, he, mul_zero] at hp; exact lt_irrefl _ hp
  exact ⟨q/r, by rw [Rat.cast_div, eq_div_iff hr0, hr]⟩

end Time

private theorem time_cases {S : Finset ℝ} {θ₀ τ : ℝ}
    (ht : 0 < τ) (h0 : θ₀ ∈ S)
    (hInt : ∀ θ ∈ S, IsIntegral ℤ θ)
    (hRat : ∃ q : ℚ, (∑ x ∈ S, ∑ y ∈ S, (x - y)^2) = (q : ℝ))
    (hm : ∀ θ ∈ S, ∃ k : ℤ, τ * (θ - θ₀) = Real.pi * (k : ℝ))
    (ho : ∃ θ ∈ S, ∃ k : ℤ, Odd k ∧ τ * (θ - θ₀) = Real.pi * (k : ℝ)) :
    ∃ t : ℝ, 0 < t ∧ (t ≤ Real.pi / Real.sqrt 2 ∨
      (t = Real.pi ∧ ∀ θ ∈ S, ∃ k : ℤ, θ - θ₀ = (k:ℝ))) ∧ ∀ θ ∈ S,
      ∃ k : ℤ, (τ - t) * (θ - θ₀) = 2 * Real.pi * (k : ℝ) := by
  let r := Real.pi / τ
  have compute (x : ℝ) (k : ℤ) (hk : τ * (x - θ₀) = Real.pi * (k:ℝ)) :
      x - θ₀ = r * (k:ℝ) := by
    unfold r
    rw [div_mul_eq_mul_div, eq_div_iff ht.ne', mul_comm, hk]
  obtain ⟨z, hz, m, ho, he⟩ := ho
  have hm' : m ≠ 0 := by obtain ⟨w, hw⟩ := ho; omega
  have hne : z ≠ θ₀ := by
    intro h
    rw [h, sub_self, mul_zero] at he
    exact (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hm')) he.symm
  have him : IsIntegral ℤ (r * (m:ℝ)) := by
    rw [← compute z m he]
    exact (hInt z hz).sub (hInt _ h0)
  obtain ⟨g, hg, ⟨a, ha⟩, hgi, hd⟩ := Time.integer_scale ho him
  let δ := r * (g:ℝ)
  have gap (x : ℝ) (hx : x ∈ S) : ∃ b : ℤ, x - θ₀ = δ * (b:ℝ) := by
    obtain ⟨k, hk⟩ := hm x hx
    have hi : IsIntegral ℤ (r * (k:ℝ)) := by
      rw [← compute x k hk]
      exact (hInt _ hx).sub (hInt _ h0)
    obtain ⟨b, hb⟩ := hd k hi
    exact ⟨b, by rw [compute _ _ hk, hb, Int.cast_mul, ← mul_assoc]⟩
  have hp : 0 < δ := mul_pos (div_pos Real.pi_pos ht) (Int.cast_pos.mpr hg)
  refine ⟨Real.pi / δ, div_pos Real.pi_pos hp, ?_, ?_⟩
  · rcases Time.dichotomy hp hgi (Time.square_rational h0 ⟨z, hz, hne⟩ hRat gap) with he | he
    · right
      simp only [he, div_one, one_mul] at gap ⊢
      exact ⟨trivial, gap⟩
    · exact Or.inl (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) he)
  intro θ hθ
  obtain ⟨b, hb⟩ := gap θ hθ
  have heq : τ * δ = Real.pi * (g:ℝ) := by
    unfold δ r
    field_simp
  refine ⟨a*b, ?_⟩
  rw [hb, sub_mul, ← mul_assoc, heq, ← mul_assoc, div_mul_cancel₀ _ hp.ne', ha]
  push_cast
  ring


/-- A positive transfer time can be shortened to at most π without changing
any relative phase on the spectral support. The hypothesis hRat concerns
the support as a set, not the list including eigenvalue multiplicities. -/
theorem compressTime {S : Finset ℝ} {θ₀ τ : ℝ}
    (ht : 0 < τ) (h0 : θ₀ ∈ S)
    (hInt : ∀ θ ∈ S, IsIntegral ℤ θ)
    (hRat : ∃ q : ℚ, (∑ x ∈ S, ∑ y ∈ S, (x - y)^2) = (q : ℝ))
    (hm : ∀ θ ∈ S, ∃ k : ℤ, τ * (θ - θ₀) = Real.pi * (k : ℝ))
    (ho : ∃ θ ∈ S, ∃ k : ℤ, Odd k ∧ τ * (θ - θ₀) = Real.pi * (k : ℝ)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi ∧ ∀ θ ∈ S,
      ∃ k : ℤ, (τ - t) * (θ - θ₀) = 2 * Real.pi * (k : ℝ) := by
  obtain ⟨t, h, hcase, H⟩ := time_cases ht h0 hInt hRat hm ho
  refine ⟨t, h, ?_, H⟩
  rcases hcase with hl | he
  · exact hl.trans (div_le_self Real.pi_pos.le (by
      have h' := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]))
  · exact he.1.le


/-- With the mod-two obstruction, the time bound improves to π/√2. -/
theorem compressTimeStrong {S : Finset ℝ} {θ₀ τ : ℝ}
    (ht : 0 < τ) (h0 : θ₀ ∈ S)
    (hInt : ∀ θ ∈ S, IsIntegral ℤ θ)
    (hRat : ∃ q : ℚ, (∑ x ∈ S, ∑ y ∈ S, (x - y)^2) = (q : ℝ))
    (hm : ∀ θ ∈ S, ∃ k : ℤ, τ * (θ - θ₀) = Real.pi * (k : ℝ))
    (ho : ∃ θ ∈ S, ∃ k : ℤ, Odd k ∧ τ * (θ - θ₀) = Real.pi * (k : ℝ))
    (noPi : (∀ θ ∈ S, ∃ k : ℤ, θ - θ₀ = (k : ℝ)) →
      (∀ θ ∈ S, ∃ k : ℤ, (τ - Real.pi) * (θ - θ₀) = 2*Real.pi*(k : ℝ)) → False) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi / Real.sqrt 2 ∧ ∀ θ ∈ S,
      ∃ k : ℤ, (τ - t) * (θ - θ₀) = 2 * Real.pi * (k : ℝ) := by
  obtain ⟨t, h, hcase, H⟩ := time_cases ht h0 hInt hRat hm ho
  rcases hcase with hl | ⟨rfl, hs⟩
  · exact ⟨t, h, hl, H⟩
  · exact (noPi hs H).elim

end PST
end

-- PST.Hankel
section
/-!
# Recovering unweighted powers from positive rational moments

For distinct support points r and positive weights w, the k-shifted Hankel
matrix H(k) has entries at (i,j) given by moment i+j+k. Thus
H(k) = Vᵀ D(w) D(r^k) V, where V is the invertible Vandermonde matrix.
The trace of H(0)⁻¹ H(k) is the unweighted sum of kth powers of the r's.
Everything to the left of this identity is rational.
-/

namespace PST
namespace Hankel

open Matrix

variable {n : ℕ}

private theorem trace_equiv (A B : Matrix (Fin n) (Fin n) ℚ)
    (L R : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.det ≠ 0) (hR : R.det ≠ 0) (s : Fin n → ℝ)
    (ha : (Rat.castHom ℝ).mapMatrix A = L * R)
    (hb : (Rat.castHom ℝ).mapMatrix B = L * diagonal s * R) :
    (∑ i, s i) = ((A⁻¹ * B).trace : ℚ) := by
  have nz : A.det ≠ 0 := by
    intro h
    have ht := RingHom.map_det (Rat.castHom ℝ) A
    rw [ha, det_mul, h, map_zero] at ht
    exact (mul_ne_zero hL hR) ht.symm
  let X := (Rat.castHom ℝ).mapMatrix (A⁻¹ * B)
  have eq : L * (R * X) = L * (diagonal s * R) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ha, ← hb]
    exact (map_mul (Rat.castHom ℝ).mapMatrix A (A⁻¹ * B)).symm.trans
      (congrArg _ (mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr nz)))
  have leq : R * X = diagonal s * R := by
    have h := congrArg (fun Y => L⁻¹ * Y) eq
    simpa only [nonsing_inv_mul_cancel_left L _ (isUnit_iff_ne_zero.mpr hL)] using h
  have req : diagonal s = R * X * R⁻¹ := by
    rw [leq, mul_nonsing_inv_cancel_right R _ (isUnit_iff_ne_zero.mpr hR)]
  calc
    _ = (diagonal s).trace := (trace_diagonal _).symm
    _ = X.trace := by
      rw [req, trace_mul_cycle, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR), one_mul]
    _ = _ := (AddMonoidHom.map_trace (Rat.castHom ℝ) (A⁻¹ * B)).symm

private theorem fin_power_rat (r w : Fin n → ℝ) (hr : Function.Injective r)
    (hpos : ∀ i, 0 < w i)
    (hm : ∀ k : ℕ, ∃ q : ℚ, (∑ i, w i * r i ^ k) = (q : ℝ))
    (k : ℕ) : ∃ q : ℚ, (∑ i, r i ^ k) = (q : ℝ) := by
  choose q hq using hm
  let H (k : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => q (i.val+j.val+k)
  let V := vandermonde r
  let L := Vᵀ * diagonal w
  have hv : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hr
  have hl : L.det ≠ 0 := by
    unfold L
    rw [det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero hv (Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne')
  have hankel (k : ℕ) : (Rat.castHom ℝ).mapMatrix (H k) =
      L * diagonal (fun i => r i ^ k) * V := by
    ext i j
    change (q (i.val+j.val+k) : ℝ) = _
    rw [← hq, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    unfold L
    rw [mul_diagonal, mul_diagonal, transpose_apply]
    simp only [V, vandermonde_apply, pow_add]
    ring
  have h0 : (Rat.castHom ℝ).mapMatrix (H 0) = L * V := by
    rw [hankel]
    simp [diagonal_one]
  exact ⟨_, trace_equiv (H 0) (H k) L V hl hv _ h0 (hankel k)⟩

theorem power_rat {S : Finset ℝ} (w : ℝ → ℝ) (hpos : ∀ r ∈ S, 0 < w r)
    (h : ∀ k : ℕ, ∃ q : ℚ, (∑ r ∈ S, w r * r^k) = (q : ℝ))
    (k : ℕ) : ∃ q : ℚ, (∑ r ∈ S, r^k) = (q : ℝ) := by
  let e := (Fintype.equivFin S).symm
  let r (i : Fin (Fintype.card S)) : ℝ := (e i).val
  have hr : Function.Injective r := Subtype.val_injective.comp e.injective
  have reindex (f : ℝ → ℝ) : (∑ i, f (r i)) = ∑ x ∈ S, f x :=
    (Fintype.sum_equiv e _ (fun x => f x.val) (fun _ => rfl)).trans (Finset.sum_coe_sort S f)
  have hm (l : ℕ) : ∃ q : ℚ, (∑ i, w (r i) * r i ^ l) = (q : ℝ) := by
    rw [reindex (fun x => w x * x ^ l)]
    exact h l
  rw [← reindex (fun x => x ^ k)]
  exact fin_power_rat r (fun i => w (r i)) hr (fun i => hpos _ (e i).property) hm k

end Hankel

/-- On a finite support with positive weights and rational moments, the sum
of squared differences of all ordered pairs is rational. -/
theorem moment_rational {S : Finset ℝ} (w : ℝ → ℝ) (hpos : ∀ r ∈ S, 0 < w r)
    (h : ∀ k : ℕ, ∃ q : ℚ, (∑ r ∈ S, w r * r^k) = (q : ℝ)) :
    ∃ q : ℚ, (∑ x ∈ S, ∑ y ∈ S, (x-y)^2) = (q : ℝ) := by
  obtain ⟨a, ha⟩ := Hankel.power_rat w hpos h 1
  obtain ⟨b, hb⟩ := Hankel.power_rat w hpos h 2
  simp only [pow_one] at ha
  refine ⟨2 * S.card * b - 2 * a^2, ?_⟩
  push_cast
  have sub (x y : ℝ) : (x-y)^2 = x^2 + y^2 - 2*x*y := by ring
  have inner (x : ℝ) : (∑ y ∈ S, 2 * x * y) = 2*x*a := by
    exact (Finset.mul_sum S (fun y : ℝ => y) (2*x)).symm.trans (congrArg (2*x*·) ha)
  have outer : (∑ x ∈ S, 2*x*(a:ℝ)) = 2*a*(a:ℝ) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ha]
  simp only [sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, inner, outer, hb]
  ring

end PST
end

-- PST.Basic
section
/-! A denominator-cleared form of equation (2.4) of the quadratic manuscript.
A single positive integer weight is attached to each vertex. Only the
weights of the two distinguished vertices have to be equal. -/

namespace PST

variable {V : Type*} [Fintype V]

/-- A locally checkable Krawtchouk certificate at scale t. -/
structure Certificate (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (d t : ℕ) where
  rank : V → ℕ
  w : V → ℕ
  tpos : 0 < t
  pos : ∀ x, 0 < w x
  bound : ∀ x, rank x ≤ d
  left : ∀ x, rank x = 0 ↔ x = u
  right : ∀ x, rank x = d ↔ x = v
  ends : w u = w v
  step : ∀ x y, G.Adj x y → rank y + 1 = rank x ∨ rank x + 1 = rank y
  lower : ∀ x, (∑ y ∈ G.neighborFinset x,
    if rank y + 1 = rank x then w y else 0) = t * rank x * w x
  upper : ∀ x, (∑ y ∈ G.neighborFinset x,
    if rank x + 1 = rank y then w y else 0) = t * (d - rank x) * w x

end PST
end

-- PST.Dynamics
section
/-!
# Exact transfer from a local certificate

The two neighbour identities give the full trajectory, not just its value at
the transfer time. Differentiate a product of powers of sine and cosine and
identify the derivative with the adjacency action. To justify uniqueness
directly, differentiate the transported state exp((z-s)A) f(s).
-/

open scoped Matrix Matrix.Norms.Operator

noncomputable section
namespace PST

variable {V : Type*} [Fintype V]

/-- Matrix exponential solution formula, proved without diagonalization. -/
theorem solution_eq_exp [DecidableEq V] (A : Matrix V V ℂ) (f : ℂ → V → ℂ)
    (hf : ∀ s x, HasDerivAt (fun z => f z x) ((A *ᵥ f s) x) s) (z : ℂ) :
    NormedSpace.exp (z • A) *ᵥ f 0 = f z := by
  let M := fun s : ℂ => NormedSpace.exp ((z - s) • A)
  have hM (s : ℂ) (i j : V) :
      HasDerivAt (fun b => M b i j) (-(M s * A) i j) s := by
    let L : Matrix V V ℂ →L[ℂ] ℂ :=
      ⟨Matrix.entryLinearMap ℂ ℂ i j, continuous_id.matrix_elem i j⟩
    have h : HasDerivAt M (-(M s * A)) s := by
      have h' := (hasDerivAt_exp_smul_const A (z - s)).scomp s
        ((hasDerivAt_id' s).const_sub z)
      simpa only [neg_smul, one_smul, M, Function.comp_def] using! h'
    exact L.hasFDerivAt.comp_hasDerivAt s h
  funext x
  let g := fun s : ℂ => (M s *ᵥ f s) x
  have hg (s : ℂ) : HasDerivAt g 0 s := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ)
      (fun (i : V) _ => (hM s x i).fun_mul (hf s i))
    have hcancel : (∑ i : V, (-(M s * A) x i * f s i + M s x i * (A *ᵥ f s) i)) = 0 := by
      simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
      change -((M s * A) *ᵥ f s) x + (M s *ᵥ (A *ᵥ f s)) x = 0
      rw [Matrix.mulVec_mulVec, neg_add_cancel]
    rw [hcancel] at hh
    exact hh
  have h := is_const_of_deriv_eq_zero (f := g) (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) 0 z
  simpa only [g, M, sub_zero, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using h

namespace Certificate

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {d t : ℕ}
    (C : Certificate G u v d t)

/-- Rank and complementary rank are kept separate to simplify the boundary cases. -/
def profile (a b : ℕ) (X Y : ℂ) := X ^ a * Y ^ b

/-- Adjacency action on any weighted monomial in rank and complementary rank. -/
theorem adj_profile (x : V) (X Y : ℂ) :
    (G.adjMatrix ℂ *ᵥ (fun y => (C.w y : ℂ) * profile (C.rank y) (d - C.rank y) X Y)) x =
      ((t * C.rank x * C.w x : ℕ) : ℂ) * profile (C.rank x - 1) (d - C.rank x + 1) X Y +
      ((t * (d - C.rank x) * C.w x : ℕ) : ℂ) * profile (C.rank x + 1) (d - C.rank x - 1) X Y := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, ← C.lower x, ← C.upper x, Nat.cast_sum, Nat.cast_sum,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y hy
  have hx := C.bound x
  rcases C.step x y ((G.mem_neighborFinset x y).mp hy) with h | h
  · rw [if_pos h, if_neg (show C.rank x + 1 ≠ C.rank y by omega),
        Nat.cast_zero, zero_mul, add_zero, show C.rank x - 1 = C.rank y by omega,
        show d - C.rank x + 1 = d - C.rank y by omega]
  · rw [if_pos h, if_neg (show C.rank y + 1 ≠ C.rank x by omega),
        Nat.cast_zero, zero_mul, zero_add, h, show d - C.rank x - 1 = d - C.rank y by omega]

/-- The candidate solution, scaled by the common endpoint weight. -/
def state (s : ℂ) (x : V) : ℂ :=
  (C.w x : ℂ) * profile (C.rank x) (d - C.rank x)
    (-Complex.I * Complex.sin (t * s)) (Complex.cos (t * s))

private theorem trig_pair (t : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ => -Complex.I * Complex.sin (t * z))
      ((-Complex.I) * t * Complex.cos (t * s)) s ∧
    HasDerivAt (fun z : ℂ => Complex.cos (t * z))
      ((-Complex.I) * t * (-Complex.I * Complex.sin (t * s))) s := by
  have h : HasDerivAt (fun z : ℂ => (t : ℂ) * z) t s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (t : ℂ)
  constructor
  · convert! h.csin.const_mul (-Complex.I) using 1
    ring
  · have e : (-Complex.I) * t * (-Complex.I * Complex.sin (t * s)) =
        -Complex.sin (t * s) * t := by
      calc
        _ = Complex.I * Complex.I * (t * Complex.sin (t * s)) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [e]
    exact h.ccos

/-- The certificate gives the Schrödinger equation at every vertex. -/
theorem state_deriv (s : ℂ) (x : V) :
    HasDerivAt (fun z => C.state z x)
      ((((-Complex.I) • G.adjMatrix ℂ) *ᵥ C.state s) x) s := by
  obtain ⟨hs, hc⟩ := trig_pair t s
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  unfold state
  rw [C.adj_profile]
  unfold profile
  convert! (((hs.fun_pow (C.rank x)).fun_mul (hc.fun_pow (d - C.rank x))).const_mul
    (C.w x : ℂ)) using 1
  simp only [Nat.cast_mul, pow_succ]
  ring

variable [DecidableEq V]

theorem state_zero : C.state 0 = (C.w u : ℂ) • (Pi.single u 1 : V → ℂ) := by
  funext x
  by_cases hx : x = u
  · subst x
    simp [state, profile, (C.left u).mpr rfl]
  · have h : C.rank x ≠ 0 := mt (C.left x).mp hx
    simp [state, profile, zero_pow h, Pi.single_eq_of_ne hx]

theorem state_final :
    C.state ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ) =
      (C.w u : ℂ) • ((-Complex.I)^d • (Pi.single v 1 : V → ℂ)) := by
  have h : (t : ℂ) * ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by
    have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.tpos.ne'
    push_cast
    field_simp
  funext x
  simp only [state, profile, h, Complex.cos_pi_div_two, Complex.sin_pi_div_two, mul_one]
  by_cases hx : x = v
  · subst x
    simp [(C.right v).mpr rfl, C.ends]
  · have hne : d - C.rank x ≠ 0 := by
      have hle := C.bound x
      have hne' := mt (C.right x).mp hx
      omega
    simp [zero_pow hne, Pi.single_eq_of_ne hx]

include C in
/-- Exact perfect state transfer at time π/(2t), with the phase explicitly given. -/
theorem transfer :
    (NormedSpace.exp (((-Complex.I) * ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ)) • G.adjMatrix ℂ)).mulVec
      (Pi.single u 1) = (-Complex.I)^d • (Pi.single v 1 : V → ℂ) := by
  have h := solution_eq_exp ((-Complex.I) • G.adjMatrix ℂ) C.state C.state_deriv
    ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ)
  rw [C.state_zero, C.state_final, Matrix.mulVec_smul, smul_smul,
      mul_comm _ (-Complex.I)] at h
  exact smul_right_injective (V → ℂ) (Nat.cast_ne_zero.mpr (C.pos u).ne' : (C.w u : ℂ) ≠ 0) h

end Certificate

end PST
end
end

-- PST.Speed
section
/-!
# The universal time-dependent speed bound

For each distance cut, differentiate the probability outside the cut.
Currents internal to a set cancel in pairs. Cauchy–Schwarz on the oriented
edges of a cut controls its current by the masses of the two boundary layers.
The proof does not assume a quotient, connectedness or a spectral theorem.
-/
noncomputable section
namespace PST.Speed

open Finset
open scoped Matrix Matrix.Norms.Operator ComplexConjugate

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)

/-- The column of the adjacency evolution starting at vertex u. -/
def walk [DecidableEq V] (s : ℝ) : V → ℂ :=
  NormedSpace.exp (((-Complex.I) * (s : ℂ)) • G.adjMatrix ℂ) *ᵥ Pi.single u 1

theorem walk_zero [DecidableEq V] : walk G u 0 = Pi.single u 1 := by
  simp only [walk, Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

theorem walk_deriv [DecidableEq V] (s : ℝ) (x : V) :
    HasDerivAt (fun b => walk G u b x)
      ((-Complex.I) * ∑ y ∈ G.neighborFinset x, walk G u s y) s := by
  let A := (-Complex.I) • G.adjMatrix ℂ
  let f := fun b : ℂ => NormedSpace.exp (b • A) *ᵥ Pi.single u (1 : ℂ)
  have h (z : ℂ) : HasDerivAt (fun b => f b x) ((A *ᵥ f z) x) z := by
    let L : Matrix V V ℂ →L[ℂ] ℂ :=
      ⟨Matrix.entryLinearMap ℂ ℂ x u, continuous_id.matrix_elem x u⟩
    unfold f
    simp_rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    exact L.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const' A z)
  have hw (b : ℝ) : f b = walk G u b := by
    unfold f A walk
    rw [smul_smul, mul_comm _ (-Complex.I)]
  have hh := (h s).comp_ofReal (z := s)
  simp_rw [hw, A, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_mulVec_apply] at hh
  exact hh

/-- Probability current from y to x, extended by zero on nonedges. -/
def current (z : V → ℂ) (x y : V) : ℝ :=
  if G.Adj x y then 2 * (z y * conj (z x)).im else 0

omit [Fintype V] in
theorem current_swap (z : V → ℂ) (x y : V) :
    current G z x y = - current G z y x := by
  by_cases h : G.Adj x y
  · simp only [current, if_pos h, if_pos h.symm, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · simp [current, h, mt SimpleGraph.Adj.symm h]

omit [Fintype V] in
theorem current_le (z : V → ℂ) (x y : V) :
    current G z x y ≤ 2 * (‖z x‖ * ‖z y‖) := by
  unfold current
  split
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa [norm_mul, mul_comm] using Complex.im_le_norm (z y * conj (z x))
  · positivity

theorem coordinate_deriv [DecidableEq V] (s : ℝ) (x : V) :
    HasDerivAt (fun b => ‖walk G u b x‖ ^ 2)
      (∑ y, current G (walk G u s) x y) s := by
  have h := walk_deriv G u s x
  have hr : HasDerivAt (fun b => (walk G u b x).re)
      ((-Complex.I) * ∑ y ∈ G.neighborFinset x, walk G u s y).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  have hi : HasDerivAt (fun b => (walk G u b x).im)
      ((-Complex.I) * ∑ y ∈ G.neighborFinset x, walk G u s y).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h
  simp only [Complex.sq_norm, Complex.normSq_apply]
  convert! (hr.fun_mul hr).add (hi.fun_mul hi) using 1
  simp only [current, ← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter, ← Finset.mul_sum,
    ← Complex.im_sum, ← Finset.sum_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

omit [Fintype V] in
/-- Internal currents cancel for any finite set, including the full vertex set. -/
theorem internal_zero (z : V → ℂ) (S : Finset V) :
    ∑ x ∈ S, ∑ y ∈ S, current G z x y = 0 := by
  have h : (∑ x ∈ S, ∑ y ∈ S, current G z x y) =
      -(∑ x ∈ S, ∑ y ∈ S, current G z x y) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun x _ => current_swap G z x y
  linarith

def mass (S : Finset V) (z : V → ℂ) : ℝ := ∑ x ∈ S, ‖z x‖ ^ 2

omit [Fintype V] in
lemma mass_nonneg (S : Finset V) (z : V → ℂ) : 0 ≤ mass S z :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype V] in
lemma mass_single [DecidableEq V] (S : Finset V) (v : V) (a : ℂ) :
    mass S (a • (Pi.single v 1 : V → ℂ)) = if v ∈ S then ‖a‖ ^ 2 else 0 := by
  unfold mass
  by_cases hv : v ∈ S
  · rw [sum_eq_single_of_mem v hv, if_pos hv]
    · simp
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
  · rw [if_neg hv]
    apply sum_eq_zero
    intro x hx
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    simp [Pi.single_eq_of_ne hne]

theorem mass_total [DecidableEq V] (s : ℝ) : mass univ (walk G u s) = 1 := by
  have h (b : ℝ) : HasDerivAt (fun a => mass univ (walk G u a)) 0 b := by
    have h' := HasDerivAt.fun_sum (u := univ) fun (x : V) _ => coordinate_deriv G u b x
    rw [internal_zero] at h'
    exact h'
  have hh := is_const_of_deriv_eq_zero (f := fun a => mass univ (walk G u a))
    (fun b => (h b).differentiableAt) (fun b => (h b).deriv) s 0
  rw [hh, walk_zero]
  simpa using mass_single (univ : Finset V) u 1

/-- Vertices of a fixed rank and vertices strictly beyond a cut. -/
def layer (i : ℕ) : Finset V := univ.filter (fun x => G.dist u x = i)
def outer (i : ℕ) : Finset V := univ.filter (fun x => i < G.dist u x)

/-- Each crossing edge is oriented from the higher endpoint to the lower. -/
def cut (i : ℕ) : Finset (V × V) :=
  ((layer G u (i+1)) ×ˢ (layer G u i)).filter (fun p => G.Adj p.1 p.2)

omit [DecidableRel G.Adj] in
@[simp] lemma mem_layer (i : ℕ) (x : V) : x ∈ layer G u i ↔ G.dist u x = i := by
  simp [layer]

omit [DecidableRel G.Adj] in
@[simp] lemma mem_outer (i : ℕ) (x : V) : x ∈ outer G u i ↔ i < G.dist u x := by
  simp [outer]

@[simp] lemma mem_cut (i : ℕ) (p : V × V) :
    p ∈ cut G u i ↔ (G.dist u p.1 = i + 1 ∧ G.dist u p.2 = i) ∧ G.Adj p.1 p.2 := by
  simp [cut]

omit [Fintype V] [DecidableRel G.Adj] in
lemma dist_step {x y : V} (h : G.Adj x y) : G.dist u x ≤ G.dist u y + 1 := by
  by_cases hr : G.Reachable u y
  · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    simpa [hw] using SimpleGraph.dist_le (w.concat h.symm)
  · have hx : ¬G.Reachable u x := fun r => hr (r.trans h.reachable)
    simp [SimpleGraph.dist_eq_zero_of_not_reachable hx]

theorem cut_deriv [DecidableEq V] (i : ℕ) (s : ℝ) :
    HasDerivAt (fun b => mass (outer G u i) (walk G u b))
      (∑ p ∈ cut G u i, current G (walk G u s) p.1 p.2) s := by
  let S := outer G u i
  let T := univ.filter (fun y => ¬ i < G.dist u y)
  let J := current G (walk G u s)
  have h := HasDerivAt.fun_sum (u := S) fun (x : V) _ => coordinate_deriv G u s x
  have he : (∑ x ∈ S, ∑ y, J x y) = (∑ p ∈ cut G u i, J p.1 p.2) := by
    have hp (x : V) : (∑ y, J x y) = (∑ y ∈ S, J x y) + ∑ y ∈ T, J x y :=
      (sum_filter_add_sum_filter_not univ (fun y => i < G.dist u y) (J x)).symm
    simp_rw [hp]
    rw [Finset.sum_add_distrib, show (∑ x ∈ S, ∑ y ∈ S, J x y) = 0 from
      internal_zero G (walk G u s) S, zero_add, ← Finset.sum_product']
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨⟨hx, hy⟩, _⟩ := (mem_cut G u i p).mp hp
      simp [S, T, hx, hy]
    · intro p hp hn
      simp only [S, T, mem_product, mem_outer, mem_filter, mem_univ, true_and] at hp
      have hna : ¬ G.Adj p.1 p.2 := by
        intro ha
        have hs := dist_step G u ha
        exact hn ((mem_cut G u i p).mpr ⟨⟨by omega, by omega⟩, ha⟩)
      simp [J, current, hna]
  exact he ▸ h

/-- Cauchy–Schwarz on the cut, then enlargement to the whole pair of layers. -/
theorem cut_le (i : ℕ) (z : V → ℂ) :
    (∑ p ∈ cut G u i, current G z p.1 p.2) ≤
      Real.sqrt (cut G u i).card *
        (mass (layer G u (i+1)) z + mass (layer G u i) z) := by
  let E := cut G u i
  let S := layer G u (i+1)
  let T := layer G u i
  let f := fun p : V × V => ‖z p.1‖ * ‖z p.2‖
  have hsq : (∑ p ∈ E, f p ^ 2) ≤ mass S z * mass T z := by
    have hsub : E ⊆ S ×ˢ T := Finset.filter_subset _ _
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p => f p ^ 2) (fun _ _ _ => sq_nonneg _))
    simp only [Finset.sum_product, f, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, mass, le_refl]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt E (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  simp only [mul_one] at hcs
  have hroot : Real.sqrt (∑ p ∈ E, f p ^ 2) ≤ (mass S z + mass T z) / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact div_nonneg (add_nonneg (mass_nonneg S z) (mass_nonneg T z)) (by norm_num)
    · nlinarith [sq_nonneg (mass S z - mass T z)]
  calc
    _ ≤ ∑ p ∈ E, 2 * f p := sum_le_sum fun p _ => current_le G z p.1 p.2
    _ = 2 * ∑ p ∈ E, f p := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (Real.sqrt E.card * ((mass S z + mass T z) / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hcs.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))
    _ = _ := by change _ = Real.sqrt E.card * (mass S z + mass T z); ring

omit [DecidableRel G.Adj] in
lemma disjoint_layers (d k : ℕ) :
    Set.PairwiseDisjoint (↑(range d) : Set ℕ) (fun i => layer G u (i+k)) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  rw [mem_layer] at hx hy
  omega

omit [DecidableRel G.Adj] in
lemma layer_mass_sum [DecidableEq V] (d k : ℕ) (z : V → ℂ) :
    ∑ i ∈ range d, mass (layer G u (i+k)) z ≤ mass univ z := by
  unfold mass
  rw [← Finset.sum_biUnion (disjoint_layers G u d k)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

variable [DecidableEq V] (v : V) {τ : ℝ} {γ : ℂ}
    (hγ : ‖γ‖ = 1) (h : walk G u τ = γ • (Pi.single v 1 : V → ℂ))

lemma init_outer (i : ℕ) : mass (outer G u i) (walk G u 0) = 0 := by
  rw [walk_zero]
  simpa [SimpleGraph.dist_self] using mass_single (outer G u i) u 1

include hγ h in
lemma end_outer (i : ℕ) (hi : i < G.dist u v) :
    mass (outer G u i) (walk G u τ) = 1 := by
  rw [h, mass_single, if_pos ((mem_outer G u i v).mpr hi), hγ, one_pow]

include hγ h in
lemma cut_pos (i : ℕ) (hi : i < G.dist u v) : 0 < (cut G u i).card := by
  by_contra! hcard
  have hc : cut G u i = ∅ := card_eq_zero.mp (by omega)
  have hder (s : ℝ) : HasDerivAt (fun b => mass (outer G u i) (walk G u b)) 0 s := by
    simpa only [hc, sum_empty] using cut_deriv G u i s
  have hh := is_const_of_deriv_eq_zero (f := fun b => mass (outer G u i) (walk G u b))
    (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) 0 τ
  rw [init_outer, end_outer G u v hγ h i hi] at hh
  exact zero_ne_one hh

include hγ h in
/-- Weighted distance cut estimate, valid for the first transfer and any later transfer. -/
theorem speed (ht : 0 < τ) :
    ∑ i ∈ range (G.dist u v), 1 / Real.sqrt (cut G u i).card ≤ 2 * τ := by
  let d := G.dist u v
  let F := fun s : ℝ =>
    ∑ i ∈ range d, mass (outer G u i) (walk G u s) / Real.sqrt (cut G u i).card
  have hder (s : ℝ) : HasDerivAt F
      (∑ i ∈ range d, (∑ p ∈ cut G u i, current G (walk G u s) p.1 p.2) /
        Real.sqrt (cut G u i).card) s :=
    HasDerivAt.fun_sum fun i _ => (cut_deriv G u i s).div_const _
  have hle (s : ℝ) : deriv F s ≤ 2 := by
    rw [(hder s).deriv]
    calc
      _ ≤ ∑ i ∈ range d, (mass (layer G u (i+1)) (walk G u s) +
          mass (layer G u i) (walk G u s)) := by
        apply sum_le_sum
        intro i hi
        have hp := cut_pos G u v hγ h i (mem_range.mp hi)
        exact (div_le_iff₀' (by positivity)).mpr (cut_le G u i _)
      _ ≤ 2 := by
        rw [sum_add_distrib]
        have h1 := layer_mass_sum G u d 1 (walk G u s)
        have h0 := layer_mass_sum G u d 0 (walk G u s)
        rw [mass_total] at h0 h1
        exact (add_le_add h1 h0).trans (by norm_num)
  have hmv := image_sub_le_mul_sub_of_deriv_le (f := F)
    (fun s => (hder s).differentiableAt) hle ht.le
  have h0 : F 0 = 0 := by simp [F, init_outer]
  rw [h0, sub_zero, sub_zero] at hmv
  refine le_trans (le_of_eq ?_) hmv
  exact sum_congr rfl fun i hi => by rw [end_outer G u v hγ h i (mem_range.mp hi)]


include hγ h in
/-- The sum of geometric widths of consecutive layers bounds the distance. -/
theorem distance_sq (ht : 0 < τ) :
    (G.dist u v : ℝ)^2 ≤ 2 * τ *
      ∑ i ∈ range (G.dist u v), Real.sqrt (cut G u i).card := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range (G.dist u v))
      (r := fun _ => (1 : ℝ)) (f := fun i => 1 / Real.sqrt (cut G u i).card)
      (g := fun i => Real.sqrt (cut G u i).card)
      (fun _ _ => by positivity) (fun _ _ => by positivity)
      (fun i hi => by
        have hp := cut_pos G u v hγ h i (mem_range.mp hi)
        rw [one_pow, div_mul_cancel₀ _ (by positivity)])
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_range] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (speed G u v hγ h ht)
    (sum_nonneg fun _ _ => Real.sqrt_nonneg _))

omit [DecidableRel G.Adj] in
lemma layer_card_sum (d k : ℕ) :
    ∑ i ∈ range d, (↑(layer G u (i+k)).card : ℝ) ≤ Fintype.card V := by
  rw [← Nat.cast_sum, ← Finset.card_biUnion (disjoint_layers G u d k)]
  exact_mod_cast Finset.card_le_univ _

lemma width_le_card (d : ℕ) :
    ∑ i ∈ range d, Real.sqrt (cut G u i).card ≤ Fintype.card V := by
  calc
    _ ≤ ∑ i ∈ range d, ((↑(layer G u (i+1)).card : ℝ) + (layer G u i).card) / 2 := by
      refine sum_le_sum ?_
      intro i _
      have hs : (cut G u i).card ≤ (layer G u (i+1)).card * (layer G u i).card :=
        (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
      have hs' : (↑(cut G u i).card : ℝ) ≤
          (↑(layer G u (i+1)).card : ℝ) * (layer G u i).card := by exact_mod_cast hs
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [sq_nonneg ((↑(layer G u (i+1)).card : ℝ) - (layer G u i).card)]⟩
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib]
      have h0 := layer_card_sum G u d 0
      simp only [Nat.add_zero] at h0
      linarith [layer_card_sum G u d 1]

/-- Orienting crossing edges from higher to lower rank makes them inject into the edge set. -/
lemma cuts_card_le (d : ℕ) :
    ∑ i ∈ range d, (cut G u i).card ≤ G.edgeFinset.card := by
  have hd : Set.PairwiseDisjoint (↑(range d) : Set ℕ) (cut G u) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact hij (((mem_cut G u i p).mp hp).1.2.symm.trans ((mem_cut G u j p).mp hq).1.2)
  rw [← card_biUnion hd]
  apply Finset.card_le_card_of_injOn (fun p : V × V => s(p.1, p.2))
  · intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact SimpleGraph.mem_edgeFinset.mpr ((mem_cut G u i p).mp hi).2
  · intro p hp q hq heq
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hq
    obtain ⟨⟨h₁, h₂⟩, _⟩ := (mem_cut G u i p).mp hi
    obtain ⟨⟨h₃, h₄⟩, _⟩ := (mem_cut G u j q).mp hj
    rcases Sym2.eq_iff.mp heq with h' | ⟨h₅, h₆⟩
    · exact Prod.ext h'.1 h'.2
    · rw [h₅] at h₁
      rw [h₆] at h₂
      omega

lemma width_sq_le_edges (d : ℕ) :
    (∑ i ∈ range d, Real.sqrt (cut G u i).card)^2 ≤ (d : ℝ) * G.edgeFinset.card := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range d)
    (r := fun i => Real.sqrt (cut G u i).card)
    (f := fun _ => (1 : ℝ)) (g := fun i => (↑(cut G u i).card : ℝ))
    (fun _ _ => zero_le_one) (fun _ _ => by positivity)
    (fun _ _ => by rw [one_mul, Real.sq_sqrt (by positivity)])
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_range] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast cuts_card_le G u d)
    (by positivity))

include hγ h in
/-- Both order and size inequalities for any simple graph admitting transfer. -/
theorem bounds (ht : 0 < τ) :
    (G.dist u v : ℝ)^2 / (2 * τ) ≤ Fintype.card V ∧
    (G.dist u v : ℝ)^3 / (4 * τ^2) ≤ G.edgeFinset.card := by
  have hd := distance_sq G u v hγ h ht
  constructor
  · exact (div_le_iff₀' (by positivity)).mpr
      (hd.trans (mul_le_mul_of_nonneg_left (width_le_card G u (G.dist u v)) (by positivity)))
  · by_cases hzero : G.dist u v = 0
    · simp [hzero]
    have hp : 0 < (G.dist u v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hd 2
    rw [mul_pow] at hsq
    have hbound := hsq.trans (mul_le_mul_of_nonneg_left
      (width_sq_le_edges G u (G.dist u v)) (sq_nonneg _))
    apply (div_le_iff₀' (by positivity)).mpr
    apply le_of_mul_le_mul_left _ hp
    convert! hbound using 1 <;> ring

end PST.Speed
end
end

-- PST.Spectral
section
/-!
# The supported eigenvalues and their phases

A real orthogonal diagonalization gives scalar transfer equations over ℂ.
The spectral support is the set of *distinct* eigenvalues with nonzero
coefficient at the source. The return moments are rational because they
count walks. This supplies the input to the Hankel trace argument.
-/
noncomputable section
namespace PST.Spectral

open Finset
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem hermitian : (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix

def θ : V → ℝ := (hermitian G).eigenvalues
def U : Matrix V V ℝ := (hermitian G).eigenvectorUnitary
def R : Matrix V V ℝ := star (U G)

@[simp] theorem UR : U G * R G = 1 :=
  Unitary.coe_mul_star_self (hermitian G).eigenvectorUnitary

@[simp] theorem RU : R G * U G = 1 :=
  Unitary.coe_star_mul_self (hermitian G).eigenvectorUnitary

theorem spectral : G.adjMatrix ℝ = U G * Matrix.diagonal (θ G) * R G :=
  (hermitian G).spectral_theorem

theorem spectral_pow (k : ℕ) :
    (G.adjMatrix ℝ)^k = U G * Matrix.diagonal ((θ G) ^ k) * R G := by
  rw [← Matrix.diagonal_pow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, spectral, pow_succ]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (R G) (U G), RU, Matrix.one_mul]

omit [Fintype V] [DecidableEq V] in
theorem map_adj {K L : Type*} [Semiring K] [Semiring L] (φ : K →+* L) :
    (G.adjMatrix K).map φ = G.adjMatrix L := by
  ext i j
  simp [SimpleGraph.adjMatrix_apply, apply_ite φ]

theorem integral (j : V) : IsIntegral ℤ (θ G j) := by
  refine ⟨(G.adjMatrix ℤ).charpoly, Matrix.charpoly_monic _, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map, map_adj]
  exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp
    ((hermitian G).eigenvalues_mem_spectrum_real j)

theorem moment (u : V) (k : ℕ) :
    ∃ q : ℚ, (∑ j, R G j u ^ 2 * θ G j ^ k) = (q : ℝ) := by
  refine ⟨((G.adjMatrix ℚ)^k) u u, ?_⟩
  have hr : (Rat.castHom ℝ).mapMatrix (G.adjMatrix ℚ) = G.adjMatrix ℝ :=
    map_adj G (Rat.castHom ℝ)
  change _ = (Rat.castHom ℝ).mapMatrix ((G.adjMatrix ℚ)^k) u u
  rw [map_pow, hr, spectral_pow, Matrix.mul_apply]
  refine sum_congr rfl ?_
  intro j _
  rw [Matrix.mul_diagonal, Pi.pow_apply, R, Matrix.star_apply, star_trivial]
  ring

variable (u : V)

/-- The support records distinct eigenvalues, deleting the zero coefficients. -/
def support : Finset ℝ := (univ.filter fun j => R G j u ≠ 0).image (θ G)

def weight (r : ℝ) : ℝ := ∑ j ∈ univ.filter (fun j => R G j u ≠ 0) with θ G j = r,
  R G j u ^ 2

theorem mem_support (r : ℝ) :
    r ∈ support G u ↔ ∃ j, R G j u ≠ 0 ∧ θ G j = r := by
  simp [support]

theorem support_integral (r : ℝ) (hr : r ∈ support G u) : IsIntegral ℤ r := by
  obtain ⟨j, _, rfl⟩ := (mem_support G u r).mp hr
  exact integral G j

theorem weight_pos (r : ℝ) (hr : r ∈ support G u) : 0 < weight G u r := by
  obtain ⟨j, hj, rfl⟩ := (mem_support G u r).mp hr
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, by simp [hj], sq_pos_of_ne_zero hj⟩

theorem support_moment (k : ℕ) :
    ∃ q : ℚ, (∑ r ∈ support G u, weight G u r * r^k) = (q : ℝ) := by
  obtain ⟨q, hq⟩ := moment G u k
  refine ⟨q, ?_⟩
  let s := univ.filter fun j => R G j u ≠ 0
  have h : ∀ j ∈ s, θ G j ∈ support G u := fun j hj => mem_image_of_mem _ hj
  rw [← hq]
  calc
    _ = ∑ r ∈ support G u, ∑ j ∈ s with θ G j = r, R G j u ^ 2 * θ G j ^ k := by
      apply sum_congr rfl
      intro r _
      rw [weight, Finset.sum_mul]
      refine sum_congr rfl ?_
      intro j hj
      rw [(mem_filter.mp hj).2]
    _ = ∑ j ∈ s, R G j u ^ 2 * θ G j ^ k := sum_fiberwise_of_maps_to h _
    _ = _ := by
      refine Finset.sum_subset (subset_univ _) ?_
      intro j _ hj
      have hz : R G j u = 0 := by simpa [s] using hj
      simp [hz]

def Uc : Matrix V V ℂ := Complex.ofRealHom.mapMatrix (U G)
def Rc : Matrix V V ℂ := Complex.ofRealHom.mapMatrix (R G)

@[simp] theorem URc : Uc G * Rc G = 1 := by rw [Uc, Rc, ← map_mul, UR, map_one]
@[simp] theorem RUc : Rc G * Uc G = 1 := by rw [Uc, Rc, ← map_mul, RU, map_one]

theorem unitU : IsUnit (Uc G) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse (RUc G))

theorem spectral_complex :
    G.adjMatrix ℂ = Uc G * Matrix.diagonal (fun j => (θ G j : ℂ)) * Rc G := by
  have hh := congrArg (Complex.ofRealHom.mapMatrix (m := V)) (spectral G)
  rw [map_mul, map_mul, RingHom.mapMatrix_apply, map_adj] at hh
  simp only [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)] at hh
  exact hh

def phase (s a : ℝ) : ℂ := Complex.exp ((-Complex.I * (s : ℂ)) * (a : ℂ))

theorem walk_component (j : V) (s : ℝ) :
    (Rc G *ᵥ Speed.walk G u s) j = phase s (θ G j) * (R G j u : ℂ) := by
  have hi : (Uc G)⁻¹ = Rc G := Matrix.inv_eq_left_inv (RUc G)
  unfold Speed.walk
  rw [spectral_complex, ← hi, ← Matrix.smul_mul, ← Matrix.mul_smul,
    Matrix.exp_conj _ _ (unitU G), hi, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, RUc, Matrix.one_mul,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.coe_exp, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single_one, ← Complex.exp_eq_exp_ℂ]
  rfl

theorem phase_norm (s a : ℝ) : ‖phase s a‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_ne (s a : ℝ) : phase s a ≠ 0 := Complex.exp_ne_zero _

theorem phase_div (s x a : ℝ) :
    phase s x / phase s a = Complex.exp ((↑(-(s*(x-a))) : ℂ) * Complex.I) := by
  rw [phase, phase, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma phase_cycle (s x a : ℝ) (m : ℤ) (hm : s * (x-a) = 2 * Real.pi * (m : ℝ)) :
    phase s x = phase s a := by
  apply (div_eq_one_iff_eq (phase_ne s a)).mp
  rw [phase_div, hm]
  convert! Complex.exp_int_mul_two_pi_mul_I (-m) using 2
  push_cast
  ring

lemma phase_shift (s t x a : ℝ) (m : ℤ) (hm : (s - t) * (x-a) = 2 * Real.pi * (m : ℝ)) :
    phase t x = (phase t a / phase s a) * phase s x := by
  have h : phase s x / phase t x = phase s a / phase t a := by
    have hd (r : ℝ) : phase (s-t) r = phase s r / phase t r := by
      rw [phase, phase, phase, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [← hd, ← hd, phase_cycle (s-t) x a m hm]
  have he := (div_eq_div_iff (phase_ne t x) (phase_ne t a)).mp h
  rw [div_mul_eq_mul_div, eq_div_iff (phase_ne s a)]
  rw [mul_comm, ← he, mul_comm]

lemma rc_inj : Function.Injective (Rc G).mulVec :=
  Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse (URc G)))

lemma support_nonempty : (support G u).Nonempty := by
  by_contra he
  have hz : Rc G *ᵥ (Pi.single u 1 : V → ℂ) = Rc G *ᵥ 0 := by
    rw [Matrix.mulVec_zero, Matrix.mulVec_single_one]
    funext j
    change (R G j u : ℂ) = 0
    have h : R G j u = 0 := by
      by_contra h
      exact he ⟨θ G j, (mem_support G u _).mpr ⟨j, h, rfl⟩⟩
    rw [h, Complex.ofReal_zero]
  have h1 := congrFun (rc_inj G hz) u
  simp at h1

/-- Phase proportionality on the support suffices for proportional walks. -/
lemma walk_proportional (t s : ℝ) (c : ℂ)
    (h : ∀ x ∈ support G u, phase t x = c * phase s x) :
    Speed.walk G u t = c • Speed.walk G u s := by
  apply rc_inj G
  rw [Matrix.mulVec_smul]
  funext j
  rw [Pi.smul_apply, smul_eq_mul, walk_component, walk_component]
  by_cases hj : R G j u = 0
  · simp [hj]
  · rw [h _ ((mem_support G u _).mpr ⟨j, hj, rfl⟩), mul_assoc]

variable (v : V) {τ : ℝ} {γ : ℂ} (hγ : ‖γ‖ = 1)
    (hp : Speed.walk G u τ = γ • (Pi.single v 1 : V → ℂ))

include hp in
theorem phase_real (x : ℝ) (hx : x ∈ support G u) :
    ∃ r : ℝ, phase τ x = γ * (r : ℂ) := by
  obtain ⟨j, hj, rfl⟩ := (mem_support G u x).mp hx
  have h := walk_component G u j τ
  rw [hp, Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul] at h
  change γ * (R G j v : ℂ) = _ at h
  refine ⟨R G j v / R G j u, ?_⟩
  rw [Complex.ofReal_div, ← mul_div_assoc, eq_div_iff (Complex.ofReal_ne_zero.mpr hj)]
  exact h.symm

include hp in
theorem phase_integer (a : ℝ) (ha : a ∈ support G u) (x : ℝ) (hx : x ∈ support G u) :
    ∃ k : ℤ, τ * (x-a) = Real.pi * (k : ℝ) := by
  obtain ⟨r, hr⟩ := phase_real G u v hp x hx
  obtain ⟨q, hq⟩ := phase_real G u v hp a ha
  have hn : γ ≠ 0 := by
    intro h
    exact phase_ne τ x (hr.trans (by rw [h, zero_mul]))
  have h : Real.sin (-(τ * (x-a))) = 0 := by
    rw [← Complex.exp_ofReal_mul_I_im, ← phase_div, hr, hq, mul_div_mul_left _ _ hn,
      ← Complex.ofReal_div, Complex.ofReal_im]
  obtain ⟨n, hn'⟩ := Real.sin_eq_zero_iff.mp h
  exact ⟨-n, by rw [Int.cast_neg]; linarith⟩


include hp in
theorem phase_odd (hne : u ≠ v) (a : ℝ) (ha : a ∈ support G u) :
    ∃ x ∈ support G u, ∃ k : ℤ, Odd k ∧ τ * (x-a) = Real.pi * (k : ℝ) := by
  by_contra hn
  have hsame (x : ℝ) (hx : x ∈ support G u) : phase τ x = phase τ a * phase 0 x := by
    obtain ⟨k,hk⟩ := phase_integer G u v hp a ha x hx
    have hke : Even k := Int.not_odd_iff_even.mp fun h => hn ⟨x, hx, k, h, hk⟩
    obtain ⟨m, hm⟩ := hke
    have hm' : τ * (x-a) = 2 * Real.pi * (m : ℝ) := by
      rw [hk, hm, Int.cast_add]; ring
    rw [phase_cycle τ x a m hm', show phase 0 x = 1 by simp [phase], mul_one]
  have hh := walk_proportional G u τ 0 (phase τ a) hsame
  rw [hp, Speed.walk_zero] at hh
  have he := congrFun hh u
  simp [Pi.single_eq_of_ne hne, (phase_ne τ a).symm] at he

include hγ hp in
/-- Every nontrivial transfer admits a transfer time no larger than π. -/
theorem short_time (ht : 0 < τ) (hne : u ≠ v) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
      Speed.walk G u t = c • (Pi.single v 1 : V → ℂ) := by
  obtain ⟨a, ha⟩ := support_nonempty G u
  have hrat := moment_rational (weight G u) (weight_pos G u) (support_moment G u)
  obtain ⟨t, ht', hle, he⟩ := compressTime ht ha (support_integral G u) hrat
    (phase_integer G u v hp a ha) (phase_odd G u v hp hne a ha)
  refine ⟨t, ht', hle, (phase t a / phase τ a) * γ, ?_, ?_⟩
  · simp [phase_norm, hγ]
  · have hrel (x : ℝ) (hx : x ∈ support G u) :
        phase t x = phase t a / phase τ a * phase τ x := by
      obtain ⟨m,hm⟩ := he x hx
      exact phase_shift τ t x a m hm
    rw [walk_proportional G u t τ _ hrel, hp, smul_smul]

include hγ hp in
/-- Unconditional lower bounds for the number of vertices and the number of edges.
Only the weak universal time bound π is used. -/
theorem bounds (ht : 0 < τ) :
    (G.dist u v : ℝ)^2 / (2 * Real.pi) ≤ Fintype.card V ∧
    (G.dist u v : ℝ)^3 / (4 * Real.pi^2) ≤ G.edgeFinset.card := by
  by_cases heq : u = v
  · subst v
    simp [SimpleGraph.dist_self]
  obtain ⟨t, ht', hle, c, hc, hp'⟩ := short_time G u v hγ hp ht heq
  obtain ⟨hn, hm⟩ := Speed.bounds G u v hc hp' ht'
  constructor
  · exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num))) hn
  · exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le hle 2) (by norm_num))) hm

end PST.Spectral
end
end

-- PST.Integral
section
/-! An integral-gap support consists of integers: its barycentre is rational
by the Hankel argument, and each supported eigenvalue is integral over ℤ. -/
noncomputable section
namespace PST.Spectral

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u : V)

theorem integral_support {a : ℝ} (ha : a ∈ support G u)
    (h : ∀ x ∈ support G u, ∃ k : ℤ, x - a = (k:ℝ)) :
    ∀ x ∈ support G u, ∃ k : ℤ, x = (k:ℝ) := by
  choose! p hp using h
  let S := support G u
  obtain ⟨m, hm⟩ := Hankel.power_rat (weight G u) (weight_pos G u) (support_moment G u) 1
  simp only [pow_one] at hm
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  let q : ℚ := (m - ∑ x ∈ S, (p x : ℚ)) / S.card
  have hq : a = (q : ℝ) := by
    unfold q
    push_cast
    rw [eq_div_iff hcard, ← hm]
    have hx : (∑ x ∈ S, (p x : ℝ)) = (∑ x ∈ S, x) - S.card * a := by
      calc
        _ = ∑ x ∈ S, (x - a) := Finset.sum_congr rfl fun x hx => (hp x hx).symm
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hx]
    change a * (S.card : ℝ) = (∑ x ∈ S, x) - ((∑ x ∈ S, x) - S.card * a)
    ring
  have hi := support_integral G u a ha
  rw [hq] at hi
  have hiq : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hiq
  have ha' : a = (z : ℝ) := by rw [hq, ← hz]; simp
  intro x hx
  exact ⟨p x + z, by rw [Int.cast_add, ← hp x hx, ← ha']; ring⟩

theorem phase_pi (k : ℤ) :
    phase Real.pi (k : ℝ) = if (k : ZMod 2) = 0 then 1 else -1 := by
  unfold phase
  rw [Complex.ofReal_intCast,
    show -Complex.I * Real.pi * k = (k : ℂ) * (-(Real.pi * Complex.I)) by ring,
    Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  split
  · next he => exact (ZMod.intCast_eq_zero_iff_even.mp he).neg_one_zpow
  · next ho => exact (Int.not_even_iff_odd.mp (mt ZMod.intCast_eq_zero_iff_even.mpr ho)).neg_one_zpow

end PST.Spectral
end
end

-- PST.Parity
section
/-!
# The mod-two obstruction

Two integral vectors supported respectively on even and odd integer
eigenvalues cannot have the same nonzero reduction modulo 2. We use
successive applications of A − k I rather than working with polynomials.
-/
namespace PST.Parity
open Matrix
open scoped Matrix
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem kernel_disjoint (A : Matrix V V (ZMod 2)) (x : V → ZMod 2)
    (m n : ℕ) (hm : A^m *ᵥ x = 0) (hn : (A - 1)^n *ᵥ x = 0) : x = 0 := by
  induction m generalizing x with
  | zero => simpa using hm
  | succ m ih =>
    have ha : A *ᵥ x = 0 := by
      apply ih
      · rw [mulVec_mulVec, ← pow_succ]
        exact hm
      · have hc : Commute A (A - 1) := (Commute.refl A).sub_right (Commute.one_right A)
        rw [mulVec_mulVec, ← (hc.pow_right n).eq, ← mulVec_mulVec, hn, mulVec_zero]
    clear hm ih
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, sub_mulVec, ha, one_mulVec, zero_sub, mulVec_neg] at hn
      exact ih (neg_eq_zero.mp hn)

def reduce {K : Type*} [Ring K] (x : V → ℤ) : V → K :=
  fun j => (x j : K)

private theorem shift {K : Type*} [CommRing K] (A : Matrix V V ℤ) (x : V → ℤ) (k : ℤ) :
    reduce (K:=K) (A *ᵥ x - k • x) =
      (Int.castRingHom K).mapMatrix A *ᵥ reduce x - (k:K) • reduce x := by
  ext i
  have e := RingHom.map_mulVec (Int.castRingHom K) A x i
  simp only [reduce, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
    Int.cast_mul]
  exact congrArg (fun t : K => t - (k:K) * (x i : K)) e

private theorem shift_component (A : Matrix V V ℤ) (R : Matrix V V ℝ) (θ : V → ℝ)
    (hs : R * (Int.castRingHom ℝ).mapMatrix A = diagonal θ * R)
    (x : V → ℤ) (k : ℤ) (j : V) :
    (R *ᵥ reduce (A *ᵥ x - k • x)) j =
      (θ j - (k:ℝ)) * (R *ᵥ reduce x) j := by
  rw [shift, mulVec_sub, mulVec_smul, mulVec_mulVec, hs, ← mulVec_mulVec,
    Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, sub_mul]

private theorem annihilate (A : Matrix V V ℤ) (L R : Matrix V V ℝ) (θ : V → ℝ)
    (hs : R * (Int.castRingHom ℝ).mapMatrix A = diagonal θ * R) (hl : L * R = 1)
    (c : ZMod 2) (S : Finset V) (x : V → ℤ)
    (hx : ∀ j, (R *ᵥ reduce x) j ≠ 0 → j ∈ S ∧
      ∃ k : ℤ, θ j = (k:ℝ) ∧ (k:ZMod 2) = c) :
    ((Int.castRingHom (ZMod 2)).mapMatrix A - c • (1 : Matrix V V (ZMod 2))) ^ S.card
      *ᵥ reduce x = 0 := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have ho : R *ᵥ reduce x = 0 := by
      ext j
      by_contra hj
      exact Finset.notMem_empty _ (hx j hj).1
    have he : reduce (K:=ℝ) x = 0 := by
      simpa only [mulVec_mulVec, hl, one_mulVec, mulVec_zero] using congrArg (L.mulVec) ho
    have h0 : x = 0 := by
      ext j
      have h := congrFun he j
      simpa [reduce] using h
    simp [h0, reduce, funext_iff]
  | @insert j S hj ih =>
    obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ,
        ((R *ᵥ reduce x) j = 0 ∨ θ j = (k:ℝ)) ∧ (k:ZMod 2) = c := by
      by_cases hz : (R *ᵥ reduce x) j = 0
      · exact ⟨c.val, Or.inl hz, by simp⟩
      · obtain ⟨k, he, he'⟩ := (hx j hz).2
        exact ⟨k, Or.inr he, he'⟩
    let y := A *ᵥ x - k • x
    have hy : ∀ i, (R *ᵥ reduce y) i ≠ 0 → i ∈ S ∧
        ∃ p : ℤ, θ i = (p:ℝ) ∧ (p:ZMod 2) = c := by
      intro i hi
      unfold y at hi
      rw [shift_component A R θ hs] at hi
      obtain ⟨hθ, hxi⟩ := mul_ne_zero_iff.mp hi
      obtain ⟨hiS, hi'⟩ := hx i hxi
      refine ⟨?_, hi'⟩
      rcases Finset.mem_insert.mp hiS with rfl | h
      · exact (hk.elim hxi (sub_ne_zero.mp hθ)).elim
      · exact h
    rw [Finset.card_insert_of_notMem hj, pow_succ, ← mulVec_mulVec,
      sub_mulVec, smul_mulVec, one_mulVec]
    have h := ih y hy
    unfold y at h
    rwa [shift, hk'] at h

/-- A shared, nonzero residue vector rules out splitting the supports by
parity. This argument requires no assumptions on eigenvalue multiplicities. -/
theorem obstruction (A : Matrix V V ℤ) (L R : Matrix V V ℝ) (θ : V → ℝ)
    (hs : R * (Int.castRingHom ℝ).mapMatrix A = diagonal θ * R) (hl : L * R = 1)
    (x y : V → ℤ) (heq : reduce (K:=ZMod 2) x = reduce y)
    (hn : reduce (K:=ZMod 2) x ≠ 0)
    (hx : ∀ j, (R *ᵥ reduce x) j ≠ 0 → ∃ k : ℤ, θ j = (k:ℝ) ∧ (k:ZMod 2) = 0)
    (hy : ∀ j, (R *ᵥ reduce y) j ≠ 0 → ∃ k : ℤ, θ j = (k:ℝ) ∧ (k:ZMod 2) = 1) :
    False := by
  have h0 := annihilate A L R θ hs hl 0 Finset.univ x
    (fun j hj => ⟨Finset.mem_univ _, hx j hj⟩)
  have h1 := annihilate A L R θ hs hl 1 Finset.univ y
    (fun j hj => ⟨Finset.mem_univ _, hy j hj⟩)
  rw [zero_smul, sub_zero] at h0
  rw [one_smul, ← heq] at h1
  exact hn (kernel_disjoint _ _ _ _ h0 h1)

end
end PST.Parity
end

-- PST.Sharp
section
/-!
# Exclusion of transfer at time π

If transfer occurs at time π, all supported eigenvalue differences are
integers. Hence the support itself is integral. The transfer phase is a
sign ε and the vectors eᵤ + ε eᵥ, eᵤ − ε eᵥ have disjoint parity supports,
contradicting their common nonzero reduction modulo 2.
-/
noncomputable section
namespace PST.Spectral

open Matrix
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) {γ : ℂ} (hpst : Speed.walk G u Real.pi = γ • (Pi.single v 1 : V → ℂ))

include hpst in
private theorem phase_sign {a : ℝ} (ha : a ∈ support G u) (hi : ∃ k : ℤ, a = (k:ℝ)) :
    ∃ ε : ℤ, γ = (ε:ℂ) := by
  obtain ⟨k, rfl⟩ := hi
  obtain ⟨r, he⟩ := phase_real G u v hpst _ ha
  have hγ : ‖γ‖ = 1 := by
    have h := Speed.mass_total G u Real.pi
    rw [hpst, Speed.mass_single, if_pos (Finset.mem_univ v)] at h
    nlinarith [norm_nonneg γ]
  have hr : |r| = 1 := by
    have h := congrArg norm he
    rw [phase_norm, norm_mul, hγ, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.symm
  rw [phase_pi] at he
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hr with rfl | rfl <;>
    split_ifs at he <;> simp at he <;>
    first | exact ⟨1, by simpa using he.symm⟩ | exact ⟨-1, by simpa using he.symm⟩ |
      exact ⟨-1, by simpa using congrArg Neg.neg he.symm⟩

private def pair (ε : ℤ) : V → ℤ := Pi.single u 1 + ε • Pi.single v 1

omit [Fintype V] in
private theorem pair_eval {K : Type*} [CommRing K] (ε : ℤ) :
    Parity.reduce (K:=K) (pair u v ε) =
      (Pi.single u 1 : V → K) + (ε:K) • (Pi.single v 1 : V → K) := by
  ext i
  simp only [pair, Parity.reduce, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Pi.single_apply]
  split_ifs <;> simp

private theorem pair_component (ε : ℤ) (j : V) :
    (R G *ᵥ Parity.reduce (pair u v ε)) j = R G j u + (ε:ℝ) * R G j v := by
  rw [pair_eval, mulVec_add, mulVec_smul, mulVec_single_one, mulVec_single_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl

include hpst in
theorem noPi (huv : u ≠ v) {θ₀ : ℝ} (h0 : θ₀ ∈ support G u)
    (hgap : ∀ θ ∈ support G u, ∃ k : ℤ, θ - θ₀ = (k : ℝ)) : False := by
  have hi := integral_support G u h0 hgap
  obtain ⟨ε, hε⟩ := phase_sign G u v hpst h0 (hi _ h0)
  have hs : R G * (Int.castRingHom ℝ).mapMatrix (G.adjMatrix ℤ) = diagonal (θ G) * R G := by
    rw [RingHom.mapMatrix_apply, map_adj, spectral G, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, RU, Matrix.one_mul]
  have hv (j : V) : (ε:ℂ) * (R G j v : ℂ) = phase Real.pi (θ G j) * (R G j u : ℂ) := by
    have h := walk_component G u j Real.pi
    rw [hpst, hε, mulVec_smul, mulVec_single_one, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hz (j : V) (hj : R G j u = 0) : (ε:ℝ) * R G j v = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, hv, hj]
    simp
  refine Parity.obstruction (G.adjMatrix ℤ) (U G) (R G) (θ G) hs (UR G)
    (pair u v ε) (pair u v (-ε)) ?_ ?_ ?_ ?_
  · rw [pair_eval (K:=ZMod 2), pair_eval (K:=ZMod 2), Int.cast_neg]
    have h : ∀ x : ZMod 2, -x = x := by decide
    rw [h]
  · intro h
    rw [pair_eval (K:=ZMod 2)] at h
    have h' := congrFun h u
    simp [Pi.single_eq_of_ne huv] at h'
  · intro j hj
    rw [pair_component] at hj
    have hn : R G j u ≠ 0 := fun h => hj (by rw [hz j h, h, add_zero])
    obtain ⟨k, hk⟩ := hi _ ((mem_support G u _).mpr ⟨j, hn, rfl⟩)
    refine ⟨k, hk, ?_⟩
    by_contra h
    apply hj
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, hv,
      hk, phase_pi, if_neg h]
    ring_nf
    simp
  · intro j hj
    rw [pair_component, Int.cast_neg, neg_mul] at hj
    have hn : R G j u ≠ 0 := fun h => hj (by rw [hz j h, h, neg_zero, add_zero])
    obtain ⟨k, hk⟩ := hi _ ((mem_support G u _).mpr ⟨j, hn, rfl⟩)
    refine ⟨k, hk, ?_⟩
    by_contra h
    have hk0 : (k:ZMod 2) = 0 := (show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide) _ h
    apply hj
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_intCast, hv,
      hk, phase_pi, if_pos hk0]
    simp

end PST.Spectral
end
end

-- PST.Strong
section
/-!
# Universal diameter-versus-size estimates for perfect state transfer

The parity obstruction eliminates the exceptional compressed time π.
Combining this fact with the cut speed bound gives the two constants in
Theorem 1.1 of the quadratic manuscript.
-/
namespace PST.Spectral

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) {τ : ℝ} {γ : ℂ} (hγ : ‖γ‖ = 1)
    (hp : Speed.walk G u τ = γ • (Pi.single v 1 : V → ℂ))

include hp in
/-- Transfer forces reachability, so the distance in the estimates is a genuine
shortest-path distance, even when the ambient graph is disconnected. -/
theorem reachable : G.Reachable u v := by
  classical
  let S : Finset V := Finset.univ.filter (G.Reachable u)
  have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hder (s : ℝ) : HasDerivAt (fun b => Speed.mass S (Speed.walk G u b)) 0 s := by
    have h := HasDerivAt.fun_sum (u := S) fun (x : V) _ => Speed.coordinate_deriv G u s x
    have he : (∑ x ∈ S, ∑ y, Speed.current G (Speed.walk G u s) x y) = 0 := by
      refine Eq.trans ?_ (Speed.internal_zero G (Speed.walk G u s) S)
      refine Finset.sum_congr rfl ?_
      intro x hx
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro y _ hy
      have ha : ¬G.Adj x y := fun a => hy (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hx).2).trans a.reachable⟩)
      simp [Speed.current, ha]
    rw [he] at h
    exact h
  have hm := is_const_of_deriv_eq_zero (f := fun b => Speed.mass S (Speed.walk G u b))
    (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) 0 τ
  have h0 : Speed.mass S (Speed.walk G u 0) = 1 := by
    rw [Speed.walk_zero]
    simpa [hu] using Speed.mass_single S u 1
  by_contra hn
  have hv : v ∉ S := fun hv => hn (Finset.mem_filter.mp hv).2
  rw [h0, hp, Speed.mass_single, if_neg hv] at hm
  exact one_ne_zero hm

include hγ hp

/-- Every nontrivial transfer admits a transfer time no larger than π/√2. -/
theorem short_time_sharp (ht : 0 < τ) (hne : u ≠ v) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi / Real.sqrt 2 ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
      Speed.walk G u t = c • (Pi.single v 1 : V → ℂ) := by
  obtain ⟨a, ha⟩ := support_nonempty G u
  have hrat := moment_rational (weight G u) (weight_pos G u) (support_moment G u)
  have lift (t : ℝ) (he : ∀ x ∈ support G u, ∃ k : ℤ,
      (τ - t) * (x - a) = 2 * Real.pi * (k : ℝ)) :
      Speed.walk G u t = ((phase t a / phase τ a) * γ) • (Pi.single v 1 : V → ℂ) := by
    have hrel (x : ℝ) (hx : x ∈ support G u) :
        phase t x = phase t a / phase τ a * phase τ x := by
      obtain ⟨m,hm⟩ := he x hx
      exact phase_shift τ t x a m hm
    rw [walk_proportional G u t τ _ hrel, hp, smul_smul]
  obtain ⟨t, ht', hle, he⟩ := compressTimeStrong ht ha (support_integral G u) hrat
    (phase_integer G u v hp a ha) (phase_odd G u v hp hne a ha)
    (fun hgap he => noPi G u v (lift Real.pi he) hne ha hgap)
  exact ⟨t, ht', hle, _, by simp [phase_norm, hγ], lift t he⟩

/-- The two time-independent estimates for every finite simple graph. -/
theorem bounds_sharp (ht : 0 < τ) :
    (G.dist u v : ℝ)^2 / (Real.sqrt 2 * Real.pi) ≤ Fintype.card V ∧
    (G.dist u v : ℝ)^3 / (2 * Real.pi^2) ≤ G.edgeFinset.card := by
  by_cases heq : u = v
  · subst v
    simp [SimpleGraph.dist_self]
  obtain ⟨t, ht', hle, c, hc, hp'⟩ := short_time_sharp G u v hγ hp ht heq
  obtain ⟨hn, hm⟩ := Speed.bounds G u v hc hp' ht'
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₁ : 2 * t ≤ Real.sqrt 2 * Real.pi := by
    apply (mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 by norm_num)).trans
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [mul_right_comm (Real.sqrt 2), ← sq, hs]
  have h₂ : 4 * t^2 ≤ 2 * Real.pi^2 := by
    have hsq := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [mul_pow, mul_pow, hs] at hsq
    norm_num at hsq
    exact hsq
  exact ⟨(div_le_div_of_nonneg_left (by positivity) (by positivity) h₁).trans hn,
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h₂).trans hm⟩

end PST.Spectral
end

-- Paper
section
/-!
# The statements of the quadratic manuscript in matrix notation

Run: lake build Paper; then inspect the main declarations in Audit.lean.
The definitions below use mathlib directly. The proofs, but not the
statements of the main theorems, refer to the PST project.
-/
open Matrix Finset Asymptotics Filter Topology
noncomputable section
namespace Paper



variable {V : Type*} [Fintype V]













variable {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {d t : ℕ}











/-- Theorem 1.1, lower half. No connectedness, quotient or special time assumed. -/
theorem thm11_lower [DecidableEq V] {τ : ℝ} {γ : ℂ}
    (ht : 0 < τ) (hc : ‖γ‖ = 1)
    (hp : (NormedSpace.exp (((-Complex.I) * (τ : ℂ)) • G.adjMatrix ℂ)).mulVec
      (Pi.single u 1) = γ • (Pi.single v 1 : V → ℂ)) :
    G.Reachable u v ∧
    (G.dist u v : ℝ)^2 / (Real.sqrt 2 * Real.pi) ≤ Fintype.card V ∧
    (G.dist u v : ℝ)^3 / (2 * Real.pi^2) ≤ G.edgeFinset.card :=
  ⟨PST.Spectral.reachable G u v hp, PST.Spectral.bounds_sharp G u v hc hp ht⟩

















end Paper
end
end

open Matrix Finset Asymptotics Filter Topology
open QuadraticPST
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
theorem solution [DecidableEq V] {τ : ℝ} {γ : ℂ}
    (ht : 0 < τ) (hc : ‖γ‖ = 1)
    (hp : (NormedSpace.exp (((-Complex.I) * (τ : ℂ)) • G.adjMatrix ℂ)).mulVec
      (Pi.single u 1) = γ • (Pi.single v 1 : V → ℂ)) :
    G.Reachable u v ∧
    (G.dist u v : ℝ)^2 / (Real.sqrt 2 * Real.pi) ≤ Fintype.card V ∧
    (G.dist u v : ℝ)^3 / (2 * Real.pi^2) ≤ G.edgeFinset.card := Paper.thm11_lower ht hc hp
