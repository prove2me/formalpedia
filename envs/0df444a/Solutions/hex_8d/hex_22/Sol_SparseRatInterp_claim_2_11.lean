-- Prove2me | solution 1 for SparseRatInterp.claim_2_11
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T17:35:24.493554+00:00
-- url     : https://prove2.me/submissions/d11e3c55-1511-43cf-a1e5-05405f67aa7d

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes

open SparseLowFactors.BoundedDeg

namespace C211Work
open Polynomial

variable {R : Type*} [CommRing R]

theorem coeff_comp_CX (p : R[X]) (a : R) (j : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff j = a ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial k b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

theorem coeff_revNormalize (f : R[X]) (j : ℕ) :
    (revNormalize f).coeff j =
      if j = 0 then 1 else f.coeff j * f.coeff 0 ^ (j - 1) := by
  unfold revNormalize
  rw [coeff_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rcases j with _ | j
  · simp
  · rw [Finset.sum_eq_single j]
    · simp only [if_true, coeff_one, Nat.add_one_ne_zero, if_false, zero_add, Nat.add_sub_cancel]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hj
      simp only [Finset.mem_range, not_lt] at hj
      simp only [if_true]
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem C_mul_revNormalize (f : R[X]) :
    Polynomial.C (f.coeff 0) * revNormalize f =
      f.comp (Polynomial.C (f.coeff 0) * Polynomial.X) := by
  ext j
  rw [coeff_C_mul, coeff_revNormalize, coeff_comp_CX]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]; ring


/-- `g ∣ f` with `f(0) ≠ 0`: the scaled substitution of `g` is divisible by `g(0)`. -/
theorem exists_tilde {f g : R[X]} (hg : g ∣ f) :
    ∃ gt : R[X], Polynomial.C (g.coeff 0) * gt =
      g.comp (Polynomial.C (f.coeff 0) * Polynomial.X) := by
  obtain ⟨k, rfl⟩ := hg
  have hd : Polynomial.C (g.coeff 0) ∣ g.comp (Polynomial.C ((g * k).coeff 0) * Polynomial.X) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_comp_CX, Polynomial.mul_coeff_zero]
    rcases i with _ | i
    · simp
    · exact Dvd.dvd.mul_right (dvd_pow (dvd_mul_right _ _) (Nat.succ_ne_zero i)) _
  obtain ⟨gt, hgt⟩ := hd
  exact ⟨gt, hgt.symm⟩

variable [IsDomain R]

theorem tilde_coeff_zero {c : R} {g gt : R[X]} (hg0 : g.coeff 0 ≠ 0)
    (h : Polynomial.C (g.coeff 0) * gt = g.comp (Polynomial.C c * Polynomial.X)) :
    gt.coeff 0 = 1 := by
  have := congrArg (fun p => p.coeff 0) h
  simp only [Polynomial.coeff_C_mul, coeff_comp_CX, pow_zero, one_mul] at this
  exact mul_left_cancel₀ hg0 (this.trans (mul_one _).symm)

theorem tilde_dvd {f g gt : R[X]} (hf0 : f.coeff 0 ≠ 0) (hg : g ∣ f)
    (h : Polynomial.C (g.coeff 0) * gt = g.comp (Polynomial.C (f.coeff 0) * Polynomial.X)) :
    gt ∣ revNormalize f := by
  obtain ⟨k, hk⟩ := hg
  have hk' : k ∣ f := ⟨g, by rw [hk, mul_comm]⟩
  obtain ⟨kt, hkt⟩ := exists_tilde hk'
  refine ⟨kt, ?_⟩
  have hc : f.coeff 0 = g.coeff 0 * k.coeff 0 := by rw [hk, Polynomial.mul_coeff_zero]
  have hC : Polynomial.C (f.coeff 0) ≠ 0 := Polynomial.C_ne_zero.mpr hf0
  apply mul_left_cancel₀ hC
  have e : f.comp (Polynomial.C (f.coeff 0) * Polynomial.X) =
      g.comp (Polynomial.C (f.coeff 0) * Polynomial.X) *
        k.comp (Polynomial.C (f.coeff 0) * Polynomial.X) := by
    rw [← Polynomial.mul_comp, ← hk]
  rw [C_mul_revNormalize, e, ← h, ← hkt, hc, Polynomial.C_mul]
  ring


theorem tilde_irreducible [IsGCDMonoid R] {c : R} (hc : c ≠ 0) {h ht : R[X]}
    (hirr : Irreducible h) (hdeg : 0 < h.natDegree) (h0 : h.coeff 0 ≠ 0)
    (e : Polynomial.C (h.coeff 0) * ht = h.comp (Polynomial.C c * Polynomial.X)) :
    Irreducible ht := by
  have hprim : ht.IsPrimitive := by
    intro r hr
    have hr0 := (Polynomial.C_dvd_iff_dvd_coeff r ht).1 hr 0
    rw [tilde_coeff_zero h0 e] at hr0
    exact isUnit_of_dvd_one hr0
  rw [hprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing R)]
  set φ := algebraMap R (FractionRing R)
  have hinj : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have hmap : Polynomial.C (φ (h.coeff 0)) * ht.map φ =
      (h.map φ).comp (Polynomial.C (φ c) * Polynomial.X) := by
    have := congrArg (Polynomial.map φ) e
    simpa [Polynomial.map_mul, Polynomial.map_comp] using this
  have hI : Irreducible (h.map φ) :=
    ((hirr.isPrimitive hdeg.ne').irreducible_iff_irreducible_map_fraction_map).1 hirr
  have ha : φ c ≠ 0 := fun h' => hc (hinj (h'.trans (map_zero φ).symm))
  let _ : Invertible (φ c) := invertibleOfNonzero ha
  have hcomp : Irreducible ((h.map φ).comp (Polynomial.C (φ c) * Polynomial.X)) := by
    have := (MulEquiv.irreducible_iff (Polynomial.algEquivCMulXAddC (φ c) 0)).2 hI
    simpa [Polynomial.algEquivCMulXAddC_apply, Polynomial.comp_eq_aeval] using this
  have hu : IsUnit (Polynomial.C (φ (h.coeff 0))) := by
    refine Polynomial.isUnit_C.2 (Ne.isUnit ?_)
    exact fun h' => h0 (hinj (h'.trans (map_zero φ).symm))
  rw [← hmap] at hcomp
  exact (irreducible_isUnit_mul hu).1 hcomp

end C211Work

open MvPolynomial SparseLowFactors.BoundedDeg

theorem solution {F : Type} [Field F] (n : ℕ)
    (f : Polynomial (MvPolynomial (Fin n) F)) (hf0 : f.coeff 0 ≠ 0)
    (N : ℕ) (h : Fin N → Polynomial (MvPolynomial (Fin n) F))
    (hirr : ∀ i, Irreducible (h i)) (hprod : f = ∏ i, h i) :
    Polynomial.C (f.coeff 0) * revNormalize f =
        f.comp (Polynomial.C (f.coeff 0) * Polynomial.X) ∧
    (∃ ht : Fin N → Polynomial (MvPolynomial (Fin n) F),
      (∀ i, Polynomial.C ((h i).coeff 0) * ht i =
          (h i).comp (Polynomial.C (f.coeff 0) * Polynomial.X)) ∧
      revNormalize f = ∏ i, ht i ∧
      (∀ i, 0 < (h i).natDegree → Irreducible (ht i)) ∧
      (∀ i, (h i).natDegree = 0 → ht i = 1)) ∧
    ∀ g : Polynomial (MvPolynomial (Fin n) F), g ∣ f →
      ∃ gt : Polynomial (MvPolynomial (Fin n) F),
        Polynomial.C (g.coeff 0) * gt = g.comp (Polynomial.C (f.coeff 0) * Polynomial.X) ∧
        gt ∣ revNormalize f := by
  refine ⟨C211Work.C_mul_revNormalize f, ?_, fun g hg => ?_⟩
  swap
  · obtain ⟨gt, hgt⟩ := C211Work.exists_tilde hg
    exact ⟨gt, hgt, C211Work.tilde_dvd hf0 hg hgt⟩
  have hdvd : ∀ i, h i ∣ f := fun i => hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose ht hht using fun i => C211Work.exists_tilde (hdvd i)
  have e0 : f.coeff 0 = ∏ i, (h i).coeff 0 := by rw [hprod, Polynomial.coeff_zero_prod]
  have h0 : ∀ i, (h i).coeff 0 ≠ 0 := by
    rw [e0] at hf0
    exact fun i => (Finset.prod_ne_zero_iff.1 hf0) i (Finset.mem_univ i)
  refine ⟨ht, hht, ?_, fun i hi => C211Work.tilde_irreducible hf0 (hirr i) hi (h0 i) (hht i),
    fun i hi => ?_⟩
  · apply mul_left_cancel₀ (Polynomial.C_ne_zero.2 hf0)
    calc Polynomial.C (f.coeff 0) * revNormalize f
        = f.comp (Polynomial.C (f.coeff 0) * Polynomial.X) := C211Work.C_mul_revNormalize f
      _ = ∏ i, (h i).comp (Polynomial.C (f.coeff 0) * Polynomial.X) := by
          rw [← Polynomial.prod_comp, ← hprod]
      _ = ∏ i, Polynomial.C ((h i).coeff 0) * ht i :=
          Finset.prod_congr rfl fun i _ => (hht i).symm
      _ = Polynomial.C (f.coeff 0) * ∏ i, ht i := by
          rw [Finset.prod_mul_distrib, ← map_prod, e0]
  · apply mul_left_cancel₀ (Polynomial.C_ne_zero.2 (h0 i))
    rw [hht i, mul_one]
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hi]
    rw [Polynomial.C_comp]
