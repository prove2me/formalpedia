-- Prove2me | solution 1 for SparseLowFactors.BoundedDeg.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:13:59.814182+00:00
-- url     : https://prove2.me/submissions/93d6bf93-5a43-4f2f-9092-373202dde1a9

import Mathlib
import Definitions.hex_07.hex_68.Def_SparseLowFactors_BoundedDeg_Sylvester
import Definitions.hex_c6.hex_53.Def_SparseLowFactors_BoundedDeg_PowerSeriesRoots

open Polynomial

open SparseLowFactors.BoundedDeg

namespace P2M_aea74045

section Syl
variable {K : Type*} [Field K]

lemma syl_col_left (f g : K[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (i j : Fin (m + n))
    (hj : (j : ℕ) < n) :
    syl f g m n i j = (X ^ (n - 1 - (j : ℕ)) * f).coeff (m + n - 1 - (i : ℕ)) := by
  have hi := i.isLt
  simp only [syl, Matrix.of_apply, if_pos hj, coeff_X_pow_mul']
  by_cases h1 : (j : ℕ) ≤ i ∧ (i : ℕ) ≤ j + m
  · rw [if_pos h1, if_pos (by omega)]
    congr 1
    omega
  · rw [if_neg h1]
    by_cases h2 : n - 1 - (j : ℕ) ≤ m + n - 1 - i
    · rw [if_pos h2]
      symm
      apply coeff_eq_zero_of_natDegree_lt
      omega
    · rw [if_neg h2]

lemma syl_col_right (f g : K[X]) (m n : ℕ) (hg : g.natDegree ≤ n) (i j : Fin (m + n))
    (hj : n ≤ (j : ℕ)) :
    syl f g m n i j = (X ^ (m - 1 - ((j : ℕ) - n)) * g).coeff (m + n - 1 - (i : ℕ)) := by
  have hi := i.isLt
  have hj' := j.isLt
  simp only [syl, Matrix.of_apply, if_neg (show ¬ ((j : ℕ) < n) by omega), coeff_X_pow_mul']
  by_cases h1 : (j : ℕ) - n ≤ i ∧ (i : ℕ) ≤ (j - n) + n
  · rw [if_pos h1, if_pos (by omega)]
    congr 1
    omega
  · rw [if_neg h1]
    by_cases h2 : m - 1 - ((j : ℕ) - n) ≤ m + n - 1 - i
    · rw [if_pos h2]
      symm
      apply coeff_eq_zero_of_natDegree_lt
      omega
    · rw [if_neg h2]

lemma sum_reflect_eval (N : ℕ) (Q : K[X]) (hQ : Q.natDegree < N) (β : K) :
    ∑ i : Fin N, β ^ (N - 1 - (i : ℕ)) * Q.coeff (N - 1 - (i : ℕ)) = Q.eval β := by
  rw [Fin.sum_univ_eq_sum_range (fun i => β ^ (N - 1 - i) * Q.coeff (N - 1 - i)) N,
    Finset.sum_range_reflect (fun i => β ^ i * Q.coeff i) N, eval_eq_sum_range' hQ]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma det_syl_eq_zero (f g : K[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hmn : 0 < m + n) (β : K) (hfβ : f.eval β = 0) (hgβ : g.eval β = 0) :
    (syl f g m n).det = 0 := by
  classical
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i => β ^ (m + n - 1 - (i : ℕ)), ?_, ?_⟩
  · intro hv
    have := congrFun hv ⟨m + n - 1, by omega⟩
    simp at this
  · funext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    by_cases hj : (j : ℕ) < n
    · simp only [syl_col_left f g m n hf _ j hj]
      rw [sum_reflect_eval (m + n) _ _ β]
      · simp [hfβ]
      · calc (X ^ (n - 1 - (j : ℕ)) * f).natDegree ≤ (n - 1 - (j : ℕ)) + f.natDegree := by
              refine (natDegree_mul_le).trans ?_
              gcongr
              exact natDegree_X_pow_le _
          _ < m + n := by omega
    · simp only [syl_col_right f g m n hg _ j (by omega)]
      rw [sum_reflect_eval (m + n) _ _ β]
      · simp [hgβ]
      · have hj' := j.isLt
        calc (X ^ (m - 1 - ((j : ℕ) - n)) * g).natDegree ≤ (m - 1 - ((j : ℕ) - n)) + g.natDegree := by
              refine (natDegree_mul_le).trans ?_
              gcongr
              exact natDegree_X_pow_le _
          _ < m + n := by omega

end Syl

lemma syl_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f g : A[X]) (m n : ℕ) :
    (syl f g m n).map φ = syl (f.map φ) (g.map φ) m n := by
  ext i j
  simp only [Matrix.map_apply, syl, Matrix.of_apply]
  split_ifs <;> simp [coeff_map]


section HR
variable {F : Type} [Field F] {n : ℕ} {L : Type} [Field L] [Algebra F L]

/-- `f(0, Y)` mapped to `L`. -/
noncomputable def red (L : Type) [Field L] [Algebra F L] (p : Polynomial (MvPolynomial (Fin n) F)) :
    Polynomial L :=
  (atZero p).map (algebraMap F L)

/-- The evaluation `F[X] → L`, `a ↦ a(0)`. -/
noncomputable def θ (L : Type) [Field L] [Algebra F L] : MvPolynomial (Fin n) F →+* L :=
  (algebraMap F L).comp (MvPolynomial.eval 0)

lemma map_θ (p : Polynomial (MvPolynomial (Fin n) F)) : p.map (θ L) = red L p := by
  rw [red, atZero, Polynomial.map_map, θ, MvPolynomial.eval_zero]

lemma natDegree_red_le (p : Polynomial (MvPolynomial (Fin n) F)) :
    (red L p).natDegree ≤ p.natDegree := by
  rw [← map_θ]
  exact natDegree_map_le

lemma res_common_root (h₁ h₂ : Polynomial (MvPolynomial (Fin n) F))
    (hm : 0 < h₁.natDegree + h₂.natDegree) (β : L)
    (h1β : (red L h₁).eval β = 0) (h2β : (red L h₂).eval β = 0) :
    MvPolynomial.eval 0 (res h₁ h₂) = 0 := by
  have key : θ L (res h₁ h₂) = 0 := by
    rw [res, sylv, RingHom.map_det, RingHom.mapMatrix_apply, syl_map, map_θ, map_θ]
    exact det_syl_eq_zero _ _ _ _ (natDegree_red_le _) (natDegree_red_le _) hm β h1β h2β
  have : algebraMap F L (MvPolynomial.eval 0 (res h₁ h₂)) = 0 := key
  exact (map_eq_zero_iff _ (algebraMap F L).injective).1 this

lemma disc_root (h : Polynomial (MvPolynomial (Fin n) F)) (hm : 0 < h.natDegree) (β : L)
    (hβ : (red L h).eval β = 0) (hβ' : (derivative (red L h)).eval β = 0) :
    MvPolynomial.eval 0 (disc h) = 0 := by
  have key : θ L (disc h) = 0 := by
    rw [disc, sylDeriv, RingHom.map_det, RingHom.mapMatrix_apply, syl_map, map_θ,
      ← Polynomial.derivative_map, map_θ]
    refine det_syl_eq_zero _ _ _ _ (natDegree_red_le _) ?_ (by omega) β hβ hβ'
    refine (natDegree_derivative_le _).trans ?_
    have := natDegree_red_le (L := L) h
    omega
  have : algebraMap F L (MvPolynomial.eval 0 (disc h)) = 0 := key
  exact (map_eq_zero_iff _ (algebraMap F L).injective).1 this

end HR

section PS
variable {F : Type} [Field F] {n : ℕ} {L : Type} [Field L] [Algebra F L]

/-- `F[X][T] → L[X][T]`, composed with `scaleT`. -/
noncomputable def chiT (L : Type) [Field L] [Algebra F L] :
    MvPolynomial (Fin n) F →+* Polynomial (MvPolynomial (Fin n) L) :=
  (Polynomial.mapRingHom (MvPolynomial.map (algebraMap F L))).comp scaleT

/-- `F[X] → L[X][[T]]`, `a ↦ a(TX)`. -/
noncomputable def psiS (L : Type) [Field L] [Algebra F L] :
    MvPolynomial (Fin n) F →+* PowerSeries (MvPolynomial (Fin n) L) :=
  (Polynomial.coeToPowerSeries.ringHom).comp (chiT L)

lemma bigF_map (p : Polynomial (MvPolynomial (Fin n) F)) :
    (bigF p).map ((Polynomial.coeToPowerSeries.ringHom).comp
      (Polynomial.mapRingHom (MvPolynomial.map (algebraMap F L)))) = p.map (psiS L) := by
  rw [bigF, Polynomial.map_map]
  rfl

lemma constantCoeff_psiS (a : MvPolynomial (Fin n) F) :
    PowerSeries.constantCoeff (psiS L a) =
      MvPolynomial.C (algebraMap F L (MvPolynomial.constantCoeff a)) := by
  have : (PowerSeries.constantCoeff).comp (psiS (n := n) L) =
      (MvPolynomial.C).comp ((algebraMap F L).comp MvPolynomial.constantCoeff) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [psiS, chiT, scaleT]
    · intro i
      simp [psiS, chiT, scaleT]
  exact congrArg (fun φ => φ a) this

lemma eval1_chiT : (Polynomial.evalRingHom 1).comp (chiT (n := n) L) =
    MvPolynomial.map (algebraMap F L) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [chiT, scaleT]
  · intro i
    simp [chiT, scaleT]

lemma map_psiS_constantCoeff (p : Polynomial (MvPolynomial (Fin n) F)) :
    (p.map (psiS L)).map PowerSeries.constantCoeff = (red L p).map MvPolynomial.C := by
  rw [Polynomial.map_map, red, atZero, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun a => ?_
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [constantCoeff_psiS]

lemma constantCoeff_eval (p : Polynomial (MvPolynomial (Fin n) F))
    (Φ : PowerSeries (MvPolynomial (Fin n) L)) (β : L)
    (hΦ : PowerSeries.constantCoeff Φ = MvPolynomial.C β) :
    PowerSeries.constantCoeff ((p.map (psiS L)).eval Φ) = MvPolynomial.C ((red L p).eval β) := by
  rw [← Polynomial.eval_map_apply, map_psiS_constantCoeff, hΦ, Polynomial.eval_map_apply]

end PS


section Hensel
variable {F : Type} [Field F] {n : ℕ} {L : Type} [Field L] [Algebra F L]

lemma mem_span_X_iff (x : PowerSeries (MvPolynomial (Fin n) L)) :
    x ∈ Ideal.span {PowerSeries.X} ↔ PowerSeries.constantCoeff x = 0 := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

lemma red_derivative (h : Polynomial (MvPolynomial (Fin n) F)) :
    red L (derivative h) = derivative (red L h) := by
  rw [red, red, atZero, atZero, Polynomial.derivative_map, Polynomial.derivative_map]

lemma hensel_exists (h : Polynomial (MvPolynomial (Fin n) F)) (hm : h.Monic) (β : L)
    (hβ : (red L h).eval β = 0) (hβ' : (derivative (red L h)).eval β ≠ 0) :
    ∃ Φ : PowerSeries (MvPolynomial (Fin n) L), (h.map (psiS L)).IsRoot Φ ∧
      PowerSeries.constantCoeff Φ = MvPolynomial.C β := by
  set a₀ : PowerSeries (MvPolynomial (Fin n) L) := PowerSeries.C (MvPolynomial.C β) with ha₀
  have hc₀ : PowerSeries.constantCoeff a₀ = MvPolynomial.C β := by simp [ha₀]
  have hev : (h.map (psiS L)).eval a₀ ∈ Ideal.span {PowerSeries.X} := by
    rw [mem_span_X_iff, constantCoeff_eval h a₀ β hc₀, hβ, map_zero]
  set c := (derivative (red L h)).eval β with hc
  have hx : PowerSeries.constantCoeff ((derivative (h.map (psiS L))).eval a₀) =
      MvPolynomial.C c := by
    rw [Polynomial.derivative_map, constantCoeff_eval (derivative h) a₀ β hc₀, red_derivative]
  have hu : IsUnit (PowerSeries.C (MvPolynomial.C c) : PowerSeries (MvPolynomial (Fin n) L)) :=
    ((isUnit_iff_ne_zero.2 hβ').map MvPolynomial.C).map PowerSeries.C
  have heq : Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      ((derivative (h.map (psiS L))).eval a₀) =
      Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) (PowerSeries.C (MvPolynomial.C c)) := by
    rw [Ideal.Quotient.eq, mem_span_X_iff, map_sub, hx]
    simp
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      ((derivative (h.map (psiS L))).eval a₀)) := by
    rw [heq]
    exact hu.map _
  obtain ⟨a, ha, hsub⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (h.map (psiS L)) (hm.map _) a₀ hev hunit
  refine ⟨a, ha, ?_⟩
  rw [mem_span_X_iff, map_sub, sub_eq_zero] at hsub
  rw [hsub, hc₀]

lemma root_unique (f : Polynomial (PowerSeries (MvPolynomial (Fin n) L)))
    (Φ₁ Φ₂ : PowerSeries (MvPolynomial (Fin n) L))
    (h1 : f.eval Φ₁ = 0) (h2 : f.eval Φ₂ = 0)
    (hc : PowerSeries.constantCoeff Φ₁ = PowerSeries.constantCoeff Φ₂)
    (hd : PowerSeries.constantCoeff ((derivative f).eval Φ₁) ≠ 0) : Φ₁ = Φ₂ := by
  obtain ⟨c, hc'⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f Φ₁ (Φ₂ - Φ₁)
  rw [show Φ₁ + (Φ₂ - Φ₁) = Φ₂ by ring, h1, h2, add_zero] at hc'
  have hfac : (Φ₂ - Φ₁) * (c * (Φ₂ - Φ₁) + (derivative f).eval Φ₁) = 0 := by
    rw [← hc']; ring
  rcases mul_eq_zero.1 hfac with h | h
  · exact (sub_eq_zero.1 h).symm
  · exfalso
    apply hd
    have := congrArg PowerSeries.constantCoeff h
    rw [map_add, map_mul, map_sub, hc, sub_self, mul_zero, zero_add, map_zero] at this
    exact this

end Hensel

section Factor

lemma exists_monic_irreducible_factor {A : Type*} [CommRing A] [IsDomain A] [WfDvdMonoid A[X]]
    (q : A[X]) (hq : q.Monic) (hd : 0 < q.natDegree) :
    ∃ h r : A[X], h.Monic ∧ Irreducible h ∧ r.Monic ∧ q = h * r := by
  have hnu : ¬ IsUnit q := by
    rw [hq.isUnit_iff]; rintro rfl; simp at hd
  obtain ⟨i, hi, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq.ne_zero
  obtain ⟨r0, hr0⟩ := hdvd
  have hlc : i.leadingCoeff * r0.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hr0, hq.leadingCoeff]
  obtain ⟨u, hu'⟩ := IsUnit.of_mul_eq_one _ hlc
  have hr0lc : r0.leadingCoeff = (↑u⁻¹ : A) := by
    rw [← hu'] at hlc
    calc r0.leadingCoeff = (↑u⁻¹ : A) * (↑u * r0.leadingCoeff) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑u⁻¹ : A) := by rw [hlc, mul_one]
  refine ⟨i * C (↑u⁻¹ : A), r0 * C (u : A), ?_, ?_, ?_, ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hu', Units.mul_inv]
  · exact (irreducible_mul_isUnit (isUnit_C.2 u⁻¹.isUnit)).2 hi
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hr0lc, Units.inv_mul]
  · rw [mul_mul_mul_comm, ← C_mul, Units.inv_mul, C_1, mul_one, hr0]

end Factor

section Main
variable {F : Type} [Field F] {n : ℕ} {L : Type} [Field L] [Algebra F L]

lemma red_mul (p q : Polynomial (MvPolynomial (Fin n) F)) :
    red L (p * q) = red L p * red L q := by
  simp [red, atZero, Polynomial.map_mul]

lemma red_monic (p : Polynomial (MvPolynomial (Fin n) F)) (hp : p.Monic) : (red L p).Monic := by
  rw [← map_θ]; exact hp.map _

lemma red_natDegree (p : Polynomial (MvPolynomial (Fin n) F)) (hp : p.Monic) :
    (red L p).natDegree = p.natDegree := by
  rw [← map_θ]; exact hp.natDegree_map _

lemma red_card_roots (P : Polynomial (MvPolynomial (Fin n) F)) (hP : P.Monic)
    (hsplit : ((atZero P).map (algebraMap F L)).roots.card = P.natDegree)
    (q : Polynomial (MvPolynomial (Fin n) F)) (hq : q ∣ P) :
    (red L q).roots.card = (red L q).natDegree := by
  obtain ⟨k, rfl⟩ := hq
  have hsplit' : (red L (q * k)).roots.card = (red L (q * k)).natDegree := by
    rw [red_natDegree _ hP]; exact hsplit
  have hne : red L q * red L k ≠ 0 := by
    rw [← red_mul]; exact (red_monic _ hP).ne_zero
  rw [red_mul, roots_mul hne, Multiset.card_add, natDegree_mul (left_ne_zero_of_mul hne)
    (right_ne_zero_of_mul hne)] at hsplit'
  have h1 := card_roots' (red L q)
  have h2 := card_roots' (red L k)
  omega

lemma factor_root (q : Polynomial (MvPolynomial (Fin n) F)) (hqm : q.Monic)
    (Ψ : PowerSeries (MvPolynomial (Fin n) L)) (hq : (q.map (psiS L)).eval Ψ = 0) :
    ∃ h, h.Monic ∧ Irreducible h ∧ h ∣ q ∧ (h.map (psiS L)).eval Ψ = 0 := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    have hpos : 0 < q.natDegree := by
      by_contra h0
      have : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqm (by omega)
      subst this
      simp at hq
    obtain ⟨h, r, hm, hirr, hrm, rfl⟩ := exists_monic_irreducible_factor q hqm hpos
    rw [Polynomial.map_mul, eval_mul] at hq
    rcases mul_eq_zero.1 hq with h1 | h1
    · exact ⟨h, hm, hirr, dvd_mul_right _ _, h1⟩
    · have hhpos : 0 < h.natDegree := (hm.natDegree_pos).2 hirr.ne_one
      have hdeg : r.natDegree < d := by
        rw [← hd, hm.natDegree_mul hrm]
        omega
      obtain ⟨h', hm', hirr', hdvd', hroot'⟩ := ih r.natDegree hdeg r hrm h1 rfl
      exact ⟨h', hm', hirr', dvd_mul_of_dvd_right hdvd' _, hroot'⟩

lemma psRoot_spec (P : Polynomial (MvPolynomial (Fin n) F)) (hP : P.Monic)
    (hHR : HenselReady P (MvPolynomial.eval 0))
    (h : Polynomial (MvPolynomial (Fin n) F)) (hm : h.Monic) (hirr : Irreducible h)
    (hdvd : h ∣ P) (β : L) (hβ : (red L h).eval β = 0) :
    (h.map (psiS L)).eval (psRootT (bigF P) L β) = 0 ∧
      PowerSeries.constantCoeff (psRootT (bigF P) L β) = MvPolynomial.C β := by
  have hpos : 0 < h.natDegree := (hm.natDegree_pos).2 hirr.ne_one
  have hβ' : (derivative (red L h)).eval β ≠ 0 := fun h0 =>
    hHR.2 h hm hirr hdvd (disc_root h hpos β hβ h0)
  obtain ⟨Φ, hΦ, hcΦ⟩ := hensel_exists h hm β hβ hβ'
  have hex : ∃ Φ : PowerSeries (MvPolynomial (Fin n) L),
      PowerSeries.constantCoeff Φ = MvPolynomial.C β ∧
      ((bigF P).map ((Polynomial.coeToPowerSeries.ringHom).comp
        (Polynomial.mapRingHom (MvPolynomial.map (algebraMap F L))))).eval Φ = 0 := by
    refine ⟨Φ, hcΦ, ?_⟩
    rw [bigF_map]
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Polynomial.map_mul, eval_mul, hΦ.eq_zero, zero_mul]
  have hdef : psRootT (bigF P) L β = hex.choose := by
    rw [psRootT, dif_pos hex]
  obtain ⟨Ψ, hΨdef, hc1, hroot1⟩ : ∃ Ψ : PowerSeries (MvPolynomial (Fin n) L),
      psRootT (bigF P) L β = Ψ ∧ PowerSeries.constantCoeff Ψ = MvPolynomial.C β ∧
      ((bigF P).map ((Polynomial.coeToPowerSeries.ringHom).comp
        (Polynomial.mapRingHom (MvPolynomial.map (algebraMap F L))))).eval Ψ = 0 :=
    ⟨hex.choose, hdef, hex.choose_spec⟩
  rw [hΨdef]
  refine ⟨?_, hc1⟩
  rw [bigF_map] at hroot1
  obtain ⟨h', hm', hirr', hdvd', hroot'⟩ := factor_root P hP _ hroot1
  have hβ2 : (red L h').eval β = 0 := by
    have := constantCoeff_eval h' _ β hc1
    rw [hroot', map_zero] at this
    exact (MvPolynomial.C_injective _ _ (this.symm.trans (MvPolynomial.C_0).symm))
  by_cases hhh : h' = h
  · subst hhh; exact hroot'
  · exfalso
    exact hHR.1 h h' hm hirr hdvd hm' hirr' hdvd' (Ne.symm hhh)
      (res_common_root h h' (by omega) β hβ hβ2)

lemma roots_nodup (P : Polynomial (MvPolynomial (Fin n) F))
    (hHR : HenselReady P (MvPolynomial.eval 0))
    (h : Polynomial (MvPolynomial (Fin n) F)) (hm : h.Monic) (hirr : Irreducible h)
    (hdvd : h ∣ P) : (red L h).roots.Nodup := by
  classical
  have hpos : 0 < h.natDegree := (hm.natDegree_pos).2 hirr.ne_one
  rw [Multiset.nodup_iff_count_le_one]
  intro β
  rw [count_roots]
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot (red_monic h hm).ne_zero).1 hlt
  exact hHR.2 h hm hirr hdvd (disc_root h hpos β h1 h2)

lemma prod_irr (P : Polynomial (MvPolynomial (Fin n) F)) (hP : P.Monic)
    (hHR : HenselReady P (MvPolynomial.eval 0))
    (hsplit : ((atZero P).map (algebraMap F L)).roots.card = P.natDegree)
    (h : Polynomial (MvPolynomial (Fin n) F)) (hm : h.Monic) (hirr : Irreducible h)
    (hdvd : h ∣ P) :
    ((red L h).roots.map fun β => X - C (psRootT (bigF P) L β)).prod = h.map (psiS L) := by
  set Φ := fun β => psRootT (bigF P) L β with hΦdef
  have hspec : ∀ β ∈ (red L h).roots, (h.map (psiS L)).eval (Φ β) = 0 ∧
      PowerSeries.constantCoeff (Φ β) = MvPolynomial.C β := by
    intro β hβ
    exact psRoot_spec P hP hHR h hm hirr hdvd β ((mem_roots (red_monic h hm).ne_zero).1 hβ)
  have hnodup : (red L h).roots.Nodup := roots_nodup P hHR h hm hirr hdvd
  have hMnodup : ((red L h).roots.map Φ).Nodup := by
    refine hnodup.map_on ?_
    intro x hx y hy hxy
    have := (hspec x hx).2
    rw [hxy, (hspec y hy).2] at this
    exact (MvPolynomial.C_injective _ _ this).symm
  have hGne : h.map (psiS L) ≠ 0 := (hm.map _).ne_zero
  have hle : (red L h).roots.map Φ ≤ (h.map (psiS L)).roots := by
    rw [Multiset.le_iff_subset hMnodup]
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots hGne).2 (hspec β hβ).1
  have hdvd2 : (((red L h).roots.map Φ).map fun a => X - C a).prod ∣ h.map (psiS L) :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hGne _).2 hle
  have hform : ((red L h).roots.map fun β => X - C (Φ β)) =
      ((red L h).roots.map Φ).map fun a => X - C a := by
    rw [Multiset.map_map]; rfl
  rw [hform]
  refine (eq_of_monic_of_dvd_of_natDegree_le ?_ (hm.map _) hdvd2 ?_).symm
  · exact monic_multiset_prod_of_monic _ _ (fun β _ => monic_X_sub_C _)
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
      red_card_roots P hP hsplit h hdvd, red_natDegree h hm, hm.natDegree_map]

lemma prod_gen (P : Polynomial (MvPolynomial (Fin n) F)) (hP : P.Monic)
    (hHR : HenselReady P (MvPolynomial.eval 0))
    (hsplit : ((atZero P).map (algebraMap F L)).roots.card = P.natDegree)
    (g : Polynomial (MvPolynomial (Fin n) F)) (hgm : g.Monic) (hg : g ∣ P) :
    ((red L g).roots.map fun β => X - C (psRootT (bigF P) L β)).prod = g.map (psiS L) := by
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    by_cases h0 : g.natDegree = 0
    · have : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hgm h0
      subst this
      simp [red, atZero]
    · obtain ⟨h, r, hm, hirr, hrm, rfl⟩ := exists_monic_irreducible_factor g hgm (by omega)
      have hne : red L h * red L r ≠ 0 := by
        rw [← red_mul]; exact (red_monic _ hgm).ne_zero
      have hhpos : 0 < h.natDegree := (hm.natDegree_pos).2 hirr.ne_one
      rw [red_mul, roots_mul hne, Multiset.map_add, Multiset.prod_add, Polynomial.map_mul,
        prod_irr P hP hHR hsplit h hm hirr (dvd_trans (dvd_mul_right h r) hg),
        ih r.natDegree (by rw [← hd, hm.natDegree_mul hrm]; omega) r hrm
          (dvd_trans (dvd_mul_left r h) hg) rfl]

lemma swap_coeff {A : Type*} [CommSemiring A] (Q : Polynomial (Polynomial A)) (i j : ℕ) :
    ((Polynomial.Bivariate.swap Q).coeff j).coeff i = (Q.coeff i).coeff j := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [(monomial k).map_add, map_add, coeff_add, hp, hq]
    | monomial l r =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      by_cases h1 : l = j <;> by_cases h2 : k = i <;> simp [h1, h2, coeff_monomial]

lemma natDegree_coeff_le_swap {A : Type*} [CommSemiring A] (Q : Polynomial (Polynomial A)) (i : ℕ) :
    (Q.coeff i).natDegree ≤ (Polynomial.Bivariate.swap Q).natDegree := by
  by_cases hq : Q.coeff i = 0
  · simp [hq]
  · apply le_natDegree_of_ne_zero
    intro h0
    apply hq
    have : ((Polynomial.Bivariate.swap Q).coeff (Q.coeff i).natDegree).coeff i = 0 := by
      rw [h0]; simp
    rw [swap_coeff] at this
    exact leadingCoeff_eq_zero.1 this

lemma swap_natDegree_le_degT {A : Type*} [CommSemiring A] (Q : Polynomial (Polynomial A)) :
    (Polynomial.Bivariate.swap Q).natDegree ≤ degT Q := by
  by_cases hs : Polynomial.Bivariate.swap Q = 0
  · simp [hs]
  · have hlc : (Polynomial.Bivariate.swap Q).coeff (Polynomial.Bivariate.swap Q).natDegree ≠ 0 :=
      leadingCoeff_ne_zero.2 hs
    obtain ⟨i, hi⟩ : ∃ i, ((Polynomial.Bivariate.swap Q).coeff
        (Polynomial.Bivariate.swap Q).natDegree).coeff i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hlc (Polynomial.ext (by simpa using hcon))
    rw [swap_coeff] at hi
    have hQi : Q.coeff i ≠ 0 := fun h => by simp [h] at hi
    calc (Polynomial.Bivariate.swap Q).natDegree ≤ (Q.coeff i).natDegree :=
          le_natDegree_of_ne_zero hi
      _ ≤ degT Q := Finset.le_sup (f := fun i => (Q.coeff i).natDegree) (mem_support_iff.2 hQi)

lemma degT_bound (P : Polynomial (MvPolynomial (Fin n) F)) (hP : P.Monic)
    (g : Polynomial (MvPolynomial (Fin n) F)) (hg : g ∣ P) (i : ℕ) :
    ((bigF g).coeff i).natDegree ≤ degT (bigF P) := by
  have hd1 : bigF g ∣ bigF P := by
    unfold bigF
    exact Polynomial.map_dvd scaleT hg
  have hd2 : Polynomial.Bivariate.swap (R := MvPolynomial (Fin n) F) (bigF g) ∣
      Polynomial.Bivariate.swap (R := MvPolynomial (Fin n) F) (bigF P) := by
    obtain ⟨k, hk⟩ := hd1
    refine ⟨Polynomial.Bivariate.swap (R := MvPolynomial (Fin n) F) k, ?_⟩
    rw [hk, map_mul]
  have hne : Polynomial.Bivariate.swap (R := MvPolynomial (Fin n) F) (bigF P) ≠ 0 := by
    intro h0
    have : bigF P = 0 :=
      (Polynomial.Bivariate.swap (R := MvPolynomial (Fin n) F)).injective
        (h0.trans (map_zero _).symm)
    exact (hP.map scaleT).ne_zero this
  have h1 := natDegree_coeff_le_swap (bigF g) i
  have h2 := natDegree_le_of_dvd hd2 hne
  have h3 := swap_natDegree_le_degT (bigF P)
  omega

lemma truncTY_eq (g : Polynomial (MvPolynomial (Fin n) F)) (N : ℕ)
    (hN : ∀ i, (chiT L (g.coeff i)).natDegree < N) (hgm : g.Monic) :
    truncTY N (g.map (psiS L)) = g.map (chiT L) := by
  unfold truncTY
  have hdeg : (g.map (psiS L)).natDegree = g.natDegree := hgm.natDegree_map _
  rw [hdeg]
  conv_rhs => rw [(g.map (chiT L)).as_sum_range' (g.natDegree + 1)
    (by rw [hgm.natDegree_map]; omega)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_map, coeff_map]
  congr 1
  exact PowerSeries.trunc_coe_eq_self (hN i)

end Main

end P2M_aea74045

open P2M_aea74045 in
theorem solution (F : Type) [Field F] (n : ℕ) (P : Polynomial (MvPolynomial (Fin n) F))
    (hP : P.Monic) (hchar : ringChar F = 0 ∨ P.natDegree < ringChar F)
    (hHR : HenselReady P (MvPolynomial.eval 0))
    (L : Type) [Field L] [Algebra F L]
    (hsplit : ((atZero P).map (algebraMap F L)).roots.card = P.natDegree)
    (g : Polynomial (MvPolynomial (Fin n) F)) (hg : g ∣ P) (hgm : g.Monic) :
    g.map (MvPolynomial.map (algebraMap F L)) =
      (factorLift (bigF P) L (atZero g)).map (Polynomial.evalRingHom 1) := by
  have hN : ∀ i, (chiT L (g.coeff i)).natDegree < degT (bigF P) + 1 := by
    intro i
    have h1 : (chiT L (g.coeff i)).natDegree ≤ ((bigF g).coeff i).natDegree := by
      rw [bigF, coeff_map]
      exact natDegree_map_le
    have h2 := degT_bound P hP g hg i
    omega
  have hfl : factorLift (bigF P) L (atZero g) = truncTY (degT (bigF P) + 1) (g.map (psiS L)) := by
    unfold factorLift
    congr 1
    exact prod_gen (L := L) P hP hHR hsplit g hgm hg
  rw [hfl, truncTY_eq g _ hN hgm, Polynomial.map_map, eval1_chiT]
