-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:33:30.921651+00:00
-- url     : https://prove2.me/submissions/8078a0c2-b66f-4cf3-9afc-27731f41d73b

import Definitions.hex_6c.hex_e8.Def_HodgeComputerFPT_PurityAffine3_Core

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section Alg1Proof

open scoped Polynomial BigOperators

/-- The empty sequence `Fin 0 → R` is trivially permutably regular. -/
lemma IsPermRegular.empty {R : Type u} [CommRing R] :
    IsPermRegular R (Fin.elim0 : Fin 0 → R) :=
  fun _ i => Fin.elim0 i

/-- Scaling a permutable regular sequence by units preserves permutable regularity. -/
lemma IsPermRegular.mul_units {R : Type u} [CommRing R] {c : ℕ} {t : Fin c → R}
    (ht : IsPermRegular R t) (u : Fin c → Rˣ) :
    IsPermRegular R (fun i => (u i : R) * t i) := by
  have hspan : ∀ S : Finset (Fin c),
      Ideal.span ((fun i => (u i : R) * t i) '' (S : Set (Fin c))) =
        Ideal.span (t '' (S : Set (Fin c))) := fun S => by
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro _ ⟨j, hj, rfl⟩
      exact Ideal.mul_mem_left _ (u j : R) (Ideal.subset_span ⟨j, hj, rfl⟩)
    · rintro _ ⟨j, hj, rfl⟩
      have h1 : t j = (↑(u j)⁻¹ : R) * ((u j : R) * t j) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
  intro S i hi x hx
  rw [hspan S] at hx ⊢
  have hx' : t i * x ∈ Ideal.span (t '' (S : Set (Fin c))) := by
    have h1 : t i * x = (↑(u i)⁻¹ : R) * ((u i : R) * t i * x) := by
      rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1]
    exact Ideal.mul_mem_left _ _ hx
  exact ht S i hi x hx'

/-- In an integral domain, if `a ≠ 0`, `b ≠ 0`, and `b` is regular mod `(a)`,
then `![a, b]` is permutably regular. -/
theorem IsPermRegular.of_domain_snoc2 {R : Type u} [CommRing R] [IsDomain R] {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : ∀ x : R, b * x ∈ Ideal.span ({a} : Set R) → x ∈ Ideal.span ({a} : Set R)) :
    IsPermRegular R ![a, b] := by
  refine IsPermRegular.of_coprime_mul ha hb fun x y hxy => ?_
  have hy : y ∈ Ideal.span ({a} : Set R) := hba y (Ideal.mem_span_singleton.mpr ⟨x, hxy.symm⟩)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hy
  refine ⟨q, mul_left_cancel₀ ha ?_⟩
  calc a * x = b * y := hxy
    _ = b * (a * q) := by rw [hq]
    _ = a * (b * q) := by ring

/-- In an integral domain, if `![a, b]` is permutably regular, `h ≠ 0`, and `h` is regular
mod `(a)`, mod `(b)`, and mod `(a, b)`, then `![a, b, h]` is permutably regular. -/
theorem IsPermRegular.of_domain_snoc3 {R : Type u} [CommRing R] [IsDomain R] {a b h : R}
    (hab : IsPermRegular R ![a, b]) (hh : h ≠ 0)
    (hha : ∀ x : R, h * x ∈ Ideal.span ({a} : Set R) → x ∈ Ideal.span ({a} : Set R))
    (hhb : ∀ x : R, h * x ∈ Ideal.span ({b} : Set R) → x ∈ Ideal.span ({b} : Set R))
    (hhab : ∀ x : R, h * x ∈ Ideal.span ({a, b} : Set R) → x ∈ Ideal.span ({a, b} : Set R)) :
    IsPermRegular R ![a, b, h] := by
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : (1 : R) ∈ Ideal.span (![a, b] '' ((∅ : Finset (Fin 2)) : Set (Fin 2))) :=
      hab ∅ 0 (by simp) 1 (by simp [h0])
    simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have hb0 : b ≠ 0 := by
    intro h0
    have h1 : (1 : R) ∈ Ideal.span (![a, b] '' ((∅ : Finset (Fin 2)) : Set (Fin 2))) :=
      hab ∅ 1 (by simp) 1 (by simp [h0])
    simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have h_a_mod_b : ∀ x : R, a * x ∈ Ideal.span ({b} : Set R) → x ∈ Ideal.span ({b} : Set R) := by
    intro x hx
    have hx' : ![a, b] 0 * x ∈ Ideal.span (![a, b] '' (({1} : Finset (Fin 2)) : Set (Fin 2))) := by
      simpa using hx
    have hres := hab {1} 0 (by decide) x hx'
    simpa using hres
  have h_b_mod_a : ∀ x : R, b * x ∈ Ideal.span ({a} : Set R) → x ∈ Ideal.span ({a} : Set R) := by
    intro x hx
    have hx' : ![a, b] 1 * x ∈ Ideal.span (![a, b] '' (({0} : Finset (Fin 2)) : Set (Fin 2))) := by
      simpa using hx
    have hres := hab {0} 1 (by decide) x hx'
    simpa using hres
  have h_a_mod_h : ∀ x : R, a * x ∈ Ideal.span ({h} : Set R) → x ∈ Ideal.span ({h} : Set R) := by
    intro x hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    have hy' : y ∈ Ideal.span ({a} : Set R) := hha y (Ideal.mem_span_singleton.mpr ⟨x, hy.symm⟩)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hy'
    refine Ideal.mem_span_singleton.mpr ⟨q, mul_left_cancel₀ ha0 ?_⟩
    calc a * x = h * y := hy
      _ = h * (a * q) := by rw [hq]
      _ = a * (h * q) := by ring
  have h_b_mod_h : ∀ x : R, b * x ∈ Ideal.span ({h} : Set R) → x ∈ Ideal.span ({h} : Set R) := by
    intro x hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    have hy' : y ∈ Ideal.span ({b} : Set R) := hhb y (Ideal.mem_span_singleton.mpr ⟨x, hy.symm⟩)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hy'
    refine Ideal.mem_span_singleton.mpr ⟨q, mul_left_cancel₀ hb0 ?_⟩
    calc b * x = h * y := hy
      _ = h * (b * q) := by rw [hq]
      _ = b * (h * q) := by ring
  have h_a_mod_bh : ∀ x : R, a * x ∈ Ideal.span ({b, h} : Set R) →
      x ∈ Ideal.span ({b, h} : Set R) := by
    intro x hx
    rw [Ideal.mem_span_pair] at hx ⊢
    obtain ⟨w₁, w₂, hw⟩ := hx
    have hw₂ : h * w₂ ∈ Ideal.span ({a, b} : Set R) := by
      rw [Ideal.mem_span_pair]
      exact ⟨x, -w₁, by linear_combination -hw⟩
    obtain ⟨u₁, u₂, hu⟩ := Ideal.mem_span_pair.mp (hhab w₂ hw₂)
    have hbx : a * (x - h * u₁) ∈ Ideal.span ({b} : Set R) := by
      refine Ideal.mem_span_singleton.mpr ⟨w₁ + h * u₂, ?_⟩
      linear_combination -hw - h * hu
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (h_a_mod_b _ hbx)
    exact ⟨q, u₁, by linear_combination -hq⟩
  have h_b_mod_ah : ∀ x : R, b * x ∈ Ideal.span ({a, h} : Set R) →
      x ∈ Ideal.span ({a, h} : Set R) := by
    intro x hx
    rw [Ideal.mem_span_pair] at hx ⊢
    obtain ⟨w₁, w₂, hw⟩ := hx
    have hw₂ : h * w₂ ∈ Ideal.span ({a, b} : Set R) := by
      rw [Ideal.mem_span_pair]
      exact ⟨-w₁, x, by linear_combination -hw⟩
    obtain ⟨u₁, u₂, hu⟩ := Ideal.mem_span_pair.mp (hhab w₂ hw₂)
    have hax : b * (x - h * u₂) ∈ Ideal.span ({a} : Set R) := by
      refine Ideal.mem_span_singleton.mpr ⟨w₁ + h * u₁, ?_⟩
      linear_combination -hw - h * hu
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (h_b_mod_a _ hax)
    exact ⟨q, u₂, by linear_combination -hq⟩
  intro S i hi x hx
  fin_cases i
  · have hi0 : (0 : Fin 3) ∉ S := hi
    change a * x ∈ Ideal.span (![a, b, h] '' (S : Set (Fin 3))) at hx
    by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · have hS : S = {1, 2} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have hset : (![a, b, h] '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) = {b, h} := by
        ext z; simp [eq_comm]
      rw [hset] at hx ⊢
      exact h_a_mod_bh x hx
    · have hS : S = {1} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have hset : (![a, b, h] '' (({1} : Finset (Fin 3)) : Set (Fin 3))) = {b} := by ext z; simp [eq_comm]
      rw [hset] at hx ⊢
      exact h_a_mod_b x hx
    · have hS : S = {2} := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      have hset : (![a, b, h] '' (({2} : Finset (Fin 3)) : Set (Fin 3))) = {h} := by ext z; simp [eq_comm]
      rw [hset] at hx ⊢
      exact h_a_mod_h x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi0, h1, h2]
      subst hS
      simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact (mul_eq_zero.mp hx).resolve_left ha0
  · have hi1 : (1 : Fin 3) ∉ S := hi
    change b * x ∈ Ideal.span (![a, b, h] '' (S : Set (Fin 3))) at hx
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · have hS : S = {0, 2} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have hset : (![a, b, h] '' (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) = {a, h} := by
        ext z; simp [eq_comm]
      rw [hset] at hx ⊢
      exact h_b_mod_ah x hx
    · have hS : S = {0} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have hset : (![a, b, h] '' (({0} : Finset (Fin 3)) : Set (Fin 3))) = {a} := by ext z; simp [eq_comm]
      rw [hset] at hx ⊢
      exact h_b_mod_a x hx
    · have hS : S = {2} := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      have hset : (![a, b, h] '' (({2} : Finset (Fin 3)) : Set (Fin 3))) = {h} := by ext z; simp [eq_comm]
      rw [hset] at hx ⊢
      exact h_b_mod_h x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi1, h0, h2]
      subst hS
      simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact (mul_eq_zero.mp hx).resolve_left hb0
  · have hi2 : (2 : Fin 3) ∉ S := hi
    change h * x ∈ Ideal.span (![a, b, h] '' (S : Set (Fin 3))) at hx
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S
    · have hS : S = {0, 1} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have hset : (![a, b, h] '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) = {a, b} := by
        ext z; simp [eq_comm]
      rw [hset] at hx ⊢
      exact hhab x hx
    · have hS : S = {0} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have hset : (![a, b, h] '' (({0} : Finset (Fin 3)) : Set (Fin 3))) = {a} := by ext z; simp [eq_comm]
      rw [hset] at hx ⊢
      exact hha x hx
    · have hS : S = {1} := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      have hset : (![a, b, h] '' (({1} : Finset (Fin 3)) : Set (Fin 3))) = {b} := by ext z; simp [eq_comm]
      rw [hset] at hx ⊢
      exact hhb x hx
    · have hS : S = ∅ := by ext k; fin_cases k <;> simp [hi2, h0, h1]
      subst hS
      simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
      exact (mul_eq_zero.mp hx).resolve_left hh

/-- Over a char-0 field `F`, every irreducible polynomial has positive degree. -/
lemma natDegree_pos_of_irreducible {F : Type u} [Field F] {r : F[X]} (hr : Irreducible r) :
    0 < r.natDegree := by
  refine Nat.pos_of_ne_zero fun h0 => hr.not_isUnit ?_
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
  exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc => hr.ne_zero (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))

/-- Over a char-0 field `F`, every irreducible polynomial is coprime to its derivative. -/
lemma irreducible_isCoprime_derivative {F : Type u} [Field F] [CharZero F] {r : F[X]}
    (hr : Irreducible r) : IsCoprime r r.derivative := by
  have hdeg : 0 < r.natDegree := natDegree_pos_of_irreducible hr
  have hder_ne : r.derivative ≠ 0 := by
    intro h0
    have hc : r.derivative.coeff (r.natDegree - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative] at hc
    have hsub : r.natDegree - 1 + 1 = r.natDegree := Nat.sub_add_cancel hdeg
    have hcast : ((r.natDegree - 1 : ℕ) : F) + 1 = (r.natDegree : F) := by
      exact_mod_cast hsub
    rw [hsub, hcast] at hc
    have hlc : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr.ne_zero
    have hnat : ((r.natDegree : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdeg)
    exact mul_ne_zero hlc hnat hc
  have hnot_dvd : ¬(r ∣ r.derivative) := by
    intro hdvd
    have hle : r.natDegree ≤ r.derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hder_ne
    have hlt : r.derivative.natDegree < r.natDegree :=
      Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hdeg)
    exact not_lt_of_ge hle hlt
  exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hr).coprime_iff_not_dvd.mpr hnot_dvd

/-- Over a char-0 field `F`, every nonzero polynomial `p : F[X]` admits a monic squarefree part
`q : F[X]` (`IsCoprime q q.derivative`, `q ∣ p`, and `p ∣ q ^ N` for some `N`). -/
theorem exists_sqfreePart {F : Type u} [Field F] [CharZero F] (p : F[X]) (hp : p ≠ 0) :
    ∃ (q : F[X]) (N : ℕ), q.Monic ∧ IsCoprime q q.derivative ∧ q ∣ p ∧ p ∣ q ^ N ∧
      q.natDegree ≤ p.natDegree := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases h0 : d = 0
    · refine ⟨1, 0, Polynomial.monic_one, isCoprime_one_left, one_dvd p, ?_, by simp⟩
      have hunit : IsUnit p := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero (hn.trans h0)]
        exact Polynomial.isUnit_C.mpr (Ne.isUnit (fun hc => hp (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero (hn.trans h0), hc, map_zero])))
      simpa using hunit.dvd
    · have hnotu : ¬IsUnit p := fun hu => h0 (hn.symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
      obtain ⟨r0, hr0_irr, hr0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hp
      let r : F[X] := Polynomial.C r0.leadingCoeff⁻¹ * r0
      have hr_monic : r.Monic := Polynomial.monic_mul_leadingCoeff_inv hr0_irr.ne_zero |> fun h => by
        rwa [mul_comm] at h
      let uinv : F[X]ˣ :=
        (Polynomial.isUnit_C.mpr (Ne.isUnit (inv_ne_zero
          (Polynomial.leadingCoeff_ne_zero.mpr hr0_irr.ne_zero)))).unit
      have huinv : (uinv : F[X]) = Polynomial.C r0.leadingCoeff⁻¹ := IsUnit.unit_spec _
      have hr_assoc : Associated r0 r := ⟨uinv, by rw [huinv]; dsimp only [r]; ring⟩
      have hr_irr : Irreducible r := hr_assoc.irreducible hr0_irr
      have hr_dvd : r ∣ p := hr_assoc.dvd_iff_dvd_left.mp hr0_dvd
      obtain ⟨p₁, hp₁⟩ := hr_dvd
      have hp₁_ne : p₁ ≠ 0 := fun h => hp (by rw [hp₁, h, mul_zero])
      have hr_deg : 0 < r.natDegree := natDegree_pos_of_irreducible hr_irr
      have hp₁_deg : p₁.natDegree < d := by
        rw [← hn, hp₁, Polynomial.natDegree_mul hr_irr.ne_zero hp₁_ne]
        omega
      obtain ⟨q₁, N₁, hq₁_mon, hq₁_cop, hq₁_dvd, hp₁_dvd, hq₁_deg⟩ :=
        ih p₁.natDegree hp₁_deg p₁ hp₁_ne rfl
      by_cases hrq : r ∣ q₁
      · refine ⟨q₁, N₁ + 1, hq₁_mon, hq₁_cop, hq₁_dvd.trans ⟨r, by rw [hp₁, mul_comm]⟩, ?_,
          hq₁_deg.trans (le_of_lt hp₁_deg)⟩
        rw [hp₁, pow_succ']
        exact mul_dvd_mul hrq hp₁_dvd
      · have hcop_rq : IsCoprime r q₁ :=
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp hr_irr).coprime_iff_not_dvd.mpr hrq
        have hcop_rr' : IsCoprime r r.derivative := irreducible_isCoprime_derivative hr_irr
        have hcop_der : IsCoprime (r * q₁) (r * q₁).derivative := by
          rw [Polynomial.derivative_mul]
          refine IsCoprime.mul_left ?_ ?_
          · obtain ⟨a, b, hab⟩ := hcop_rr'.mul_right hcop_rq
            exact ⟨a - b * q₁.derivative, b, by linear_combination hab⟩
          · obtain ⟨a, b, hab⟩ := hcop_rq.symm.mul_right hq₁_cop
            exact ⟨a - b * r.derivative, b, by linear_combination hab⟩
        refine ⟨r * q₁, N₁ + 1, hr_monic.mul hq₁_mon, hcop_der, ?_, ?_, ?_⟩
        · rw [hp₁]
          exact mul_dvd_mul_left r hq₁_dvd
        · rw [hp₁, mul_pow, pow_succ', pow_succ']
          have h1 : r ∣ r * r ^ N₁ := dvd_mul_right r _
          have h2 : p₁ ∣ q₁ * q₁ ^ N₁ := hp₁_dvd.trans (dvd_mul_left _ _)
          exact mul_dvd_mul h1 h2
        · rw [← hn, hp₁, Polynomial.natDegree_mul hr_monic.ne_zero hq₁_mon.ne_zero,
            Polynomial.natDegree_mul hr_monic.ne_zero hp₁_ne]
          omega

/-- Binary splitting of a monic separable polynomial over a field:
either degree 0 (`q = 1`), irreducible, or splits into two strictly smaller coprime monic
separable factors. -/
theorem monic_separable_split {F : Type u} [Field F] {q : F[X]}
    (hq : q.Monic) (hcop : IsCoprime q q.derivative) :
    q.natDegree = 0 ∨ Irreducible q ∨
      ∃ q₁ q₂ : F[X], q₁.Monic ∧ q₂.Monic ∧ q = q₁ * q₂ ∧
        q₁.natDegree < q.natDegree ∧ q₂.natDegree < q.natDegree ∧
        IsCoprime q₁ q₂ ∧ IsCoprime q₁ q₁.derivative ∧ IsCoprime q₂ q₂.derivative := by
  by_cases h0 : q.natDegree = 0
  · exact Or.inl h0
  by_cases hirr : Irreducible q
  · exact Or.inr (Or.inl hirr)
  refine Or.inr (Or.inr ?_)
  have hnotu : ¬IsUnit q := fun hu => h0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
  rw [irreducible_iff] at hirr
  push Not at hirr
  obtain ⟨a, b, hab, ha, hb⟩ := hirr hnotu
  have ha_ne : a ≠ 0 := fun h => hq.ne_zero (by rw [hab, h, zero_mul])
  have hb_ne : b ≠ 0 := fun h => hq.ne_zero (by rw [hab, h, mul_zero])
  let q₁ : F[X] := Polynomial.C a.leadingCoeff⁻¹ * a
  let q₂ : F[X] := Polynomial.C b.leadingCoeff⁻¹ * b
  have hq₁ : q₁.Monic := by
    simpa [q₁, mul_comm] using Polynomial.monic_mul_leadingCoeff_inv ha_ne
  have hq₂ : q₂.Monic := by
    simpa [q₂, mul_comm] using Polynomial.monic_mul_leadingCoeff_inv hb_ne
  have hlc_mul : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hq.leadingCoeff]
  have hprod : q = q₁ * q₂ := by
    dsimp only [q₁, q₂]
    calc q = a * b := hab
      _ = Polynomial.C (a.leadingCoeff⁻¹ * b.leadingCoeff⁻¹) * (a * b) := by
          rw [← mul_inv, hlc_mul, inv_one, map_one, one_mul]
      _ = Polynomial.C a.leadingCoeff⁻¹ * a * (Polynomial.C b.leadingCoeff⁻¹ * b) := by
          rw [map_mul]; ring
  have hq₁_pos : 0 < q₁.natDegree := by
    by_contra hle
    have hdeg0 : a.natDegree = 0 := by
      have : q₁.natDegree = a.natDegree := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha_ne))]
      omega
    exact ha (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit (fun hc => ha_ne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]))))
  have hq₂_pos : 0 < q₂.natDegree := by
    by_contra hle
    have hdeg0 : b.natDegree = 0 := by
      have : q₂.natDegree = b.natDegree := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb_ne))]
      omega
    exact hb (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit (fun hc => hb_ne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]))))
  have hdeg_add : q.natDegree = q₁.natDegree + q₂.natDegree := by
    rw [hprod, Polynomial.natDegree_mul hq₁.ne_zero hq₂.ne_zero]
  have hcop' : IsCoprime (q₁ * q₂) (q₁.derivative * q₂ + q₁ * q₂.derivative) := by
    rwa [hprod, Polynomial.derivative_mul] at hcop
  have hcop1 : IsCoprime q₁ (q₁.derivative * q₂ + q₁ * q₂.derivative) := hcop'.of_mul_left_left
  have hcop1' : IsCoprime q₁ (q₁.derivative * q₂) := by
    obtain ⟨u, v, huv⟩ := hcop1
    exact ⟨u + v * q₂.derivative, v, by linear_combination huv⟩
  have hcop2 : IsCoprime q₂ (q₁.derivative * q₂ + q₁ * q₂.derivative) := hcop'.of_mul_left_right
  have hcop2' : IsCoprime q₂ (q₁ * q₂.derivative) := by
    obtain ⟨u, v, huv⟩ := hcop2
    exact ⟨u + v * q₁.derivative, v, by linear_combination huv⟩
  exact ⟨q₁, q₂, hq₁, hq₂, hprod, by omega, by omega,
    hcop1'.of_mul_right_right, hcop1'.of_mul_right_left, hcop2'.of_mul_right_right⟩

/-- Lifting a monic polynomial along a surjective ring hom preserves monicity. -/
lemma exists_monic_lift_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {q : B[X]} (hq : q.Monic) :
    ∃ Q : A[X], Q.Monic ∧ Q.map f = q := by
  classical
  let d := q.natDegree
  have hchoose : ∀ n : ℕ, ∃ a : A, f a = q.coeff n := fun n => hf (q.coeff n)
  choose g hg using hchoose
  let Q' : A[X] := ∑ i ∈ Finset.range d, Polynomial.monomial i (g i) + Polynomial.monomial d 1
  have hQ'_coeff : ∀ n : ℕ, Q'.coeff n = if n = d then 1 else if n < d then g n else 0 := by
    intro n
    have hsum_coeff : (∑ i ∈ Finset.range d, Polynomial.monomial i (g i)).coeff n =
        ∑ i ∈ Finset.range d, (Polynomial.monomial i (g i)).coeff n :=
      Polynomial.finsetSum_coeff _ _ _
    rw [Polynomial.coeff_add, hsum_coeff, Polynomial.coeff_monomial]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hnd : n = d
    · rw [hnd]
      have hsum0 : ∑ i ∈ Finset.range d, (if i = d then g i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hne : i ≠ d := ne_of_lt (Finset.mem_range.mp hi)
          simp only [hne, ↓reduceIte]
      simp only [hsum0, ↓reduceIte, zero_add]
    · have hdn : d ≠ n := Ne.symm hnd
      by_cases hlt : n < d
      · have hsum1 : ∑ i ∈ Finset.range d, (if i = n then g i else 0) = g n := by
          rw [Finset.sum_ite_eq' (Finset.range d) n g]
          have hmem : n ∈ Finset.range d := Finset.mem_range.mpr hlt
          simp only [hmem, ↓reduceIte]
        simp only [hnd, hdn, hlt, ↓reduceIte, hsum1, add_zero]
      · have hsum0 : ∑ i ∈ Finset.range d, (if i = n then g i else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hne : i ≠ n := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi)
              (le_of_not_gt hlt))
            simp only [hne, ↓reduceIte]
        simp only [hnd, hdn, hlt, ↓reduceIte, hsum0, add_zero]
  have hQ'_deg : Q'.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hnd : n ≠ d := ne_of_gt hn
    have hlt : ¬(n < d) := not_lt.mpr (le_of_lt hn)
    rw [hQ'_coeff]
    simp only [hnd, hlt, ↓reduceIte]
  have hQ'_monic : Q'.Monic := by
    by_cases hnt : Nontrivial A
    · have hQ'_deg_eq : Q'.natDegree = d := by
        refine le_antisymm hQ'_deg (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [hQ'_coeff]
        simp only [↓reduceIte]
        exact one_ne_zero
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ'_deg_eq, hQ'_coeff]
      simp only [↓reduceIte]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Subsingleton.elim _ _
  refine ⟨Q', hQ'_monic, ?_⟩
  ext n
  rw [Polynomial.coeff_map, hQ'_coeff]
  by_cases hnd : n = d
  · subst hnd
    simp only [↓reduceIte, map_one]
    exact hq.leadingCoeff.symm
  · by_cases hlt : n < d
    · simp only [hnd, hlt, ↓reduceIte, hg n]
    · simp only [hnd, hlt, ↓reduceIte, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hnd))).symm

/-- Clearing denominators of a polynomial over `FractionRing B` to `B[X]`. -/
lemma exists_clear_denom_poly {B : Type u} [CommRing B] [IsDomain B] (p : (FractionRing B)[X]) :
    ∃ (c : B) (P : B[X]), c ≠ 0 ∧
      P.map (algebraMap B (FractionRing B)) = Polynomial.C (algebraMap B (FractionRing B) c) * p := by
  classical
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (S := FractionRing B)
    (nonZeroDivisors B) p.support p.coeff
  have hc_ne : (c : B) ≠ 0 := nonZeroDivisors.ne_zero c.2
  have hcoeff : ∀ n : ℕ, ∃ a : B, algebraMap B (FractionRing B) a =
      algebraMap B (FractionRing B) (c : B) * p.coeff n := by
    intro n
    by_cases hn : n ∈ p.support
    · obtain ⟨a, ha⟩ := hc n hn
      exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
    · have hp0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      exact ⟨0, by simp [hp0]⟩
  choose coeffB hcoeffB using hcoeff
  let P : B[X] := ∑ n ∈ p.support, Polynomial.monomial n (coeffB n)
  refine ⟨(c : B), P, hc_ne, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hsum_coeff : P.coeff n = ∑ i ∈ p.support, (Polynomial.monomial i (coeffB i)).coeff n :=
    Polynomial.finsetSum_coeff _ _ _
  rw [hsum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_ite_eq' p.support n coeffB]
    simp only [hn, ↓reduceIte, hcoeffB n]
  · rw [Finset.sum_ite_eq' p.support n coeffB]
    simp only [hn, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]

/-- Clearing denominators of a MONIC polynomial over `FractionRing B` so that `P.leadingCoeff = c`. -/
lemma exists_clear_denom_poly_monic {B : Type u} [CommRing B] [IsDomain B]
    {p : (FractionRing B)[X]} (hp : p.Monic) :
    ∃ (c : B) (P : B[X]), c ≠ 0 ∧ P.leadingCoeff = c ∧ P.natDegree = p.natDegree ∧
      P.map (algebraMap B (FractionRing B)) = Polynomial.C (algebraMap B (FractionRing B) c) * p := by
  obtain ⟨c, P, hc, hmap⟩ := exists_clear_denom_poly p
  have hinj : Function.Injective (algebraMap B (FractionRing B)) :=
    IsFractionRing.injective B (FractionRing B)
  have hcF : algebraMap B (FractionRing B) c ≠ 0 := by
    intro h0; exact hc (hinj (by simpa using h0))
  have hdeg : P.natDegree = p.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hmap, Polynomial.natDegree_C_mul hcF]
  have hlc : P.leadingCoeff = c := by
    apply hinj
    have h1 : (P.map (algebraMap B (FractionRing B))).coeff P.natDegree =
        algebraMap B (FractionRing B) P.leadingCoeff := Polynomial.coeff_map _ _
    rw [← h1, hmap, hdeg, Polynomial.coeff_C_mul]
    change algebraMap B (FractionRing B) c * p.leadingCoeff = algebraMap B (FractionRing B) c
    rw [hp.leadingCoeff, mul_one]
  exact ⟨c, P, hc, hlc, hdeg, hmap⟩

/-- `Localization.Away (Polynomial.C s) B[X] ≃ₐ[B[X]] (Localization.Away s)[X]`. -/
lemma isLocalization_polynomial_away (B : Type u) [CommRing B] (s : B) :
    let _ : Algebra B[X] (Localization.Away s)[X] :=
      (Polynomial.mapRingHom (algebraMap B (Localization.Away s))).toAlgebra
    IsLocalization.Away (Polynomial.C s) (Localization.Away s)[X] := by
  classical
  let φ : B[X] →+* (Localization.Away s)[X] :=
    Polynomial.mapRingHom (algebraMap B (Localization.Away s))
  let _ : Algebra B[X] (Localization.Away s)[X] := φ.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    change IsUnit (φ (Polynomial.C s ^ k))
    rw [map_pow]
    refine IsUnit.pow k ?_
    dsimp only [φ]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
    exact Polynomial.isUnit_C.mpr (IsLocalization.Away.algebraMap_isUnit s)
  · intro q
    have hcoeff : ∀ n : ℕ, ∃ (k : ℕ) (a : B),
        q.coeff n * algebraMap B (Localization.Away s) s ^ k =
          algebraMap B (Localization.Away s) a :=
      fun n => IsLocalization.Away.surj s (q.coeff n)
    choose kfun afun hfun using hcoeff
    let M : ℕ := q.support.sup kfun
    let P : B[X] := ∑ n ∈ q.support, Polynomial.monomial n (afun n * s ^ (M - kfun n))
    refine ⟨⟨P, ⟨Polynomial.C s ^ M, M, rfl⟩⟩, ?_⟩
    change q * φ (Polynomial.C s ^ M) = φ P
    ext n
    rw [map_pow]
    dsimp only [φ]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_C, ← map_pow, Polynomial.coeff_mul_C,
      Polynomial.coeff_map]
    have hsum_coeff : P.coeff n =
        ∑ i ∈ q.support, (Polynomial.monomial i (afun i * s ^ (M - kfun i))).coeff n :=
      Polynomial.finsetSum_coeff _ _ _
    rw [hsum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hn : n ∈ q.support
    · rw [Finset.sum_ite_eq' q.support n (fun i => afun i * s ^ (M - kfun i))]
      simp only [hn, ↓reduceIte, map_mul, map_pow]
      have hkle : kfun n ≤ M := Finset.le_sup hn
      calc q.coeff n * algebraMap B (Localization.Away s) s ^ M
          = q.coeff n * (algebraMap B (Localization.Away s) s ^ kfun n *
              algebraMap B (Localization.Away s) s ^ (M - kfun n)) := by
            rw [← pow_add, Nat.add_sub_cancel' hkle]
        _ = (q.coeff n * algebraMap B (Localization.Away s) s ^ kfun n) *
              algebraMap B (Localization.Away s) s ^ (M - kfun n) := by ring
        _ = algebraMap B (Localization.Away s) (afun n) *
              algebraMap B (Localization.Away s) s ^ (M - kfun n) := by rw [hfun n]
    · rw [Finset.sum_ite_eq' q.support n (fun i => afun i * s ^ (M - kfun i))]
      simp only [hn, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hn, zero_mul]
  · intro x y hxy
    have hcoeff : ∀ n : ℕ, ∃ k : ℕ, s ^ k * x.coeff n = s ^ k * y.coeff n := by
      intro n
      have hn : algebraMap B (Localization.Away s) (x.coeff n) =
          algebraMap B (Localization.Away s) (y.coeff n) := by
        have h0 := congrArg (fun p : (Localization.Away s)[X] => p.coeff n) hxy
        simpa [φ] using h0
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s)
        (Localization.Away s)).mp hn
      exact ⟨k, hk⟩
    choose kfun hkfun using hcoeff
    let M : ℕ := (x.support ∪ y.support).sup kfun
    refine ⟨⟨Polynomial.C s ^ M, M, rfl⟩, ?_⟩
    ext n
    change (Polynomial.C s ^ M * x).coeff n = (Polynomial.C s ^ M * y).coeff n
    rw [← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    by_cases hn : n ∈ x.support ∪ y.support
    · have hkle : kfun n ≤ M := Finset.le_sup hn
      have hpow : s ^ M = s ^ (M - kfun n) * s ^ kfun n := by
        rw [← pow_add, Nat.sub_add_cancel hkle]
      rw [hpow, mul_assoc, mul_assoc, hkfun n]
    · rw [Finset.mem_union, not_or] at hn
      rw [Polynomial.notMem_support_iff.mp hn.1, Polynomial.notMem_support_iff.mp hn.2]

/-- Bézout elimination in `B[X]` for any UFD `B`: coprime `f, g : B[X]` satisfy
`u * f + v * g = C r` for some nonzero `r : B`. -/
theorem bezout_elim_ufd {B : Type u} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    [NormalizationMonoid B] {f g : B[X]} (hfg : IsRelPrime f g) :
    ∃ (u v : B[X]) (r : B), r ≠ 0 ∧ u * f + v * g = Polynomial.C r := by
  classical
  let _ : NormalizedGCDMonoid B := UniqueFactorizationMonoid.toNormalizedGCDMonoid B
  let F := FractionRing B
  let fF : F[X] := f.map (algebraMap B F)
  let gF : F[X] := g.map (algebraMap B F)
  let d : F[X] := EuclideanDomain.gcd fF gF
  have hd_ne : d ≠ 0 := by
    intro h0
    have hf0 : fF = 0 := eq_zero_of_zero_dvd (h0 ▸ EuclideanDomain.gcd_dvd_left fF gF)
    have hg0 : gF = 0 := eq_zero_of_zero_dvd (h0 ▸ EuclideanDomain.gcd_dvd_right fF gF)
    have hinj := Polynomial.map_injective (algebraMap B F) (IsFractionRing.injective B F)
    have hfB : f = 0 := hinj (by simpa [fF] using hf0)
    have hgB : g = 0 := hinj (by simpa [gF] using hg0)
    have hu : IsUnit (0 : B[X]) := hfg (hfB ▸ dvd_rfl) (hgB ▸ dvd_rfl)
    exact not_isUnit_zero hu
  have hd_deg : d.natDegree = 0 := by
    by_contra hpos
    obtain ⟨c, D, hc, hDmap⟩ := exists_clear_denom_poly d
    have hinj : Function.Injective (algebraMap B F) := IsFractionRing.injective B F
    have hcF : algebraMap B F c ≠ 0 := fun h0 => hc (hinj (by simpa using h0))
    have hD_deg : D.natDegree = d.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective hinj, hDmap, Polynomial.natDegree_C_mul hcF]
    let P := D.primPart
    have hP_prim : P.IsPrimitive := Polynomial.isPrimitive_primPart D
    have hP_deg : P.natDegree = d.natDegree := (Polynomial.natDegree_primPart D).trans hD_deg
    have hP_map_dvd : P.map (algebraMap B F) ∣ d := by
      have hD_eq := Polynomial.eq_C_content_mul_primPart D
      have hD_ne : D ≠ 0 := fun h => hpos (hD_deg ▸ by simp [h])
      have hcont_ne : D.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hD_ne
      have hcontF : algebraMap B F D.content ≠ 0 := fun h0 => hcont_ne (hinj (by simpa using h0))
      refine ⟨Polynomial.C ((algebraMap B F c)⁻¹ * algebraMap B F D.content), ?_⟩
      have h1 : Polynomial.C (algebraMap B F c) * d =
          Polynomial.C (algebraMap B F D.content) * P.map (algebraMap B F) := by
        rw [← hDmap, ← Polynomial.map_C, ← Polynomial.map_mul, ← hD_eq]
      calc d = Polynomial.C (algebraMap B F c)⁻¹ * (Polynomial.C (algebraMap B F c) * d) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul]
        _ = Polynomial.C (algebraMap B F c)⁻¹ *
              (Polynomial.C (algebraMap B F D.content) * P.map (algebraMap B F)) := by rw [h1]
        _ = P.map (algebraMap B F) *
              Polynomial.C ((algebraMap B F c)⁻¹ * algebraMap B F D.content) := by
            rw [map_mul]; ring
    have hPf : P ∣ f :=
      hP_prim.dvd_of_fraction_map_dvd_fraction_map
        (hP_map_dvd.trans (EuclideanDomain.gcd_dvd_left fF gF))
    have hPg : P ∣ g :=
      hP_prim.dvd_of_fraction_map_dvd_fraction_map
        (hP_map_dvd.trans (EuclideanDomain.gcd_dvd_right fF gF))
    have hPu : IsUnit P := hfg hPf hPg
    exact hpos (hP_deg ▸ Polynomial.natDegree_eq_zero_of_isUnit hPu)
  have hd_unit : IsUnit d := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg]
    exact Polynomial.isUnit_C.mpr (Ne.isUnit (fun h0 => hd_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg, h0, map_zero])))
  obtain ⟨u0, hu0⟩ := hd_unit
  let aF : F[X] := (↑u0⁻¹ : F[X]) * EuclideanDomain.gcdA fF gF
  let bF : F[X] := (↑u0⁻¹ : F[X]) * EuclideanDomain.gcdB fF gF
  have hbezF : aF * fF + bF * gF = 1 := by
    have hgcd : d = fF * EuclideanDomain.gcdA fF gF + gF * EuclideanDomain.gcdB fF gF :=
      EuclideanDomain.gcd_eq_gcd_ab fF gF
    dsimp only [aF, bF]
    calc (↑u0⁻¹ : F[X]) * EuclideanDomain.gcdA fF gF * fF +
          (↑u0⁻¹ : F[X]) * EuclideanDomain.gcdB fF gF * gF
        = (↑u0⁻¹ : F[X]) * (fF * EuclideanDomain.gcdA fF gF + gF * EuclideanDomain.gcdB fF gF) := by
          ring
      _ = (↑u0⁻¹ : F[X]) * d := by rw [← hgcd]
      _ = (↑u0⁻¹ : F[X]) * (u0 : F[X]) := by rw [hu0]
      _ = 1 := Units.inv_mul u0
  obtain ⟨c₁, U, hc₁, hU⟩ := exists_clear_denom_poly aF
  obtain ⟨c₂, V, hc₂, hV⟩ := exists_clear_denom_poly bF
  refine ⟨Polynomial.C c₂ * U, Polynomial.C c₁ * V, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  apply Polynomial.map_injective (algebraMap B F) (IsFractionRing.injective B F)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, map_mul]
  change Polynomial.C (algebraMap B F c₂) * U.map (algebraMap B (FractionRing B)) * fF +
      Polynomial.C (algebraMap B F c₁) * V.map (algebraMap B (FractionRing B)) * gF =
    Polynomial.C (algebraMap B F c₁ * algebraMap B F c₂)
  rw [hU, hV]
  calc Polynomial.C (algebraMap B F c₂) * (Polynomial.C (algebraMap B F c₁) * aF) * fF +
        Polynomial.C (algebraMap B F c₁) * (Polynomial.C (algebraMap B F c₂) * bF) * gF
      = Polynomial.C (algebraMap B F c₁ * algebraMap B F c₂) * (aF * fF + bF * gF) := by
        rw [map_mul]; ring
    _ = Polynomial.C (algebraMap B F c₁ * algebraMap B F c₂) := by rw [hbezF, mul_one]

end Alg1Proof

end FptCech

end

universe u

theorem solution : FptCech.PurityAffine3Alg1Bundle.{u} where
  IsPermRegular_empty := FptCech.IsPermRegular.empty
  IsPermRegular_mul_units := FptCech.IsPermRegular.mul_units
  IsPermRegular_of_domain_snoc2 := FptCech.IsPermRegular.of_domain_snoc2
  IsPermRegular_of_domain_snoc3 := FptCech.IsPermRegular.of_domain_snoc3
  natDegree_pos_of_irreducible := FptCech.natDegree_pos_of_irreducible
  irreducible_isCoprime_derivative := FptCech.irreducible_isCoprime_derivative
  exists_sqfreePart := FptCech.exists_sqfreePart
  monic_separable_split := FptCech.monic_separable_split
  exists_monic_lift_of_surjective := FptCech.exists_monic_lift_of_surjective
  exists_clear_denom_poly := FptCech.exists_clear_denom_poly
  exists_clear_denom_poly_monic := FptCech.exists_clear_denom_poly_monic
  isLocalization_polynomial_away := FptCech.isLocalization_polynomial_away
  bezout_elim_ufd := FptCech.bezout_elim_ufd
