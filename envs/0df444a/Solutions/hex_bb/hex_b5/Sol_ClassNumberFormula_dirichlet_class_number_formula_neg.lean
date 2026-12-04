-- Prove2me | solution 1 for ClassNumberFormula.dirichlet_class_number_formula_neg
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T19:27:37.802175+00:00
-- url     : https://prove2.me/submissions/488a374c-2c5b-4938-b1c8-b0d8e0022b1e

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
import Theorems.hex_35.hex_38.Thm_ClassNumberFormula_exists_quadratic_field_discr_eq_of_fundamental
import Theorems.hex_69.hex_bf.Thm_ClassNumberFormula_class_number_formula
import Theorems.hex_b3.hex_13.Thm_ClassNumberFormula_quadratic_dedekindZeta_eq_zeta_mul_L
import Theorems.hex_83.hex_5e.Thm_ClassNumberFormula_formClassNumber_eq_classNumber_neg
import Theorems.hex_21.hex_4a.Thm_ClassNumberFormula_exists_algEquiv_adjoinRoot_of_discr_eq
import Theorems.hex_f7.hex_67.Thm_ClassNumberFormula_quadratic_adjoinRoot_discr
import Theorems.hex_c4.hex_24.Thm_ClassNumberFormula_irreducible_X_sq_sub_C_of_squarefree
import Theorems.hex_7d.hex_fa.Thm_DirichletUnitTheorem_regulator_eq_one_of_rat_or_imaginary_quadratic
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula.AuxT

open Polynomial ClassNumberFormula

theorem root_sq (m : ℤ) : (AdjoinRoot.root (X ^ 2 - C (m : ℚ))) ^ 2
    = ((m : ℚ) : AdjoinRoot (X ^ 2 - C (m : ℚ))) := by
  have h := AdjoinRoot.mk_self (f := X ^ 2 - C (m : ℚ))
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  have h2 := sub_eq_zero.mp h
  rw [h2]

/-- If the totient of `n` is at most `2`, then `n ≤ 6`. -/
theorem le_six_of_totient_le_two (n : ℕ) (h : n.totient ≤ 2) : n ≤ 6 := by
  by_contra hn
  have hn7 : 7 ≤ n := by omega
  have hlast : n.Coprime (n - 1) := by
    have h1 : Nat.Coprime (n - 1) ((n - 1) + 1) := by simp
    rw [show n - 1 + 1 = n by omega] at h1
    exact h1.symm
  obtain ⟨c, hc1, hcn, hclt, hcop⟩ : ∃ c, c ≠ 1 ∧ c ≠ n - 1 ∧ c < n ∧ n.Coprime c := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
      · refine ⟨k + 1, by omega, by omega, by omega, ?_⟩
        rw [hk]
        refine Nat.Coprime.mul_left ?_ (by simp)
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      · refine ⟨k + 2, by omega, by omega, by omega, ?_⟩
        rw [hk]
        refine Nat.Coprime.mul_left ?_ ?_
        · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
        · rw [show k + 2 = 2 + k by ring, Nat.coprime_add_self_right]
          exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
    · refine ⟨2, by omega, by omega, by omega, ?_⟩
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
  have hsub : ({1, c, n - 1} : Finset ℕ) ⊆ (Finset.range n).filter n.Coprime := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hx with rfl | rfl | rfl
    · exact ⟨by omega, by simp⟩
    · exact ⟨hclt, hcop⟩
    · exact ⟨by omega, hlast⟩
  have hcard : ({1, c, n - 1} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hcn
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  have h3 := Finset.card_le_card hsub
  rw [hcard, ← Nat.totient_eq_card_coprime] at h3
  omega

section
variable (K : Type*) [Field K] [NumberField K]

/-- A quadratic field containing a square root of `n` is `ℚ(√n)`. -/
theorem nonempty_algEquiv_of_sq
    (hK : Module.finrank ℚ K = 2) (n : ℤ) [Fact (Irreducible (X ^ 2 - C (n : ℚ)))]
    (β : K) (hβ : β ^ 2 = (n : K)) :
    Nonempty (AdjoinRoot (X ^ 2 - C (n : ℚ)) ≃ₐ[ℚ] K) := by
  have hne : (X ^ 2 - C (n : ℚ)) ≠ 0 := (Fact.out : Irreducible (X ^ 2 - C (n : ℚ))).ne_zero
  have hev : aeval β (X ^ 2 - C (n : ℚ)) = 0 := by
    simp [hβ]
  let φ : AdjoinRoot (X ^ 2 - C (n : ℚ)) →ₐ[ℚ] K := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ K) β hev
  have hfd : FiniteDimensional ℚ (AdjoinRoot (X ^ 2 - C (n : ℚ))) :=
    (AdjoinRoot.powerBasis hne).finite
  have hfr : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (n : ℚ))) = Module.finrank ℚ K := by
    rw [hK, (AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) hfr).mp hinj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

/-- The discriminant of a quadratic field containing `√n`, `n` squarefree. -/
theorem discr_of_sq (hK : Module.finrank ℚ K = 2) (n : ℤ) (hn : Squarefree n) (hn1 : n ≠ 1)
    (β : K) (hβ : β ^ 2 = (n : K)) :
    NumberField.discr K = if n % 4 = 1 then n else 4 * n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have : Fact (Irreducible (X ^ 2 - C (n : ℚ))) :=
    ⟨irreducible_X_sq_sub_C_of_squarefree n hn hn0 hn1⟩
  obtain ⟨e⟩ := nonempty_algEquiv_of_sq K hK n β hβ
  rw [← quadratic_adjoinRoot_discr n hn hn0 hn1]
  exact (NumberField.discr_eq_discr_of_algEquiv _ e).symm

/-- A quadratic field of discriminant `quadDisc m` contains a square root of `m`. -/
theorem exists_sq_of_discr (hK : Module.finrank ℚ K = 2) (m : ℤ) (hm : Squarefree m) (hm1 : m ≠ 1)
    (hd : NumberField.discr K = quadDisc m) : ∃ r : K, r ^ 2 = (m : K) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have : Fact (Irreducible (X ^ 2 - C (m : ℚ))) :=
    ⟨irreducible_X_sq_sub_C_of_squarefree m hm hm0 hm1⟩
  obtain ⟨e⟩ := exists_algEquiv_adjoinRoot_of_discr_eq K hK m hm hm0 hm1 hd
  refine ⟨e.symm (AdjoinRoot.root _), ?_⟩
  rw [← map_pow, root_sq]
  have h1 := e.symm.commutes (m : ℚ)
  simp only [eq_ratCast, Rat.cast_intCast] at h1
  exact h1

open NumberField.Units in
/-- The number of roots of unity of a quadratic field: `4` for discriminant `-4`,
`6` for discriminant `-3`, and `2` otherwise. -/
theorem torsionOrder_quadratic (hK : Module.finrank ℚ K = 2) :
    torsionOrder K = formAutomorphCount (NumberField.discr K) := by
  -- a primitive root of unity of order `torsionOrder K`
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion K, orderOf μ = torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  replace hμ := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  set ζ : K := algebraMap (𝓞 K) K ((μ : (𝓞 K)ˣ) : 𝓞 K) with hζdef
  set w := torsionOrder K with hw
  have hwpos : 0 < w := torsionOrder_pos K
  have hφ : w.totient ≤ 2 := by
    rw [← Polynomial.natDegree_cyclotomic w ℚ, Polynomial.cyclotomic_eq_minpoly_rat hμ hwpos]
    exact hK ▸ minpoly.natDegree_le ζ
  have hw6 : w ≤ 6 := le_six_of_totient_le_two w hφ
  have h2w : 2 ∣ w := dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.neg_one 0 (by norm_num))
  -- discriminant -4 forces a primitive fourth root of unity
  have hi : NumberField.discr K = -4 → 4 ∣ w := by
    intro hd
    obtain ⟨r, hr⟩ := exists_sq_of_discr K hK (-1) (by simp)
      (by norm_num) (by rw [hd]; decide)
    have hr' : r ^ 2 = -1 := by simpa using hr
    have hprim : IsPrimitiveRoot r 4 := by
      refine IsPrimitiveRoot.mk_of_lt r (by norm_num) ?_ ?_
      · calc r ^ 4 = (r ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hr']; norm_num
      · intro l hl0 hl4 h
        interval_cases l
        · rw [pow_one] at h
          rw [h] at hr'
          norm_num at hr'
        · rw [hr'] at h
          norm_num at h
        · have h1 : r = -1 := by linear_combination r * hr' - h
          rw [h1] at hr'
          norm_num at hr'
    exact dvd_torsionOrder_of_isPrimitiveRoot hprim
  -- discriminant -3 forces a primitive sixth root of unity
  have hrho : NumberField.discr K = -3 → 6 ∣ w := by
    intro hd
    obtain ⟨r, hr⟩ := exists_sq_of_discr K hK (-3)
      (Int.squarefree_natAbs.mp (by simpa using Nat.prime_three.squarefree))
      (by norm_num) (by rw [hd]; decide)
    have hr' : r ^ 2 = -3 := by simpa using hr
    set z : K := (1 + r) / 2 with hz
    have hz2 : z ^ 2 = z - 1 := by
      rw [hz]
      linear_combination (1 / 4 : K) * hr'
    have hz3 : z ^ 3 = -1 := by linear_combination (z + 1) * hz2
    have hprim : IsPrimitiveRoot z 6 := by
      refine IsPrimitiveRoot.mk_of_lt z (by norm_num) ?_ ?_
      · calc z ^ 6 = (z ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hz3]; norm_num
      · intro l hl0 hl6 h
        interval_cases l
        · rw [pow_one] at h
          rw [h] at hz2
          norm_num at hz2
        · have h1 : z = 2 := by linear_combination h - hz2
          rw [h1] at hz2
          norm_num at hz2
        · rw [hz3] at h
          norm_num at h
        · have h1 : z = -1 := by linear_combination z * hz3 - h
          rw [h1] at hz2
          norm_num at hz2
        · have h1 : z = 0 := by linear_combination z ^ 2 * hz3 - h - hz2
          rw [h1] at hz2
          norm_num at hz2
    exact dvd_torsionOrder_of_isPrimitiveRoot hprim
  -- conversely, roots of unity of order 4 or 6 determine the discriminant
  have h4 : w = 4 → NumberField.discr K = -4 := by
    intro hw4
    rw [hw4] at hμ
    have h1 : ζ ^ 4 = 1 := hμ.pow_eq_one
    have h2 : ζ ^ 2 ≠ 1 := hμ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h3 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination h1
    have h5 : ζ ^ 2 = ((-1 : ℤ) : K) := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd (sub_eq_zero.mp h) h2
      · push_cast
        linear_combination h
    have := discr_of_sq K hK (-1) (by simp) (by norm_num) ζ h5
    rw [this]
    decide
  have h6 : w = 6 → NumberField.discr K = -3 := by
    intro hw6'
    rw [hw6'] at hμ
    have h1 : ζ ^ 6 = 1 := hμ.pow_eq_one
    have h2 : ζ ^ 2 ≠ 1 := hμ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h3 : ζ ^ 3 ≠ 1 := hμ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h4' : (ζ ^ 3 - 1) * ((ζ + 1) * (ζ ^ 2 - ζ + 1)) = 0 := by linear_combination h1
    have h5 : ζ ^ 2 - ζ + 1 = 0 := by
      rcases mul_eq_zero.mp h4' with h | h
      · exact absurd (sub_eq_zero.mp h) h3
      · rcases mul_eq_zero.mp h with h | h
        · exfalso
          apply h2
          have : ζ = -1 := by linear_combination h
          rw [this]; norm_num
        · exact h
    have h7 : (2 * ζ - 1) ^ 2 = ((-3 : ℤ) : K) := by
      push_cast
      linear_combination 4 * h5
    have := discr_of_sq K hK (-3)
      (Int.squarefree_natAbs.mp (by simpa using Nat.prime_three.squarefree)) (by norm_num) _ h7
    rw [this]
    decide
  obtain ⟨k, hk⟩ := h2w
  unfold formAutomorphCount
  split_ifs with c4 c3
  · have := hi c4
    omega
  · have := hrho c3
    omega
  · have hk3 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk3 with rfl | rfl | rfl
    · omega
    · exact absurd (h4 (by omega)) c4
    · exact absurd (h6 (by omega)) c3

end

end ClassNumberFormula.AuxT

open ClassNumberFormula ClassNumberFormula.AuxT in
theorem solution (d : ℤ) (hd : IsFundamentalDiscriminant d)
    (hneg : d < 0) [NeZero d.natAbs] (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    (formClassNumber d : ℂ) =
      ((formAutomorphCount d * Real.sqrt |(d : ℝ)| / (2 * π) : ℝ) : ℂ) * χ.LFunction 1 := by
  obtain ⟨K, instF, instN, hK, hdK, -, hpl⟩ := exists_quadratic_field_discr_eq_of_fundamental d hd
  subst hdK
  obtain ⟨hr, hc⟩ := hpl hneg
  have hh : formClassNumber (discr K) = classNumber K :=
    formClassNumber_eq_classNumber_neg (discr K) hd hneg K hK rfl
  obtain ⟨-, G, hGd, hG1, hGeq⟩ := class_number_formula K
  have hT := (quadratic_dedekindZeta_eq_zeta_mul_L K hK χ hχ).2
  have hlim : Tendsto (fun s : ℝ => G (s : ℂ)) (𝓝[>] 1) (𝓝 (G 1)) := by
    have h1 : Tendsto (fun s : ℝ => G (s : ℂ)) (𝓝 1) (𝓝 (G ((1 : ℝ) : ℂ))) :=
      (hGd.continuous.comp Complex.continuous_ofReal).tendsto 1
    rw [Complex.ofReal_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have heq : (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta K s) =ᶠ[𝓝[>] 1] fun s : ℝ => G (s : ℂ) := by
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    have hs1 : (1 : ℝ) < s := hs
    have hne : (s : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hs1.ne'
    show ((s : ℂ) - 1) * dedekindZeta K s = G (s : ℂ)
    rw [hGeq s (by simpa using hs1)]
    field_simp
  have hGL : G 1 = χ.LFunction 1 := tendsto_nhds_unique (hlim.congr' heq.symm) hT
  have hreg : regulator K = 1 :=
    DirichletUnitTheorem.regulator_eq_one_of_rat_or_imaginary_quadratic K
      (Or.inr ⟨hK, nrRealPlaces_eq_zero_iff.mp hr⟩)
  have hw : torsionOrder K = formAutomorphCount (discr K) := torsionOrder_quadratic K hK
  have hw0 : ((formAutomorphCount (discr K) : ℕ) : ℝ) ≠ 0 := by
    rw [← hw]
    exact_mod_cast (torsionOrder_pos K).ne'
  have hsq : Real.sqrt |((discr K : ℤ) : ℝ)| ≠ 0 := by
    apply Real.sqrt_ne_zero'.mpr
    apply abs_pos.mpr
    exact_mod_cast hneg.ne
  rw [← hGL, hG1, hr, hc, hreg, hw, hh, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  congr 1
  field_simp
