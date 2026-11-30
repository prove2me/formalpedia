-- Prove2me | solution 1 for ClassNumberFormula.chi_eq_neg_one_implies_inert
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T20:45:02.790977+00:00
-- url     : https://prove2.me/submissions/b679f4b5-97b0-4c4f-8ac2-7bf5bd9958d7

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField ClassNumberFormula

private lemma exists_quadratic_basis_discr (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    ∃ t n : ℤ, ∃ B : Module.Basis (Fin 2) ℤ (𝓞 K),
      B 0 = 1 ∧ (B 1) ^ 2 = (t : 𝓞 K) * B 1 - (n : 𝓞 K) ∧ discr K = t ^ 2 - 4 * n := by
  let b := NumberField.RingOfIntegers.basis K
  have hrank : Module.finrank ℤ (𝓞 K) = 2 := by
    rw [NumberField.RingOfIntegers.rank K, hK]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    simpa [Module.finrank_eq_card_basis b] using hrank
  let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let b2 : Module.Basis (Fin 2) ℤ (𝓞 K) := b.reindex eIdx
  have hdiscr_b2 : Algebra.discr ℤ b2 = discr K := by
    dsimp [b2, discr, b]
    rw [Module.Basis.coe_reindex]
    exact Algebra.discr_reindex ℤ b eIdx
  let c₀ : ℤ := b2.repr 1 0
  let c₁ : ℤ := b2.repr 1 1
  have h1_eq : (1 : 𝓞 K) = c₀ • b2 0 + c₁ • b2 1 := by
    have h := b2.sum_repr 1
    rw [Fin.sum_univ_two] at h
    exact h.symm
  have hgcd : Int.gcd c₀ c₁ = 1 := by
    let g : ℤ := (Int.gcd c₀ c₁ : ℤ)
    have hg0 : g ∣ c₀ := Int.gcd_dvd_left c₀ c₁
    have hg1 : g ∣ c₁ := Int.gcd_dvd_right c₀ c₁
    obtain ⟨c₀', hc₀⟩ := hg0
    obtain ⟨c₁', hc₁⟩ := hg1
    let w : 𝓞 K := c₀' • b2 0 + c₁' • b2 1
    have h1g : (1 : 𝓞 K) = algebraMap ℤ (𝓞 K) g * w := by
      calc (1 : 𝓞 K) = c₀ • b2 0 + c₁ • b2 1 := h1_eq
        _ = (g * c₀') • b2 0 + (g * c₁') • b2 1 := by rw [hc₀, hc₁]
        _ = g • (c₀' • b2 0 + c₁' • b2 1) := by module
        _ = algebraMap ℤ (𝓞 K) g * w := by rw [Algebra.smul_def]
    have hnorm : (1 : ℤ) = g ^ 2 * Algebra.norm ℤ w := by
      calc (1 : ℤ) = Algebra.norm ℤ (1 : 𝓞 K) := (map_one (Algebra.norm ℤ)).symm
        _ = Algebra.norm ℤ (algebraMap ℤ (𝓞 K) g * w) := by rw [← h1g]
        _ = Algebra.norm ℤ (algebraMap ℤ (𝓞 K) g) * Algebra.norm ℤ w := map_mul _ _ _
        _ = g ^ 2 * Algebra.norm ℤ w := by rw [Algebra.norm_algebraMap, hrank]
    have hdvd1 : g ^ 2 ∣ (1 : ℤ) := ⟨Algebra.norm ℤ w, hnorm⟩
    have hg_sq : g ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1) with hpos | hneg
      · exact hpos
      · have hnn : 0 ≤ g ^ 2 := sq_nonneg g
        omega
    have hg_nonneg : 0 ≤ g := Int.natCast_nonneg _
    have hg_one : g = 1 := by
      have hgt : g ≤ 1 := by
        by_contra h2
        have h2' : 2 ≤ g := by omega
        have h4 : 4 ≤ g * g := mul_le_mul h2' h2' (by omega) (by omega)
        rw [← sq] at h4
        omega
      by_cases hg0 : g = 0
      · simp [hg0] at hg_sq
      · omega
    dsimp [g] at hg_one
    exact_mod_cast hg_one
  obtain ⟨d₀, d₁, hbez⟩ : ∃ d₀ d₁ : ℤ, c₀ * d₁ - d₀ * c₁ = 1 := by
    refine ⟨-Int.gcdB c₀ c₁, Int.gcdA c₀ c₁, ?_⟩
    have h := Int.gcd_eq_gcd_ab c₀ c₁
    rw [hgcd] at h
    push_cast at h
    linarith
  let α : 𝓞 K := d₀ • b2 0 + d₁ • b2 1
  let f : 𝓞 K →ₗ[ℤ] 𝓞 K := b2.constr ℤ ![1, α]
  let g_lin : 𝓞 K →ₗ[ℤ] 𝓞 K := b2.constr ℤ ![d₁ • b2 0 - c₁ • b2 1, -d₀ • b2 0 + c₀ • b2 1]
  have h0 : d₁ • (1 : 𝓞 K) - c₁ • α = b2 0 := by
    rw [h1_eq]
    dsimp [α]
    have hc1 : d₁ * c₀ - c₁ * d₀ = 1 := by linarith
    calc d₁ • (c₀ • b2 0 + c₁ • b2 1) - c₁ • (d₀ • b2 0 + d₁ • b2 1)
        = (d₁ * c₀ - c₁ * d₀) • b2 0 + (d₁ * c₁ - c₁ * d₁) • b2 1 := by module
      _ = (1 : ℤ) • b2 0 + (0 : ℤ) • b2 1 := by rw [hc1, show d₁ * c₁ - c₁ * d₁ = 0 by ring]
      _ = b2 0 := by simp
  have h1 : (-d₀) • (1 : 𝓞 K) + c₀ • α = b2 1 := by
    rw [h1_eq]
    dsimp [α]
    have hc2 : -d₀ * c₁ + c₀ * d₁ = 1 := by linarith
    calc (-d₀) • (c₀ • b2 0 + c₁ • b2 1) + c₀ • (d₀ • b2 0 + d₁ • b2 1)
        = (-d₀ * c₀ + c₀ * d₀) • b2 0 + (-d₀ * c₁ + c₀ * d₁) • b2 1 := by module
      _ = (0 : ℤ) • b2 0 + (1 : ℤ) • b2 1 := by rw [show -d₀ * c₀ + c₀ * d₀ = 0 by ring, hc2]
      _ = b2 1 := by simp
  have hf0 : g_lin 1 = b2 0 := by
    rw [h1_eq]
    simp only [map_add, map_smul, g_lin, Module.Basis.constr_basis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hc3 : c₀ * d₁ - c₁ * d₀ = 1 := by linarith
    calc c₀ • (d₁ • b2 0 - c₁ • b2 1) + c₁ • (-d₀ • b2 0 + c₀ • b2 1)
        = (c₀ * d₁ - c₁ * d₀) • b2 0 + (-c₀ * c₁ + c₁ * c₀) • b2 1 := by module
      _ = (1 : ℤ) • b2 0 + (0 : ℤ) • b2 1 := by rw [hc3, show -c₀ * c₁ + c₁ * c₀ = 0 by ring]
      _ = b2 0 := by simp
  have hf1 : g_lin α = b2 1 := by
    dsimp [α]
    simp only [map_add, map_smul, g_lin, Module.Basis.constr_basis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hc4 : -d₀ * c₁ + d₁ * c₀ = 1 := by linarith
    calc d₀ • (d₁ • b2 0 - c₁ • b2 1) + d₁ • (-d₀ • b2 0 + c₀ • b2 1)
        = (d₀ * d₁ - d₁ * d₀) • b2 0 + (-d₀ * c₁ + d₁ * c₀) • b2 1 := by module
      _ = (0 : ℤ) • b2 0 + (1 : ℤ) • b2 1 := by rw [show d₀ * d₁ - d₁ * d₀ = 0 by ring, hc4]
      _ = b2 1 := by simp
  have hfg : ∀ x : 𝓞 K, f (g_lin x) = x := by
    intro x
    rw [← b2.sum_repr x, Fin.sum_univ_two]
    simp only [map_add, map_sub, map_smul, f, g_lin, Module.Basis.constr_basis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← h0, ← h1]
  have hgf : ∀ x : 𝓞 K, g_lin (f x) = x := by
    intro x
    rw [← b2.sum_repr x, Fin.sum_univ_two]
    simp only [map_add, map_smul, f, Module.Basis.constr_basis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hf0, hf1]
  let e : 𝓞 K ≃ₗ[ℤ] 𝓞 K := LinearEquiv.ofLinearMap f g_lin (LinearMap.ext hfg) (LinearMap.ext hgf)
  let B : Module.Basis (Fin 2) ℤ (𝓞 K) := b2.map e
  have hB0 : B 0 = 1 := by dsimp [B, e, f]; simp
  have hB1 : B 1 = α := by dsimp [B, e, f]; simp
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![c₀, d₀; c₁, d₁]
  have hvec : (B : Fin 2 → 𝓞 K) = Matrix.vecMul (b2 : Fin 2 → 𝓞 K) (P.map (algebraMap ℤ (𝓞 K))) := by
    funext j
    have h01 : j = 0 ∨ j = 1 := by
      rcases j with ⟨k, hk⟩
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp
    rcases h01 with rfl | rfl
    · rw [hB0, h1_eq, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      simp only [Matrix.map_apply, P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      simp [Algebra.smul_def, mul_comm]
    · rw [hB1, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      dsimp [α]
      simp only [P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      simp [Algebra.smul_def, mul_comm]
  have hP_det : P.det = 1 := by
    simp [P, Matrix.det_fin_two]
    exact hbez
  have hdiscr_B : Algebra.discr ℤ B = discr K := by
    rw [← hdiscr_b2, hvec, Algebra.discr_of_matrix_vecMul b2 P, hP_det, one_pow, one_mul]
  let t : ℤ := B.repr (α ^ 2) 1
  let n : ℤ := -B.repr (α ^ 2) 0
  have hα2 : α ^ 2 = (t : 𝓞 K) * α - (n : 𝓞 K) := by
    have h := B.sum_repr (α ^ 2)
    rw [Fin.sum_univ_two, hB0, hB1] at h
    calc α ^ 2 = B.repr (α ^ 2) 0 • (1 : 𝓞 K) + B.repr (α ^ 2) 1 • α := h.symm
      _ = (-n) • (1 : 𝓞 K) + t • α := by dsimp [t, n]; ring_nf
      _ = (t : 𝓞 K) * α - (n : 𝓞 K) := by simp [Algebra.smul_def]; ring
  have htr1 : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = 2 := by
    rw [← (algebraMap ℤ (𝓞 K)).map_one, Algebra.trace_algebraMap, hrank]
    simp
  have htrα : Algebra.trace ℤ (𝓞 K) α = t := by
    rw [Algebra.trace_eq_matrix_trace B α]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply]
    change (B.repr (α * B 0)) 0 + (B.repr (α * B 1)) 1 = t
    rw [hB0, hB1, mul_one]
    have h0 : B.repr α 0 = 0 := by rw [← hB1]; simp
    have h1_val : B.repr (α * α) 1 = t := by rw [← sq]
    rw [h0, h1_val, zero_add]
  have htrα2 : Algebra.trace ℤ (𝓞 K) (α ^ 2) = t ^ 2 - 2 * n := by
    have ht_smul : (t : 𝓞 K) * α = t • α := by simp [Algebra.smul_def]
    rw [hα2, ht_smul, map_sub, map_smul, htrα,
      show (n : 𝓞 K) = algebraMap ℤ (𝓞 K) n from rfl, Algebra.trace_algebraMap, hrank]
    simp
    ring
  have hdiscr_val : Algebra.discr ℤ B = t ^ 2 - 4 * n := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    change Algebra.trace ℤ (𝓞 K) (B 0 * B 0) * Algebra.trace ℤ (𝓞 K) (B 1 * B 1) -
      Algebra.trace ℤ (𝓞 K) (B 0 * B 1) * Algebra.trace ℤ (𝓞 K) (B 1 * B 0) = t ^ 2 - 4 * n
    simp only [hB0, hB1, one_mul, mul_one, ← sq, one_pow]
    rw [htr1, htrα, htrα2]
    ring
  exact ⟨t, n, B, hB0, by rw [hB1]; exact hα2, by rw [← hdiscr_B, hdiscr_val]⟩

private lemma absNorm_span_natCast_eq_sq (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
  rw [Ideal.absNorm_span_singleton,
    show (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K, hK]
  simp

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (hχp : χ p = -1) :
    ∃ 𝔓 : Ideal (𝓞 K), 𝔓.IsPrime ∧ Ideal.absNorm 𝔓 = p ^ 2 ∧
      Ideal.span {(p : 𝓞 K)} = 𝔓 := by
  obtain ⟨t, n, B, hB0, hα2, hdiscr⟩ := exists_quadratic_basis_discr K hK
  have hkron : kroneckerSymbol (discr K) p = -1 := by
    have h := hχ p
    rw [hχp] at h
    exact_mod_cast h.symm
  have hform : ∀ x y : ZMod p,
      x ^ 2 + (t : ZMod p) * x * y + (n : ZMod p) * y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      have hkron2 : ZMod.χ₈ (discr K : ZMod 8) = -1 := by
        unfold kroneckerSymbol kroneckerTwo at hkron
        norm_num [Nat.Prime.factorization_self Nat.prime_two] at hkron
        exact hkron
      have hχ8_imp : ∀ x : ZMod 8, ZMod.χ₈ x = -1 → x = 3 ∨ x = 5 := by decide
      have hd8 : (discr K : ZMod 8) = 3 ∨ (discr K : ZMod 8) = 5 := hχ8_imp _ hkron2
      have hd_mod8 : discr K % 8 = 3 ∨ discr K % 8 = 5 := by
        rcases hd8 with h3 | h5
        · left
          have hdvd : (8 : ℤ) ∣ discr K - 3 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [h3, sub_self])
          omega
        · right
          have hdvd : (8 : ℤ) ∣ discr K - 5 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [h5, sub_self])
          omega
      have htn : t % 2 = 1 ∧ n % 2 = 1 := by
        have ht01 : t % 2 = 0 ∨ t % 2 = 1 := by omega
        have hn01 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases ht01 with ht0 | ht1
        · obtain ⟨q, hq⟩ : ∃ q, t = 2 * q := ⟨t / 2, by omega⟩
          have hd_even : discr K = 4 * (q ^ 2 - n) := by rw [hdiscr, hq]; ring
          omega
        · obtain ⟨q, hq⟩ : ∃ q, t = 2 * q + 1 := ⟨t / 2, by omega⟩
          have hq8 : (q * (q + 1)) % 2 = 0 := by
            rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hq0 | hq1
            · rw [Int.mul_emod, hq0]; norm_num
            · rw [Int.mul_emod, show (q + 1) % 2 = 0 by omega]; norm_num
          rcases hn01 with hn0 | hn1
          · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
            obtain ⟨m, hm⟩ : ∃ m, q * (q + 1) = 2 * m := ⟨(q * (q + 1)) / 2, by omega⟩
            have hd_mod : discr K = 8 * (m - k) + 1 := by
              calc discr K = (2 * q + 1) ^ 2 - 4 * (2 * k) := by rw [hdiscr, hq, hk]
                _ = 4 * (q * (q + 1)) - 8 * k + 1 := by ring
                _ = 8 * (m - k) + 1 := by rw [hm]; ring
            omega
          · exact ⟨ht1, hn1⟩
      have ht_z : (t : ZMod 2) = 1 := by
        have h : ((t - 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (t - 1) 2).mpr (by omega)
        push_cast at h
        exact sub_eq_zero.mp h
      have hn_z : (n : ZMod 2) = 1 := by
        have h : ((n - 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - 1) 2).mpr (by omega)
        push_cast at h
        exact sub_eq_zero.mp h
      rw [ht_z, hn_z]
      decide
    · have : Fact p.Prime := ⟨hp⟩
      have hfac2 : p.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by
          intro h2p
          exact hp2 ((Nat.dvd_prime hp).mp h2p |>.resolve_left (by norm_num)).symm)
      have hleg : legendreSym p (discr K) = -1 := by
        unfold kroneckerSymbol at hkron
        simp only [if_neg hp.ne_zero, hfac2, pow_zero, one_mul, Nat.div_one] at hkron
        unfold jacobiSym at hkron
        simpa [Nat.primeFactorsList_prime hp] using hkron
      have hnsq : ¬ IsSquare ((discr K : ℤ) : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
      intro x y hxy
      have hsq_eq : (2 * x + (t : ZMod p) * y) ^ 2 = ((discr K : ℤ) : ZMod p) * y ^ 2 := by
        have hd_z : ((discr K : ℤ) : ZMod p) = (t : ZMod p) ^ 2 - 4 * (n : ZMod p) := by
          rw [hdiscr]; push_cast; ring
        rw [hd_z]
        linear_combination 4 * hxy
      have hy0 : y = 0 := by
        by_contra hy_ne
        apply hnsq
        refine ⟨(2 * x + (t : ZMod p) * y) * y⁻¹, ?_⟩
        have hy2 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy_ne
        calc ((discr K : ℤ) : ZMod p)
            = ((discr K : ℤ) : ZMod p) * (y * y⁻¹) ^ 2 := by rw [hy2, one_pow, mul_one]
          _ = (((discr K : ℤ) : ZMod p) * y ^ 2) * (y⁻¹) ^ 2 := by ring
          _ = (2 * x + (t : ZMod p) * y) ^ 2 * (y⁻¹) ^ 2 := by rw [hsq_eq]
          _ = ((2 * x + (t : ZMod p) * y) * y⁻¹) * ((2 * x + (t : ZMod p) * y) * y⁻¹) := by ring
      have hx0 : x = 0 := by
        rw [hy0] at hxy
        have : x ^ 2 = 0 := by simpa using hxy
        exact sq_eq_zero_iff.mp this
      exact ⟨hx0, hy0⟩
  have hnorm_eq : ∀ x : 𝓞 K,
      Algebra.norm ℤ x = (B.repr x 0) ^ 2 + t * B.repr x 0 * B.repr x 1 + n * (B.repr x 1) ^ 2 := by
    intro x
    rw [Algebra.norm_eq_matrix_det B x, Matrix.det_fin_two]
    simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    let a₀ := B.repr x 0
    let a₁ := B.repr x 1
    have hx : x = a₀ • (1 : 𝓞 K) + a₁ • B 1 := by
      have h := B.sum_repr x
      rw [Fin.sum_univ_two, hB0] at h
      exact h.symm
    have hx0 : B.repr (x * B 0) 0 = a₀ ∧ B.repr (x * B 0) 1 = a₁ := by
      rw [hB0, mul_one]; exact ⟨rfl, rfl⟩
    have hx1 : x * B 1 = (-a₁ * n) • B 0 + (a₀ + a₁ * t) • B 1 := by
      rw [hx]
      have hmul : (a₀ • (1 : 𝓞 K) + a₁ • B 1) * B 1 = a₀ • B 1 + a₁ • (B 1) ^ 2 := by
        simp only [Algebra.smul_def, eq_intCast]; ring
      rw [hmul, hα2, hB0]
      simp only [Algebra.smul_def, eq_intCast]; push_cast; ring
    have h10 : B.repr (x * B 1) 0 = -a₁ * n := by
      rw [hx1, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        B.repr_self, B.repr_self]; simp
    have h11 : B.repr (x * B 1) 1 = a₀ + a₁ * t := by
      rw [hx1, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        B.repr_self, B.repr_self]; simp
    change B.repr (x * B 0) 0 * B.repr (x * B 1) 1 - B.repr (x * B 1) 0 * B.repr (x * B 0) 1 =
      a₀ ^ 2 + t * a₀ * a₁ + n * a₁ ^ 2
    rw [hx0.1, hx0.2, h10, h11]
    ring
  let 𝔓 : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hmem_iff : ∀ x : 𝓞 K, x ∈ 𝔓 ↔ (p : ℤ) ∣ B.repr x 0 ∧ (p : ℤ) ∣ B.repr x 1 := by
    intro x
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      have h0 : B.repr ((p : 𝓞 K) * z) 0 = (p : ℤ) * B.repr z 0 := by
        have : (p : 𝓞 K) * z = (p : ℤ) • z := by simp [Algebra.smul_def]
        rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h1 : B.repr ((p : 𝓞 K) * z) 1 = (p : ℤ) * B.repr z 1 := by
        have : (p : 𝓞 K) * z = (p : ℤ) • z := by simp [Algebra.smul_def]
        rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact ⟨⟨B.repr z 0, h0⟩, ⟨B.repr z 1, h1⟩⟩
    · rintro ⟨⟨q₀, hq₀⟩, ⟨q₁, hq₁⟩⟩
      refine ⟨q₀ • B 0 + q₁ • B 1, ?_⟩
      have hx := (B.sum_repr x).symm
      rw [Fin.sum_univ_two, hq₀, hq₁] at hx
      calc x = ((p : ℤ) * q₀) • B 0 + ((p : ℤ) * q₁) • B 1 := hx
        _ = (p : 𝓞 K) * (q₀ • B 0 + q₁ • B 1) := by
          simp only [Algebra.smul_def]; push_cast; ring
  have h𝔓_prime : 𝔓.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      rw [Ideal.eq_top_iff_one, hmem_iff] at htop
      have h10 : B.repr (1 : 𝓞 K) 0 = 1 := by rw [← hB0, B.repr_self]; simp
      rw [h10] at htop
      have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) htop.1
      have := hp.two_le
      omega
    · intro x y hxy
      rw [Ideal.mem_span_singleton] at hxy
      rcases hxy with ⟨z, hz⟩
      have hdvd_norm : (p : ℤ) ∣ Algebra.norm ℤ x * Algebra.norm ℤ y := by
        have hn := congrArg (Algebra.norm ℤ) hz
        rw [map_mul, map_mul, show (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) by simp,
          Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K, hK] at hn
        exact ⟨(p : ℤ) * Algebra.norm ℤ z, by rw [hn]; ring⟩
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have aux : ∀ w : 𝓞 K, (p : ℤ) ∣ Algebra.norm ℤ w → w ∈ 𝔓 := by
        intro w hw
        rw [hnorm_eq w] at hw
        have hwz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hw
        push_cast at hwz
        have hxy0 := hform (B.repr w 0 : ZMod p) (B.repr w 1 : ZMod p) hwz
        rw [hmem_iff]
        exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hxy0.1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hxy0.2⟩
      rcases hp_int.dvd_or_dvd hdvd_norm with hpx | hpy
      · exact Or.inl (aux x hpx)
      · exact Or.inr (aux y hpy)
  exact ⟨𝔓, h𝔓_prime, absNorm_span_natCast_eq_sq K hK p, rfl⟩
