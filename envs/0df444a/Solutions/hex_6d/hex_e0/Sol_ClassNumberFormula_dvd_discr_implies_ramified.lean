-- Prove2me | solution 1 for ClassNumberFormula.dvd_discr_implies_ramified
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T20:45:01.282733+00:00
-- url     : https://prove2.me/submissions/a59f37d5-eb81-406a-814a-a1731031923e

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField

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

private lemma not_odd_prime_sq_dvd_quad (K : Type*) [Field K] [NumberField K]
    (t n : ℤ) (B : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hB0 : B 0 = 1) (hα2 : (B 1) ^ 2 = (t : 𝓞 K) * B 1 - (n : 𝓞 K))
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ((p : ℤ) ^ 2 ∣ t ^ 2 - 4 * n) := by
  rintro ⟨k, hk⟩
  let α : 𝓞 K := B 1
  let β : K := (2 * (α : K) - (t : K)) / (p : K)
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hαK : (α : K) ^ 2 = (t : K) * (α : K) - (n : K) := by
    have h := congrArg (algebraMap (𝓞 K) K) hα2
    simpa [α, map_pow, map_sub, map_mul, map_intCast] using h
  have hβ2 : β ^ 2 = (k : K) := by
    have hp2K : ((p : K) ^ 2) ≠ 0 := pow_ne_zero 2 hpK
    dsimp [β]
    rw [div_pow, div_eq_iff hp2K]
    have hdiscrK : (t : K) ^ 2 - 4 * (n : K) = (p : K) ^ 2 * (k : K) := by exact_mod_cast hk
    calc (2 * (α : K) - (t : K)) ^ 2
        = 4 * (α : K) ^ 2 - 4 * (t : K) * (α : K) + (t : K) ^ 2 := by ring
      _ = 4 * ((t : K) * (α : K) - (n : K)) - 4 * (t : K) * (α : K) + (t : K) ^ 2 := by rw [hαK]
      _ = (t : K) ^ 2 - 4 * (n : K) := by ring
      _ = (k : K) * (p : K) ^ 2 := by rw [hdiscrK]; ring
  have hβ_int : IsIntegral ℤ β := ⟨Polynomial.X ^ 2 - Polynomial.C k,
    Polynomial.monic_X_pow_sub_C k (by norm_num), by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_intCast, hβ2, sub_self]⟩
  let β' : 𝓞 K := ⟨β, hβ_int⟩
  have hpβ' : (p : 𝓞 K) * β' = 2 * α - (t : 𝓞 K) := by
    apply Subtype.ext
    change (p : K) * β = 2 * (α : K) - (t : K)
    dsimp [β]
    field_simp [hpK]
  have hv : (p : ℤ) * B.repr β' 1 = 2 := by
    have h := congrArg (fun x => B.repr x 1) hpβ'
    have hlhs : B.repr ((p : 𝓞 K) * β') 1 = (p : ℤ) * B.repr β' 1 := by
      have : (p : 𝓞 K) * β' = (p : ℤ) • β' := by simp [Algebra.smul_def]
      rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hrhs : B.repr (2 * α - (t : 𝓞 K)) 1 = 2 := by
      have h2α : (2 : 𝓞 K) * α = (2 : ℤ) • B 1 := by simp [α, Algebra.smul_def]
      have ht0 : (t : 𝓞 K) = t • B 0 := by rw [hB0]; simp [Algebra.smul_def]
      rw [map_sub, h2α, ht0, map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, B.repr_self, B.repr_self]
      simp
    linarith
  have hp_dvd_2 : p ∣ 2 := by
    have : (p : ℤ) ∣ 2 := ⟨B.repr β' 1, hv.symm⟩
    exact_mod_cast this
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp_dvd_2 |>.resolve_left hp.ne_one)

private noncomputable def evalRootHom (K : Type*) [Field K] [NumberField K]
    (t n : ℤ) (B : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hB0 : B 0 = 1) (hα2 : (B 1) ^ 2 = (t : 𝓞 K) * B 1 - (n : 𝓞 K))
    (p : ℕ) [Fact p.Prime] (r₀ : ℤ)
    (hroot : ((r₀ : ZMod p) ^ 2 - (t : ZMod p) * (r₀ : ZMod p) + (n : ZMod p)) = 0) :
    𝓞 K →+* ZMod p where
  toFun x := ((B.repr x 0 + r₀ * B.repr x 1 : ℤ) : ZMod p)
  map_one' := by
    have h10 : B.repr (1 : 𝓞 K) 0 = 1 := by rw [← hB0, B.repr_self]; simp
    have h11 : B.repr (1 : 𝓞 K) 1 = 0 := by rw [← hB0, B.repr_self]; simp
    rw [h10, h11]
    simp
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply]
    push_cast
    ring
  map_mul' x y := by
    let α := B 1
    let a₀ := B.repr x 0
    let a₁ := B.repr x 1
    let b₀ := B.repr y 0
    let b₁ := B.repr y 1
    have hx : x = a₀ • 1 + a₁ • α := by
      have h := B.sum_repr x
      rw [Fin.sum_univ_two, hB0] at h
      exact h.symm
    have hy : y = b₀ • 1 + b₁ • α := by
      have h := B.sum_repr y
      rw [Fin.sum_univ_two, hB0] at h
      exact h.symm
    have hxy : x * y = (a₀ * b₀ - a₁ * b₁ * n) • B 0 + (a₀ * b₁ + a₁ * b₀ + a₁ * b₁ * t) • B 1 := by
      rw [hx, hy, hB0]
      have hmul : (a₀ • (1 : 𝓞 K) + a₁ • α) * (b₀ • (1 : 𝓞 K) + b₁ • α) =
          (a₀ * b₀) • (1 : 𝓞 K) + (a₀ * b₁ + a₁ * b₀) • α + (a₁ * b₁) • α ^ 2 := by
        simp only [Algebra.smul_def, eq_intCast]
        push_cast
        ring
      rw [hmul, show (α : 𝓞 K) ^ 2 = (t : 𝓞 K) * α - (n : 𝓞 K) from hα2]
      dsimp [α]
      simp only [Algebra.smul_def, eq_intCast]
      push_cast
      ring
    have hc0 : B.repr (x * y) 0 = a₀ * b₀ - a₁ * b₁ * n := by
      rw [hxy, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        B.repr_self, B.repr_self]
      simp
    have hc1 : B.repr (x * y) 1 = a₀ * b₁ + a₁ * b₀ + a₁ * b₁ * t := by
      rw [hxy, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        B.repr_self, B.repr_self]
      simp
    rw [hc0, hc1]
    push_cast
    linear_combination -(a₁ : ZMod p) * (b₁ : ZMod p) * hroot

private lemma ker_evalRootHom (K : Type*) [Field K] [NumberField K]
    (t n : ℤ) (B : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hB0 : B 0 = 1) (hα2 : (B 1) ^ 2 = (t : 𝓞 K) * B 1 - (n : 𝓞 K))
    (p : ℕ) [Fact p.Prime] (r₀ : ℤ)
    (hroot : ((r₀ : ZMod p) ^ 2 - (t : ZMod p) * (r₀ : ZMod p) + (n : ZMod p)) = 0) :
    RingHom.ker (evalRootHom K t n B hB0 hα2 p r₀ hroot) =
      Ideal.span {(p : 𝓞 K), B 1 - (r₀ : 𝓞 K)} := by
  let ψ := evalRootHom K t n B hB0 hα2 p r₀ hroot
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hzero : ((B.repr x 0 + r₀ * B.repr x 1 : ℤ) : ZMod p) = 0 := hx
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    have hx_eq : x = (k : 𝓞 K) * (p : 𝓞 K) + (B.repr x 1 : 𝓞 K) * (B 1 - (r₀ : 𝓞 K)) := by
      have hrepr : x = B.repr x 0 • (1 : 𝓞 K) + B.repr x 1 • B 1 := by
        have h := B.sum_repr x
        rw [Fin.sum_univ_two, hB0] at h
        exact h.symm
      have h0_eq : B.repr x 0 = p * k - r₀ * B.repr x 1 := by linarith
      calc x = B.repr x 0 • (1 : 𝓞 K) + B.repr x 1 • B 1 := hrepr
        _ = (p * k - r₀ * B.repr x 1) • (1 : 𝓞 K) + B.repr x 1 • B 1 := by rw [h0_eq]
        _ = (k : 𝓞 K) * (p : 𝓞 K) + (B.repr x 1 : 𝓞 K) * (B 1 - (r₀ : 𝓞 K)) := by
          simp only [Algebra.smul_def, eq_intCast]
          push_cast
          ring
    rw [hx_eq]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · change ψ (p : 𝓞 K) = 0
      rw [map_natCast, ZMod.natCast_self]
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      change ψ (B 1 - (r₀ : 𝓞 K)) = 0
      have h10 : B.repr (B 1) 0 = 0 := by rw [B.repr_self]; simp
      have h11 : B.repr (B 1) 1 = 1 := by rw [B.repr_self]; simp
      have hr0 : B.repr (r₀ : 𝓞 K) 0 = r₀ := by
        have : (r₀ : 𝓞 K) = r₀ • B 0 := by rw [hB0]; simp [Algebra.smul_def]
        rw [this, map_smul, Finsupp.smul_apply, B.repr_self]; simp
      have hr1 : B.repr (r₀ : 𝓞 K) 1 = 0 := by
        have : (r₀ : 𝓞 K) = r₀ • B 0 := by rw [hB0]; simp [Algebra.smul_def]
        rw [this, map_smul, Finsupp.smul_apply, B.repr_self]; simp
      change ((B.repr (B 1 - (r₀ : 𝓞 K)) 0 + r₀ * B.repr (B 1 - (r₀ : 𝓞 K)) 1 : ℤ) : ZMod p) = 0
      rw [map_sub, Finsupp.sub_apply, Finsupp.sub_apply, h10, h11, hr0, hr1]
      simp

private lemma absNorm_span_natCast_eq_sq (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
  rw [Ideal.absNorm_span_singleton,
    show (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K, hK]
  simp

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (p : ℕ) (hp : p.Prime) (hdvd : (p : ℤ) ∣ discr K) :
    ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ Ideal.absNorm 𝔭 = p ∧
      Ideal.span {(p : 𝓞 K)} = 𝔭 ^ 2 := by
  obtain ⟨t, n, B, hB0, hα2, hdiscr⟩ := exists_quadratic_basis_discr K hK
  rw [hdiscr] at hdvd
  have hex : ∃ r₀ a b : ℤ,
      t - 2 * r₀ = (p : ℤ) * a ∧ r₀ ^ 2 - t * r₀ + n = (p : ℤ) * b ∧ ¬ ((p : ℤ) ∣ b) := by
    by_cases hp2 : p = 2
    · subst hp2
      have ht_even : t % 2 = 0 := by
        have h2t : (2 : ℤ) ∣ t * t := by
          obtain ⟨q, hq⟩ := hdvd
          rw [sq] at hq
          push_cast at hq
          exact ⟨q + 2 * n, by linarith⟩
        rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨q, rfl⟩ : ∃ q, t = 2 * q + 1 := ⟨t / 2, by omega⟩
          have : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 := by ring
          omega
      let s : ℤ := t / 2
      have hts : t = 2 * s := by omega
      let m : ℤ := s ^ 2 - n
      have hm_mod : m % 4 = 2 ∨ m % 4 = 3 := by
        let α : 𝓞 K := B 1
        have hαK : (α : K) ^ 2 = (t : K) * (α : K) - (n : K) := by
          have h := congrArg (algebraMap (𝓞 K) K) hα2
          simpa [α, map_pow, map_sub, map_mul, map_intCast] using h
        have h_not_2v1 : ∀ β' : 𝓞 K,
            (2 : 𝓞 K) * β' = α - (s : 𝓞 K) ∨ (2 : 𝓞 K) * β' = α - (s : 𝓞 K) + 1 → False := by
          intro β' hβ'
          have hv : (2 : ℤ) * B.repr β' 1 = 1 := by
            have hlhs : B.repr ((2 : 𝓞 K) * β') 1 = (2 : ℤ) * B.repr β' 1 := by
              have : (2 : 𝓞 K) * β' = (2 : ℤ) • β' := by simp [Algebra.smul_def]
              rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
            have hα1 : B.repr α 1 = 1 := by simp [α]
            have hs1 : B.repr (s : 𝓞 K) 1 = 0 := by
              have : (s : 𝓞 K) = s • B 0 := by rw [hB0]; simp [Algebra.smul_def]
              rw [this, map_smul, Finsupp.smul_apply, B.repr_self]; simp
            have h11 : B.repr (1 : 𝓞 K) 1 = 0 := by
              rw [← hB0, B.repr_self]; simp
            rcases hβ' with heq | heq <;>
              have hr := congrArg (fun x => B.repr x 1) heq <;>
              simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at hr <;>
              linarith
          omega
        have hm0 : m % 4 ≠ 0 := by
          intro h0m
          have hmk : m = 4 * (m / 4) := by omega
          let k : ℤ := m / 4
          let β : K := ((α : K) - (s : K)) / 2
          have hβ2 : β ^ 2 = (k : K) := by
            dsimp [β]
            rw [div_pow, div_eq_iff (by norm_num : (2 : K) ^ 2 ≠ 0)]
            have htK : (t : K) = 2 * (s : K) := by exact_mod_cast hts
            have hnK : (n : K) = (s : K) ^ 2 - 4 * (k : K) := by
              have : n = s ^ 2 - 4 * k := by linarith [show m = s ^ 2 - n from rfl, hmk]
              exact_mod_cast this
            calc ((α : K) - (s : K)) ^ 2
                = (α : K) ^ 2 - 2 * (s : K) * (α : K) + (s : K) ^ 2 := by ring
              _ = (t : K) * (α : K) - (n : K) - 2 * (s : K) * (α : K) + (s : K) ^ 2 := by rw [hαK]
              _ = (k : K) * 2 ^ 2 := by rw [htK, hnK]; ring
          have hβ_int : IsIntegral ℤ β := ⟨Polynomial.X ^ 2 - Polynomial.C k,
            Polynomial.monic_X_pow_sub_C k (by norm_num), by
              rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_intCast, hβ2, sub_self]⟩
          apply h_not_2v1 ⟨β, hβ_int⟩ (Or.inl ?_)
          apply Subtype.ext
          change (2 : K) * β = (α : K) - (s : K)
          dsimp [β]; ring
        have hm1 : m % 4 ≠ 1 := by
          intro h1m
          have hmk : m = 4 * (m / 4) + 1 := by omega
          let k : ℤ := m / 4
          let β : K := ((α : K) - (s : K) + 1) / 2
          have hβ2 : β ^ 2 - β = (k : K) := by
            have htK : (t : K) = 2 * (s : K) := by exact_mod_cast hts
            have hnK : (n : K) = (s : K) ^ 2 - (4 * (k : K) + 1) := by
              have : n = s ^ 2 - (4 * k + 1) := by linarith [show m = s ^ 2 - n from rfl, hmk]
              exact_mod_cast this
            have h4 : 4 * (β ^ 2 - β) = 4 * (k : K) := by
              dsimp [β]
              calc 4 * ((((α : K) - (s : K) + 1) / 2) ^ 2 - ((α : K) - (s : K) + 1) / 2)
                  = (α : K) ^ 2 - 2 * (s : K) * (α : K) + (s : K) ^ 2 - 1 := by ring
                _ = 4 * (k : K) := by rw [hαK, htK, hnK]; ring
            exact mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) h4
          have hβ_int : IsIntegral ℤ β := by
            refine ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C k), ?_, ?_⟩
            · apply Polynomial.monic_X_pow_sub
              have hdeg : (Polynomial.X + Polynomial.C k : Polynomial ℤ).degree ≤ 1 := by compute_degree!
              exact lt_of_le_of_lt hdeg (by norm_num)
            · rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
                Polynomial.eval₂_X, Polynomial.eval₂_C, eq_intCast]
              linear_combination hβ2
          apply h_not_2v1 ⟨β, hβ_int⟩ (Or.inr ?_)
          apply Subtype.ext
          change (2 : K) * β = (α : K) - (s : K) + 1
          dsimp [β]; ring
        omega
      let r₀ : ℤ := n % 2
      let a : ℤ := s - r₀
      have ha : t - 2 * r₀ = (2 : ℕ) * a := by
        dsimp [a]; rw [hts]; ring
      have hev : (2 : ℤ) ∣ r₀ ^ 2 - t * r₀ + n := by
        rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn0 | hn1
        · have hr0 : r₀ = 0 := by dsimp [r₀]; omega
          rw [hr0]
          exact ⟨n / 2, by omega⟩
        · have hr0 : r₀ = 1 := by dsimp [r₀]; omega
          rw [hr0, hts]
          exact ⟨-s + (n + 1) / 2, by omega⟩
      obtain ⟨b, hb⟩ := hev
      have hb_ndvd : ¬ ((2 : ℤ) ∣ b) := by
        rintro ⟨b', rfl⟩
        have hm_eq : m = a ^ 2 - 4 * b' := by
          calc m = s ^ 2 - n := rfl
            _ = (s - r₀) ^ 2 - (r₀ ^ 2 - 2 * s * r₀ + n) := by ring
            _ = a ^ 2 - 4 * b' := by rw [← hts, hb]; dsimp [a]; ring
        rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha1
        · obtain ⟨q, hq⟩ : ∃ q, a = 2 * q := ⟨a / 2, by omega⟩
          have : m = 4 * (q ^ 2 - b') := by rw [hm_eq, hq]; ring
          omega
        · obtain ⟨q, hq⟩ : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩
          have : m = 4 * (q ^ 2 + q - b') + 1 := by rw [hm_eq, hq]; ring
          omega
      exact ⟨r₀, a, b, ha, hb, hb_ndvd⟩
    · have : Fact p.Prime := ⟨hp⟩
      have h2z : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hp2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp2dvd |>.resolve_left hp.ne_one)
      let rz : ZMod p := (t : ZMod p) * (2 : ZMod p)⁻¹
      let r₀ : ℤ := (rz.val : ℤ)
      have hr₀z : (r₀ : ZMod p) = rz := by simp [r₀]
      have ha_mod : ((t - 2 * r₀ : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [hr₀z]
        dsimp [rz]
        have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2z
        calc (t : ZMod p) - 2 * ((t : ZMod p) * (2 : ZMod p)⁻¹)
            = (t : ZMod p) - (t : ZMod p) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          _ = 0 := by rw [hinv, mul_one, sub_self]
      obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha_mod
      have hdiscr_mod : ((t ^ 2 - 4 * n : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      have h4b_mod : (4 : ZMod p) * ((r₀ ^ 2 - t * r₀ + n : ℤ) : ZMod p) = 0 := by
        have hid : ((4 * (r₀ ^ 2 - t * r₀ + n) : ℤ) : ZMod p) =
            ((t - 2 * r₀ : ℤ) : ZMod p) ^ 2 - ((t ^ 2 - 4 * n : ℤ) : ZMod p) := by
          push_cast; ring
        have h4 : ((4 * (r₀ ^ 2 - t * r₀ + n) : ℤ) : ZMod p) = 0 := by
          rw [hid, ha_mod, hdiscr_mod]; ring
        simpa [Int.cast_mul] using h4
      have h4z : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = (2 : ZMod p) * (2 : ZMod p) by norm_num]
        exact mul_ne_zero h2z h2z
      have hb_mod : ((r₀ ^ 2 - t * r₀ + n : ℤ) : ZMod p) = 0 :=
        (mul_eq_zero.mp h4b_mod).resolve_left h4z
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb_mod
      have hb_ndvd : ¬ ((p : ℤ) ∣ b) := by
        rintro ⟨b', rfl⟩
        have hsq_dvd : (p : ℤ) ^ 2 ∣ t ^ 2 - 4 * n := by
          have hid : t ^ 2 - 4 * n = (t - 2 * r₀) ^ 2 - 4 * (r₀ ^ 2 - t * r₀ + n) := by ring
          rw [hid, ha, hb]
          exact ⟨a ^ 2 - 4 * b', by ring⟩
        exact not_odd_prime_sq_dvd_quad K t n B hB0 hα2 p hp hp2 hsq_dvd
      exact ⟨r₀, a, b, ha, hb, hb_ndvd⟩
  obtain ⟨r₀, a, b, ha, hb, hb_ndvd⟩ := hex
  have : Fact p.Prime := ⟨hp⟩
  have hroot : ((r₀ : ZMod p) ^ 2 - (t : ZMod p) * (r₀ : ZMod p) + (n : ZMod p)) = 0 := by
    rw [show (r₀ : ZMod p) ^ 2 - (t : ZMod p) * (r₀ : ZMod p) + (n : ZMod p) =
      ((r₀ ^ 2 - t * r₀ + n : ℤ) : ZMod p) by push_cast; ring, hb]
    simp
  let β : 𝓞 K := B 1 - (r₀ : 𝓞 K)
  let 𝔭 : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), β}
  have hker := ker_evalRootHom K t n B hB0 hα2 p r₀ hroot
  have h𝔭_prime : 𝔭.IsPrime := by
    dsimp [𝔭, β]
    rw [← hker]
    exact RingHom.ker_isPrime _
  have hβ2 : β ^ 2 = (p : 𝓞 K) * ((a : 𝓞 K) * β - (b : 𝓞 K)) := by
    have ha' : (t : 𝓞 K) - 2 * (r₀ : 𝓞 K) = (p : 𝓞 K) * (a : 𝓞 K) := by exact_mod_cast ha
    have hb' : (r₀ : 𝓞 K) ^ 2 - (t : 𝓞 K) * (r₀ : 𝓞 K) + (n : 𝓞 K) = (p : 𝓞 K) * (b : 𝓞 K) := by
      exact_mod_cast hb
    dsimp [β]
    calc (B 1 - (r₀ : 𝓞 K)) ^ 2
        = (B 1) ^ 2 - 2 * (r₀ : 𝓞 K) * B 1 + (r₀ : 𝓞 K) ^ 2 := by ring
      _ = ((t : 𝓞 K) * B 1 - (n : 𝓞 K)) - 2 * (r₀ : 𝓞 K) * B 1 + (r₀ : 𝓞 K) ^ 2 := by rw [hα2]
      _ = ((t : 𝓞 K) - 2 * (r₀ : 𝓞 K)) * (B 1 - (r₀ : 𝓞 K)) -
            ((r₀ : 𝓞 K) ^ 2 - (t : 𝓞 K) * (r₀ : 𝓞 K) + (n : 𝓞 K)) := by ring
      _ = (p : 𝓞 K) * ((a : 𝓞 K) * (B 1 - (r₀ : 𝓞 K)) - (b : 𝓞 K)) := by
        rw [ha', hb']; ring
  have hspan_eq : Ideal.span {(p : 𝓞 K)} = 𝔭 ^ 2 := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      have hp2_mem : ((p : 𝓞 K) * (p : 𝓞 K)) ∈ 𝔭 ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert _ _))
      have hpβ_mem : ((p : 𝓞 K) * β) ∈ 𝔭 ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hβ2_mem : (β * β) ∈ 𝔭 ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hpb_eq : (p : 𝓞 K) * (b : 𝓞 K) = (a : 𝓞 K) * ((p : 𝓞 K) * β) - β * β := by
        rw [← sq, hβ2]; ring
      have hpb_mem : (p : 𝓞 K) * (b : 𝓞 K) ∈ 𝔭 ^ 2 := by
        rw [hpb_eq]
        exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hpβ_mem) hβ2_mem
      have hgcd : Int.gcd (p : ℤ) b = 1 := by
        have hg_dvd_p : Int.gcd (p : ℤ) b ∣ p := by
          have := Int.gcd_dvd_left (p : ℤ) b
          exact Int.natCast_dvd.mp (by simpa using this)
        rcases (Nat.dvd_prime hp).mp hg_dvd_p with h1 | hgp
        · exact h1
        · exfalso
          have hpb : (p : ℤ) ∣ b := by
            have := Int.gcd_dvd_right (p : ℤ) b
            rwa [hgp] at this
          exact hb_ndvd hpb
      have hbez := Int.gcd_eq_gcd_ab (p : ℤ) b
      rw [hgcd] at hbez
      have hp_comb : (p : 𝓞 K) = (Int.gcdA (p : ℤ) b : 𝓞 K) * ((p : 𝓞 K) * (p : 𝓞 K)) +
          (Int.gcdB (p : ℤ) b : 𝓞 K) * ((p : 𝓞 K) * (b : 𝓞 K)) := by
        have h' : ((1 : ℤ) : 𝓞 K) = ((p : ℤ) : 𝓞 K) * (Int.gcdA (p : ℤ) b : 𝓞 K) +
            (b : 𝓞 K) * (Int.gcdB (p : ℤ) b : 𝓞 K) := by
          exact_mod_cast hbez
        calc (p : 𝓞 K) = (p : 𝓞 K) * ((1 : ℤ) : 𝓞 K) := by simp
          _ = (p : 𝓞 K) * (((p : ℤ) : 𝓞 K) * (Int.gcdA (p : ℤ) b : 𝓞 K) +
                (b : 𝓞 K) * (Int.gcdB (p : ℤ) b : 𝓞 K)) := by rw [h']
          _ = (Int.gcdA (p : ℤ) b : 𝓞 K) * ((p : 𝓞 K) * (p : 𝓞 K)) +
                (Int.gcdB (p : ℤ) b : 𝓞 K) * ((p : 𝓞 K) * (b : 𝓞 K)) := by simp; ring
      rw [hp_comb]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp2_mem) (Ideal.mul_mem_left _ _ hpb_mem)
    · rw [sq, Ideal.span_mul_span, Ideal.span_le]
      intro z hz
      rw [Set.mem_mul] at hz
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      change x * y ∈ Ideal.span {(p : 𝓞 K)}
      rw [Ideal.mem_span_singleton]
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact ⟨(p : 𝓞 K), rfl⟩
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨β, rfl⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨β, mul_comm _ _⟩
      · rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy
        rw [← sq, hβ2]
        exact ⟨(a : 𝓞 K) * β - (b : 𝓞 K), rfl⟩
  have hnorm_𝔭 : Ideal.absNorm 𝔭 = p := by
    have hsq_norm : (Ideal.absNorm 𝔭) ^ 2 = p ^ 2 := by
      calc (Ideal.absNorm 𝔭) ^ 2 = Ideal.absNorm 𝔭 * Ideal.absNorm 𝔭 := sq _
        _ = Ideal.absNorm (𝔭 * 𝔭) := (map_mul Ideal.absNorm 𝔭 𝔭).symm
        _ = Ideal.absNorm (𝔭 ^ 2) := by rw [← sq]
        _ = Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) := by rw [← hspan_eq]
        _ = p ^ 2 := absNorm_span_natCast_eq_sq K hK p
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_norm
  exact ⟨𝔭, h𝔭_prime, hnorm_𝔭, hspan_eq⟩
