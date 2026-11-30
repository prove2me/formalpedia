-- Prove2me | solution 1 for ClassNumberFormula.chi_eq_one_implies_split
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T20:45:04.631968+00:00
-- url     : https://prove2.me/submissions/4592b3a2-d8c5-4f02-be7b-f09bbe1ad7b4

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

private lemma absNorm_evalRootIdeal (K : Type*) [Field K] [NumberField K]
    (t n : ℤ) (B : Module.Basis (Fin 2) ℤ (𝓞 K))
    (hB0 : B 0 = 1) (hα2 : (B 1) ^ 2 = (t : 𝓞 K) * B 1 - (n : 𝓞 K))
    (p : ℕ) [Fact p.Prime] (r₀ : ℤ)
    (hroot : ((r₀ : ZMod p) ^ 2 - (t : ZMod p) * (r₀ : ZMod p) + (n : ZMod p)) = 0) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), B 1 - (r₀ : 𝓞 K)}) = p := by
  let ψ := evalRootHom K t n B hB0 hα2 p r₀ hroot
  have hsurj : Function.Surjective ψ := by
    intro z
    refine ⟨((z.val : ℤ) : 𝓞 K), ?_⟩
    rw [map_intCast]
    simp
  have hker := ker_evalRootHom K t n B hB0 hα2 p r₀ hroot
  have heq : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K), B 1 - (r₀ : 𝓞 K)} ≃+* ZMod p :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [Ideal.absNorm_apply]
  change Nat.card (𝓞 K ⧸ Ideal.span {(p : 𝓞 K), B 1 - (r₀ : 𝓞 K)}) = p
  rw [Nat.card_congr heq.toEquiv, Nat.card_zmod]

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (hχp : χ p = 1) :
    ∃ 𝔭 𝔮 : Ideal (𝓞 K), 𝔭 ≠ 𝔮 ∧ 𝔭.IsPrime ∧ 𝔮.IsPrime ∧
      Ideal.absNorm 𝔭 = p ∧ Ideal.absNorm 𝔮 = p ∧
      Ideal.span {(p : 𝓞 K)} = 𝔭 * 𝔮 := by
  obtain ⟨t, n, B, hB0, hα2, hdiscr⟩ := exists_quadratic_basis_discr K hK
  have hkron : kroneckerSymbol (discr K) p = 1 := by
    have h := hχ p
    rw [hχp] at h
    exact_mod_cast h.symm
  have hex : ∃ r₁ r₂ : ℤ,
      ((r₁ : ZMod p) + (r₂ : ZMod p) = (t : ZMod p)) ∧
      ((r₁ : ZMod p) * (r₂ : ZMod p) = (n : ZMod p)) ∧
      ((r₁ : ZMod p) ≠ (r₂ : ZMod p)) := by
    by_cases hp2 : p = 2
    · subst hp2
      have hkron2 : ZMod.χ₈ (discr K : ZMod 8) = 1 := by
        unfold kroneckerSymbol kroneckerTwo at hkron
        norm_num [Nat.Prime.factorization_self Nat.prime_two] at hkron
        exact hkron
      have hχ8_imp : ∀ x : ZMod 8, ZMod.χ₈ x = 1 → x = 1 ∨ x = 7 := by decide
      have hd8 : (discr K : ZMod 8) = 1 ∨ (discr K : ZMod 8) = 7 := hχ8_imp _ hkron2
      have hd_mod8 : discr K % 8 = 1 ∨ discr K % 8 = 7 := by
        rcases hd8 with h1 | h7
        · left
          have hdvd : (8 : ℤ) ∣ discr K - 1 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [h1, sub_self])
          omega
        · right
          have hdvd : (8 : ℤ) ∣ discr K - 7 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [h7, sub_self])
          omega
      have htn : t % 2 = 1 ∧ n % 2 = 0 := by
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
          obtain ⟨m, hm⟩ : ∃ m, q * (q + 1) = 2 * m := ⟨(q * (q + 1)) / 2, by omega⟩
          rcases hn01 with hn0 | hn1
          · exact ⟨ht1, hn0⟩
          · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
            have hd_mod : discr K = 8 * (m - k - 1) + 5 := by
              calc discr K = (2 * q + 1) ^ 2 - 4 * (2 * k + 1) := by rw [hdiscr, hq, hk]
                _ = 4 * (q * (q + 1)) - 8 * k - 3 := by ring
                _ = 8 * (m - k - 1) + 5 := by rw [hm]; ring
            omega
      have ht_z : (t : ZMod 2) = 1 := by
        have h : ((t - 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (t - 1) 2).mpr (by omega)
        push_cast at h
        exact sub_eq_zero.mp h
      have hn_z : (n : ZMod 2) = 0 := by
        have h : (n : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mpr (by omega)
        exact h
      refine ⟨0, 1, ?_, ?_, ?_⟩
      · rw [ht_z]; decide
      · rw [hn_z]; decide
      · decide
    · have : Fact p.Prime := ⟨hp⟩
      have hfac2 : p.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by
          intro h2p
          exact hp2 ((Nat.dvd_prime hp).mp h2p |>.resolve_left (by norm_num)).symm)
      have hleg : legendreSym p (discr K) = 1 := by
        unfold kroneckerSymbol at hkron
        simp only [if_neg hp.ne_zero, hfac2, pow_zero, one_mul, Nat.div_one] at hkron
        unfold jacobiSym at hkron
        simpa [Nat.primeFactorsList_prime hp] using hkron
      have hdz : ((discr K : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have : legendreSym p (discr K) = 0 := by simp [legendreSym, h0]
        rw [this] at hleg
        norm_num at hleg
      obtain ⟨s, hs⟩ := (legendreSym.eq_one_iff p hdz).mp hleg
      have hs_ne : s ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hs
        exact hdz hs
      have h2z : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hp2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp2dvd |>.resolve_left hp.ne_one)
      let r1z : ZMod p := ((t : ZMod p) + s) * (2 : ZMod p)⁻¹
      let r2z : ZMod p := ((t : ZMod p) - s) * (2 : ZMod p)⁻¹
      refine ⟨(r1z.val : ℤ), (r2z.val : ℤ), ?_, ?_, ?_⟩
      · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
        dsimp [r1z, r2z]
        have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2z
        calc ((t : ZMod p) + s) * (2 : ZMod p)⁻¹ + ((t : ZMod p) - s) * (2 : ZMod p)⁻¹
            = (t : ZMod p) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          _ = (t : ZMod p) := by rw [hinv, mul_one]
      · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
        dsimp [r1z, r2z]
        have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2z
        have hd_z : ((discr K : ℤ) : ZMod p) = (t : ZMod p) ^ 2 - 4 * (n : ZMod p) := by
          rw [hdiscr]; push_cast; ring
        have h4inv : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
          calc (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2
              = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
            _ = 1 := by rw [hinv, one_pow]
        calc ((t : ZMod p) + s) * (2 : ZMod p)⁻¹ * (((t : ZMod p) - s) * (2 : ZMod p)⁻¹)
            = ((t : ZMod p) ^ 2 - s * s) * ((2 : ZMod p)⁻¹) ^ 2 := by ring
          _ = ((t : ZMod p) ^ 2 - ((discr K : ℤ) : ZMod p)) * ((2 : ZMod p)⁻¹) ^ 2 := by rw [← hs]
          _ = (n : ZMod p) * ((4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2) := by rw [hd_z]; ring
          _ = (n : ZMod p) := by rw [h4inv, mul_one]
      · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
        intro heq
        have hdiff : r1z - r2z = s := by
          dsimp [r1z, r2z]
          have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2z
          calc ((t : ZMod p) + s) * (2 : ZMod p)⁻¹ - ((t : ZMod p) - s) * (2 : ZMod p)⁻¹
              = s * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
            _ = s := by rw [hinv, mul_one]
        rw [heq, sub_self] at hdiff
        exact hs_ne hdiff.symm
  obtain ⟨r₁, r₂, hsum, hprod, hne⟩ := hex
  have : Fact p.Prime := ⟨hp⟩
  have hroot1 : ((r₁ : ZMod p) ^ 2 - (t : ZMod p) * (r₁ : ZMod p) + (n : ZMod p)) = 0 := by
    rw [← hsum, ← hprod]; ring
  have hroot2 : ((r₂ : ZMod p) ^ 2 - (t : ZMod p) * (r₂ : ZMod p) + (n : ZMod p)) = 0 := by
    rw [← hsum, ← hprod]; ring
  let 𝔭 : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), B 1 - (r₁ : 𝓞 K)}
  let 𝔮 : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), B 1 - (r₂ : 𝓞 K)}
  have hker1 := ker_evalRootHom K t n B hB0 hα2 p r₁ hroot1
  have hker2 := ker_evalRootHom K t n B hB0 hα2 p r₂ hroot2
  have h𝔭_prime : 𝔭.IsPrime := by
    dsimp [𝔭]
    rw [← hker1]
    exact RingHom.ker_isPrime _
  have h𝔮_prime : 𝔮.IsPrime := by
    dsimp [𝔮]
    rw [← hker2]
    exact RingHom.ker_isPrime _
  have h𝔭_ne_𝔮 : 𝔭 ≠ 𝔮 := by
    intro heq
    have hmem_𝔭 : B 1 - (r₁ : 𝓞 K) ∈ 𝔭 :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    dsimp [𝔮] at heq
    rw [heq, ← hker2, RingHom.mem_ker] at hmem_𝔭
    have h10 : B.repr (B 1) 0 = 0 := by rw [B.repr_self]; simp
    have h11 : B.repr (B 1) 1 = 1 := by rw [B.repr_self]; simp
    have hr10 : B.repr (r₁ : 𝓞 K) 0 = r₁ := by
      have : (r₁ : 𝓞 K) = r₁ • B 0 := by rw [hB0]; simp [Algebra.smul_def]
      rw [this, map_smul, Finsupp.smul_apply, B.repr_self]; simp
    have hr11 : B.repr (r₁ : 𝓞 K) 1 = 0 := by
      have : (r₁ : 𝓞 K) = r₁ • B 0 := by rw [hB0]; simp [Algebra.smul_def]
      rw [this, map_smul, Finsupp.smul_apply, B.repr_self]; simp
    change ((B.repr (B 1 - (r₁ : 𝓞 K)) 0 + r₂ * B.repr (B 1 - (r₁ : 𝓞 K)) 1 : ℤ) : ZMod p) = 0
      at hmem_𝔭
    rw [map_sub, Finsupp.sub_apply, Finsupp.sub_apply, h10, h11, hr10, hr11] at hmem_𝔭
    push_cast at hmem_𝔭
    exact hne (sub_eq_zero.mp (by linear_combination -hmem_𝔭 : (r₁ : ZMod p) - (r₂ : ZMod p) = 0))
  have hspan_eq : Ideal.span {(p : 𝓞 K)} = 𝔭 * 𝔮 := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      have hp2_mem : ((p : 𝓞 K) * (p : 𝓞 K)) ∈ 𝔭 * 𝔮 :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert _ _))
      have h12_mem : ((B 1 - (r₁ : 𝓞 K)) * (p : 𝓞 K)) ∈ 𝔭 * 𝔮 :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert _ _))
      have h21_mem : ((p : 𝓞 K) * (B 1 - (r₂ : 𝓞 K))) ∈ 𝔭 * 𝔮 :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hdiff_mem : ((p : 𝓞 K) * ((r₂ - r₁ : ℤ) : 𝓞 K)) ∈ 𝔭 * 𝔮 := by
        have heq : (p : 𝓞 K) * ((r₂ - r₁ : ℤ) : 𝓞 K) =
            (B 1 - (r₁ : 𝓞 K)) * (p : 𝓞 K) - (p : 𝓞 K) * (B 1 - (r₂ : 𝓞 K)) := by
          push_cast; ring
        rw [heq]
        exact Ideal.sub_mem _ h12_mem h21_mem
      have hndvd : ¬ ((p : ℤ) ∣ r₂ - r₁) := by
        intro hd
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
        push_cast at h0
        exact hne (sub_eq_zero.mp h0).symm
      have hgcd : Int.gcd (p : ℤ) (r₂ - r₁) = 1 := by
        have hg_dvd_p : Int.gcd (p : ℤ) (r₂ - r₁) ∣ p := by
          have := Int.gcd_dvd_left (p : ℤ) (r₂ - r₁)
          exact Int.natCast_dvd.mp (by simpa using this)
        rcases (Nat.dvd_prime hp).mp hg_dvd_p with h1 | hgp
        · exact h1
        · exfalso
          have hpd : (p : ℤ) ∣ r₂ - r₁ := by
            have := Int.gcd_dvd_right (p : ℤ) (r₂ - r₁)
            rwa [hgp] at this
          exact hndvd hpd
      have hbez := Int.gcd_eq_gcd_ab (p : ℤ) (r₂ - r₁)
      rw [hgcd] at hbez
      have hp_comb : (p : 𝓞 K) = (Int.gcdA (p : ℤ) (r₂ - r₁) : 𝓞 K) * ((p : 𝓞 K) * (p : 𝓞 K)) +
          (Int.gcdB (p : ℤ) (r₂ - r₁) : 𝓞 K) * ((p : 𝓞 K) * ((r₂ - r₁ : ℤ) : 𝓞 K)) := by
        have h' : ((1 : ℤ) : 𝓞 K) = ((p : ℤ) : 𝓞 K) * (Int.gcdA (p : ℤ) (r₂ - r₁) : 𝓞 K) +
            ((r₂ - r₁ : ℤ) : 𝓞 K) * (Int.gcdB (p : ℤ) (r₂ - r₁) : 𝓞 K) := by
          exact_mod_cast hbez
        calc (p : 𝓞 K) = (p : 𝓞 K) * ((1 : ℤ) : 𝓞 K) := by simp
          _ = (p : 𝓞 K) * (((p : ℤ) : 𝓞 K) * (Int.gcdA (p : ℤ) (r₂ - r₁) : 𝓞 K) +
                ((r₂ - r₁ : ℤ) : 𝓞 K) * (Int.gcdB (p : ℤ) (r₂ - r₁) : 𝓞 K)) := by rw [h']
          _ = (Int.gcdA (p : ℤ) (r₂ - r₁) : 𝓞 K) * ((p : 𝓞 K) * (p : 𝓞 K)) +
                (Int.gcdB (p : ℤ) (r₂ - r₁) : 𝓞 K) * ((p : 𝓞 K) * ((r₂ - r₁ : ℤ) : 𝓞 K)) := by
              simp; ring
      rw [hp_comb]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp2_mem) (Ideal.mul_mem_left _ _ hdiff_mem)
    · rw [Ideal.span_mul_span, Ideal.span_le]
      intro z hz
      rw [Set.mem_mul] at hz
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      change x * y ∈ Ideal.span {(p : 𝓞 K)}
      rw [Ideal.mem_span_singleton]
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact ⟨(p : 𝓞 K), rfl⟩
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨B 1 - (r₂ : 𝓞 K), rfl⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨B 1 - (r₁ : 𝓞 K), mul_comm _ _⟩
      · rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy
        obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (by push_cast; exact sub_eq_zero.mpr hsum.symm : ((t - (r₁ + r₂) : ℤ) : ZMod p) = 0)
        obtain ⟨k₂, hk₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (by push_cast; exact sub_eq_zero.mpr hprod : ((r₁ * r₂ - n : ℤ) : ZMod p) = 0)
        have hk₁' : (t : 𝓞 K) - ((r₁ : 𝓞 K) + (r₂ : 𝓞 K)) = (p : 𝓞 K) * (k₁ : 𝓞 K) := by
          exact_mod_cast hk₁
        have hk₂' : (r₁ : 𝓞 K) * (r₂ : 𝓞 K) - (n : 𝓞 K) = (p : 𝓞 K) * (k₂ : 𝓞 K) := by
          exact_mod_cast hk₂
        refine ⟨(k₁ : 𝓞 K) * B 1 + (k₂ : 𝓞 K), ?_⟩
        calc (B 1 - (r₁ : 𝓞 K)) * (B 1 - (r₂ : 𝓞 K))
            = (B 1) ^ 2 - ((r₁ : 𝓞 K) + (r₂ : 𝓞 K)) * B 1 + (r₁ : 𝓞 K) * (r₂ : 𝓞 K) := by ring
          _ = ((t : 𝓞 K) * B 1 - (n : 𝓞 K)) - ((r₁ : 𝓞 K) + (r₂ : 𝓞 K)) * B 1 +
                (r₁ : 𝓞 K) * (r₂ : 𝓞 K) := by rw [hα2]
          _ = ((t : 𝓞 K) - ((r₁ : 𝓞 K) + (r₂ : 𝓞 K))) * B 1 +
                ((r₁ : 𝓞 K) * (r₂ : 𝓞 K) - (n : 𝓞 K)) := by ring
          _ = (p : 𝓞 K) * ((k₁ : 𝓞 K) * B 1 + (k₂ : 𝓞 K)) := by
            rw [hk₁', hk₂']; ring
  exact ⟨𝔭, 𝔮, h𝔭_ne_𝔮, h𝔭_prime, h𝔮_prime,
    absNorm_evalRootIdeal K t n B hB0 hα2 p r₁ hroot1,
    absNorm_evalRootIdeal K t n B hB0 hα2 p r₂ hroot2,
    hspan_eq⟩
