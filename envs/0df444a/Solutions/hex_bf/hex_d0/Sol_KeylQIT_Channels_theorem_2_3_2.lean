-- Prove2me | solution 1 for KeylQIT.Channels.theorem_2_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T02:10:14.83987+00:00
-- url     : https://prove2.me/submissions/488288c5-defc-453b-8fcd-7a0b9222929b

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_88.hex_53.Def_KeylQIT_Channels_IsCompletelyPositive
import Definitions.hex_88.hex_f4.Def_KeylQIT_Channels_IsStinespringDilation

open scoped Matrix Kronecker ComplexOrder

namespace KeylQIT.Channels

noncomputable section

open Matrix Finset

variable {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Nonempty n1]
  [Fintype n2] [DecidableEq n2]

/-- Choi matrix: `(J T) (i,b) (j,c) = T (E i j) b c`. -/
def choi (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) :
    Matrix (n1 × n2) (n1 × n2) ℂ :=
  Matrix.of fun p q => T (Matrix.single p.1 q.1 1) p.2 q.2

theorem tensorId_apply (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (r : ℕ)
    (A : Matrix (n1 × Fin r) (n1 × Fin r) ℂ) (p q) :
    tensorId T r A p q = T (fun i j => A (i, p.2) (j, q.2)) p.1 q.1 := rfl

/-- Choi matrix is PSD: pullback of the maximally entangled projector. -/
theorem choi_posSemidef (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ)
    (hT : IsCompletelyPositive T) : (choi T).PosSemidef := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card n1) ≃ n1) := ⟨(Fintype.equivFinOfCardEq rfl).symm⟩
  let ψ : n1 × Fin (Fintype.card n1) → ℂ := fun p => if e p.2 = p.1 then 1 else 0
  let A : Matrix (n1 × Fin (Fintype.card n1)) (n1 × Fin (Fintype.card n1)) ℂ :=
    vecMulVec ψ (star ψ)
  have hA : A.PosSemidef := posSemidef_vecMulVec_self_star ψ
  have h := hT (Fintype.card n1) A hA
  let φ : (n1 × n2) ≃ (n2 × Fin (Fintype.card n1)) :=
    (Equiv.prodComm n1 n2).trans (Equiv.prodCongr (Equiv.refl n2) e.symm)
  have hsub : ((tensorId T (Fintype.card n1) A).submatrix φ φ).PosSemidef :=
    (posSemidef_submatrix_equiv φ).mpr h
  have heq : (tensorId T (Fintype.card n1) A).submatrix φ φ = choi T := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    have hmat : (fun i j => A (i, e.symm i₁) (j, e.symm i₂)) = Matrix.single i₁ i₂ (1 : ℂ) := by
      ext i j
      simp only [A, vecMulVec_apply, Matrix.single_apply, Pi.star_apply, ψ]
      simp only [Equiv.apply_symm_apply]
      by_cases hi : i₁ = i <;> by_cases hj : i₂ = j <;> simp [hi, hj]
    show tensorId T (Fintype.card n1) A (b₁, e.symm i₁) (b₂, e.symm i₂) = _
    rw [tensorId_apply, hmat]
    rfl
  rwa [heq] at hsub

/-- Kraus operators indexed by `n1 × n2`, from the spectral theorem for the Choi matrix. -/
theorem exists_kraus (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ)
    (hT : IsCompletelyPositive T) :
    ∃ K : (n1 × n2) → Matrix n2 n1 ℂ,
      (∀ A : Matrix n1 n1 ℂ, T A = ∑ t, K t * A * (K t)ᴴ) ∧
      (∃ g : (n1 × n2) → ℝ, ∀ t, 0 ≤ g t ∧ ∀ t', ∑ p : n2 × n1, (starRingEnd ℂ) (K t p.1 p.2) * K t' p.1 p.2 =
        if t = t' then (g t : ℂ) else 0) := by
  classical
  have hC : (choi T).PosSemidef := choi_posSemidef T hT
  have hHerm : (choi T).IsHermitian := hC.isHermitian
  set U : Matrix (n1 × n2) (n1 × n2) ℂ := (hHerm.eigenvectorUnitary : Matrix (n1 × n2) (n1 × n2) ℂ) with hU
  set ev : n1 × n2 → ℝ := hHerm.eigenvalues with hev
  have hev_nonneg : ∀ t, 0 ≤ ev t := fun t => hC.eigenvalues_nonneg t
  -- K t b a = sqrt(ev t) * U (a,b) t  [so K * A * Kᴴ sums to T A]
  refine ⟨fun t => Matrix.of fun b a => (Real.sqrt (ev t) : ℂ) * U (a, b) t, ?_, ev, fun t => ⟨hev_nonneg t, ?_⟩⟩
  · intro A
    set Kt : (n1 × n2) → Matrix n2 n1 ℂ :=
      fun t => Matrix.of fun b a => (Real.sqrt (ev t) : ℂ) * U (a, b) t with hKt
    have hbasis : ∀ a₁ a₂ : n1, T (Matrix.single a₁ a₂ (1 : ℂ)) =
        ∑ t, Kt t * Matrix.single a₁ a₂ (1 : ℂ) * (Kt t)ᴴ := by
      intro a₁ a₂
      ext b₁ b₂
      rw [Matrix.sum_apply]
      have hterm : ∀ t : n1 × n2,
          (Kt t * Matrix.single a₁ a₂ (1 : ℂ) * (Kt t)ᴴ) b₁ b₂
          = (Real.sqrt (ev t) : ℂ) * U (a₁, b₁) t *
              ((Real.sqrt (ev t) : ℂ) * (starRingEnd ℂ) (U (a₂, b₂) t)) := by
        intro t
        rw [Matrix.mul_apply]
        have hinner : ∀ j, (Kt t * Matrix.single a₁ a₂ (1:ℂ)) b₁ j = (Real.sqrt (ev t):ℂ) * U (a₁, b₁) t * (if j = a₂ then 1 else 0) := by
          intro j
          rw [Matrix.mul_apply, hKt]
          by_cases hj : j = a₂
          · subst hj
            rw [Finset.sum_eq_single a₁]
            · simp only [Matrix.of_apply, Matrix.single_apply]
              simp
            · intro k _ hk
              simp only [Matrix.of_apply, Matrix.single_apply]
              simp only [show ¬(a₁ = k ∧ True) from by simp [Ne.symm hk], if_false, mul_zero]
            · simp
          · have hz : ∀ k, (Matrix.of fun b a => (Real.sqrt (ev t):ℂ) * U (a, b) t) b₁ k *
                Matrix.single a₁ a₂ (1:ℂ) k j = 0 := by
              intro k
              rw [Matrix.single_apply]
              by_cases hkj : a₁ = k ∧ a₂ = j
              · exact absurd hkj.2 (fun h => hj h.symm)
              · rw [if_neg hkj, mul_zero]
            rw [Finset.sum_eq_zero (fun k _ => hz k)]
            simp [hj]
        rw [Finset.sum_congr rfl (fun j _ => by rw [hinner j])]
        rw [Finset.sum_eq_single a₂]
        · simp [hKt, conjTranspose_apply, Matrix.of_apply, mul_assoc]
        · intro k _ hk
          simp [hk]
        · simp
      rw [Finset.sum_congr rfl (fun t _ => hterm t)]
      have hspec := congrFun (congrFun hHerm.spectral_theorem (a₁, b₁)) (a₂, b₂)
      have hchoi_entry : T (Matrix.single a₁ a₂ (1 : ℂ)) b₁ b₂ = choi T (a₁, b₁) (a₂, b₂) := rfl
      rw [hchoi_entry, hspec]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t]
      · have hsq : (Real.sqrt (ev t) : ℂ) * (Real.sqrt (ev t) : ℂ) = (ev t : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nonneg t)]
        simp only [ite_true]
        have hsq' : (Real.sqrt (hHerm.eigenvalues t) : ℂ) * (Real.sqrt (hHerm.eigenvalues t) : ℂ)
            = (hHerm.eigenvalues t : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hC.eigenvalues_nonneg t)]
        simp only [hev, hU] at hsq ⊢
        have hstar : star ((hHerm.eigenvectorUnitary : Matrix (n1 × n2) (n1 × n2) ℂ) (a₂, b₂) t) = (starRingEnd ℂ) ((hHerm.eigenvectorUnitary : Matrix (n1 × n2) (n1 × n2) ℂ) (a₂, b₂) t) := rfl
        rw [hstar]
        have key : ∀ x y : ℂ, x * (hHerm.eigenvalues t : ℂ) * y =
            (Real.sqrt (hHerm.eigenvalues t) : ℂ) * x * ((Real.sqrt (hHerm.eigenvalues t) : ℂ) * y) := by
          intro x y
          rw [← hsq']; ring
        exact key _ _
      · intro s _ hs
        simp [diagonal_apply, hs]
      · simp
    have hA : A = ∑ a₁ : n1, ∑ a₂ : n1, (A a₁ a₂) • Matrix.single a₁ a₂ (1 : ℂ) := by
      calc A = ∑ a₁ : n1, ∑ a₂ : n1, Matrix.single a₁ a₂ (A a₁ a₂) := Matrix.matrix_eq_sum_single A
        _ = ∑ a₁ : n1, ∑ a₂ : n1, (A a₁ a₂) • Matrix.single a₁ a₂ (1 : ℂ) := by
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Matrix.smul_single, smul_eq_mul, mul_one]
    -- LHS expanded; prove by swapping finite sums and using hbasis per term
    have hexp : (∑ t, Kt t * A * (Kt t)ᴴ) =
        ∑ a₁ : n1, ∑ a₂ : n1, (A a₁ a₂) • (∑ t, Kt t * Matrix.single a₁ a₂ (1:ℂ) * (Kt t)ᴴ) := by
      conv_lhs => rw [hA]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
    rw [hexp]
    conv_lhs => rw [hA]
    simp only [map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [hbasis a₁ a₂, Finset.smul_sum]
  · -- Gram orthogonality for fixed t, all t'
    intro t'
    have hUunit : Uᴴ * U = 1 := by
      have h := (mem_unitaryGroup_iff').mp hHerm.eigenvectorUnitary.property
      simpa [hU, Matrix.star_eq_conjTranspose] using h
    have hentry : ∀ i j : n1 × n2, (∑ p : n1 × n2, (starRingEnd ℂ) (U p i) * U p j) =
        if i = j then (1 : ℂ) else 0 := by
      intro i j
      have h := congrFun (congrFun hUunit i) j
      rw [Matrix.mul_apply] at h
      rw [Matrix.one_apply] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [conjTranspose_apply, RCLike.star_def]
    -- the Gram sum for the Kraus family
    have hgram : (∑ p : n2 × n1,
        (starRingEnd ℂ) (((fun t => Matrix.of fun b a => (Real.sqrt (ev t) : ℂ) * U (a, b) t) t) p.1 p.2) *
        (((fun t => Matrix.of fun b a => (Real.sqrt (ev t) : ℂ) * U (a, b) t) t') p.1 p.2)) =
        (Real.sqrt (ev t) : ℂ) * (Real.sqrt (ev t') : ℂ) *
          (∑ q : n1 × n2, (starRingEnd ℂ) (U q t) * U q t') := by
      have hswap : (∑ p : n2 × n1,
          (starRingEnd ℂ) (((fun t => Matrix.of fun b a => (Real.sqrt (ev t) : ℂ) * U (a, b) t) t) p.1 p.2) *
          (((fun t => Matrix.of fun b a => (Real.sqrt (ev t) : ℂ) * U (a, b) t) t') p.1 p.2)) =
          ∑ q : n1 × n2,
            (starRingEnd ℂ) ((Real.sqrt (ev t) : ℂ) * U q t) * ((Real.sqrt (ev t') : ℂ) * U q t') := by
        exact Fintype.sum_equiv (Equiv.prodComm n2 n1)
          (fun p : n2 × n1 => (starRingEnd ℂ) (((fun t => Matrix.of fun b a => (Real.sqrt (ev t) : ℂ) * U (a, b) t) t) p.1 p.2) *
            (((fun t => Matrix.of fun b a => (Real.sqrt (ev t) : ℂ) * U (a, b) t) t') p.1 p.2))
          (fun q : n1 × n2 => (starRingEnd ℂ) ((Real.sqrt (ev t) : ℂ) * U q t) * ((Real.sqrt (ev t') : ℂ) * U q t'))
          (fun q => rfl)
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hconj_t : (starRingEnd ℂ) (Real.sqrt (ev t) : ℂ) = (Real.sqrt (ev t) : ℂ) := by
        simp
      have hconj_t' : (starRingEnd ℂ) (Real.sqrt (ev t') : ℂ) = (Real.sqrt (ev t') : ℂ) := by
        simp
      simp only [map_mul, hconj_t, hconj_t']
      ring
    rw [hgram, hentry]
    by_cases htt : t = t'
    · subst htt
      simp only [if_true, mul_one]
      -- goal: sqrt*sqrt = Gram sum (definitionally the RHS of the iff statement)
      have hsqq : (Real.sqrt (ev t) : ℂ) * (Real.sqrt (ev t) : ℂ) = (ev t : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nonneg t)]
      exact hsqq
    · simp only [if_neg htt, mul_zero]

/-- Spectral Kraus family restricted to nonzero eigenvalues is linearly
independent: the Kraus vectors are `sqrt(ev t) • (column t of U reshaped)`,
and distinct columns of a unitary are orthogonal, hence independent.
We prove LI directly: if `∑_t c t • K t = 0` (entrywise), apply the linear
functional picking the `(a,b,t)`-component via `Uᴴ`... Concretely, for each
fixed `t₀` with `ev t₀ ≠ 0`, evaluate the vanishing sum at entries and use
`Uᴴ * U = 1` to extract `c t₀ = 0`. -/
theorem exists_minimal_kraus (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ)
    (hT : IsCompletelyPositive T) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (K : κ → Matrix n2 n1 ℂ),
      (∀ A : Matrix n1 n1 ℂ, T A = ∑ t, K t * A * (K t)ᴴ) ∧
      LinearIndependent ℂ (fun t => (fun p : n2 × n1 => K t p.1 p.2)) ∧
      Fintype.card κ ≤ Fintype.card n1 ^ 2 * Fintype.card n2 := by
  classical
  obtain ⟨K₀, hK₀, g, hg⟩ := exists_kraus T hT
  have hzero : ∀ t : n1 × n2, g t = 0 → K₀ t = 0 := by
    intro t ht
    ext b a
    have hdiag := (hg t).2 t
    simp only [if_true, ht, Complex.ofReal_zero] at hdiag
    have hre : ∑ p : n2 × n1, ((starRingEnd ℂ) (K₀ t p.1 p.2) * K₀ t p.1 p.2).re = 0 := by
      have h2 := congrArg Complex.re hdiag
      simpa using h2
    have hnn : ∀ p : n2 × n1, ((starRingEnd ℂ) (K₀ t p.1 p.2) * K₀ t p.1 p.2).re = ‖K₀ t p.1 p.2‖ ^ 2 := by
      intro p
      rw [Complex.conj_mul', pow_two]
      simp [Complex.mul_re]
      ring
    have hnonneg : ∀ p : n2 × n1, 0 ≤ ((starRingEnd ℂ) (K₀ t p.1 p.2) * K₀ t p.1 p.2).re := by
      intro p
      rw [hnn p]
      exact pow_nonneg (norm_nonneg _) _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun p _ => hnonneg p)).mp hre (b, a) (Finset.mem_univ _)
    rw [hnn] at hall
    exact norm_eq_zero.mp ((pow_eq_zero_iff (show (2:ℕ) ≠ 0 from by norm_num)).mp hall)
  set s : Finset (n1 × n2) := Finset.univ.filter (fun t => g t ≠ 0) with hs
  refine ⟨↥s, inferInstance, Classical.decEq _, fun t => K₀ t.1, ?_, ?_, ?_⟩
  · intro A
    rw [hK₀ A]
    symm
    rw [Finset.sum_coe_sort s (fun t => K₀ t * A * (K₀ t)ᴴ)]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro t _ ht
    have hgt : g t = 0 := by
      by_contra hgt
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    rw [hzero t hgt]
    simp
  · -- LI via Gram orthogonality on the restricted family
    rw [linearIndependent_iff']
    intro u c hsum t ht
    have hinner : (∑ p : n2 × n1, (starRingEnd ℂ) (K₀ t.1 p.1 p.2) *
        (∑ i ∈ u, c i • (fun p : n2 × n1 => K₀ i.1 p.1 p.2)) p) = 0 := by
      rw [hsum]
      simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hinner
    rw [Finset.sum_comm] at hinner
    -- hinner : ∑ i ∈ u, ∑ p, conj(K₀ t p) * (c i * K₀ i p) = 0
    have hterm : ∀ i ∈ u, (∑ p : n2 × n1, (starRingEnd ℂ) (K₀ t.1 p.1 p.2) * (c i * K₀ i.1 p.1 p.2)) =
        c i * (if t.1 = i.1 then (g t.1 : ℂ) else 0) := by
      intro i _
      have hgram : (∑ p : n2 × n1, (starRingEnd ℂ) (K₀ t.1 p.1 p.2) * K₀ i.1 p.1 p.2) =
          if t.1 = i.1 then (g t.1 : ℂ) else 0 := (hg t.1).2 i.1
      rw [← hgram, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [Finset.sum_congr rfl (fun i hi => hterm i hi)] at hinner
    -- only i = t term survives
    rw [Finset.sum_eq_single t] at hinner
    · simp only [if_true] at hinner
      -- hinner : c t * (g t.1 : ℂ) = 0, and g t.1 ≠ 0 since t ∈ s
      have hgt : g t.1 ≠ 0 := by
        have := t.2
        simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      have hgtC : (g t.1 : ℂ) ≠ 0 := by exact_mod_cast hgt
      rcases mul_eq_zero.mp hinner with h | h
      · exact h
      · exact absurd h hgtC
    · intro i _ hit
      have hne : t.1 ≠ i.1 := by
        intro h
        apply hit
        exact Subtype.ext h.symm
      simp [hne]
    · intro hcon
      exact absurd ht hcon
  · calc Fintype.card ↥s ≤ Fintype.card (n1 × n2) := by
          rw [Fintype.card_coe]
          exact Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card n1 * Fintype.card n2 := Fintype.card_prod _ _
      _ ≤ Fintype.card n1 ^ 2 * Fintype.card n2 := by
          apply Nat.mul_le_mul_right
          have hpos : 0 < Fintype.card n1 := Fintype.card_pos
          nlinarith

/-- The Stinespring operator built from Kraus operators `K : κ → Matrix n2 n1 ℂ`:
`V (a,t) b = K t b a`. -/
def krausV {κ : Type} [DecidableEq κ] (K : κ → Matrix n2 n1 ℂ) : Matrix (n1 × κ) n2 ℂ :=
  Matrix.of fun p b => (starRingEnd ℂ) (K p.2 b p.1)

/-- Kraus data gives a Stinespring dilation. -/
theorem isStinespring_of_kraus {κ : Type} [Fintype κ] [DecidableEq κ]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (K : κ → Matrix n2 n1 ℂ)
    (hK : ∀ A : Matrix n1 n1 ℂ, T A = ∑ t, K t * A * (K t)ᴴ) :
    IsStinespringDilation T (krausV K) := by
  intro A
  have hcongr : (krausV K)ᴴ * (A ⊗ₖ (1 : Matrix κ κ ℂ)) * krausV K =
      ∑ t, K t * A * (K t)ᴴ := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, conjTranspose_apply, krausV, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply, Complex.conj_conj, RCLike.star_def]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hinner : ∀ x : n1,
        (∑ j : n1 × κ, K j.2 b₁ j.1 * (A j.1 x * (if j.2 = t then (1 : ℂ) else 0))) * star (K t b₂ x)
        = (∑ a : n1, K t b₁ a * A a x) * star (K t b₂ x) := by
      intro x
      rw [Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single t]
      · simp only [if_true]
        ring
      · intro s _ hs
        simp only [if_neg hs, mul_zero, mul_zero, zero_mul]
      · simp
    exact Finset.sum_congr rfl fun x _ => hinner x
  rw [hcongr]
  exact hK A

/-- The dilation vectors for Kraus `V`: `(A ⊗ 1) *ᵥ (V *ᵥ φ)` at `(i,t)` is
`∑ a, A i a * ∑ b, K t b a * φ b`.  In particular with `A = E i a` and `φ = e b`
these span `n1 × κ → ℂ` iff the Kraus operators are linearly independent on the
right... we extract the `i`-th fibre directly: for fixed `t`, varying `A, φ`
gives all vectors supported at fibre `t` in the `a`-direction paired with rows
`K t · a`. -/
theorem krausV_mulVec_apply {κ : Type} [Fintype κ] [DecidableEq κ] (K : κ → Matrix n2 n1 ℂ)
    (A : Matrix n1 n1 ℂ) (φ : n2 → ℂ) (i : n1) (t : κ) :
    ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (krausV K *ᵥ φ)) (i, t) =
      ∑ a, A i a * ∑ b, (starRingEnd ℂ) (K t b a) * φ b := by
  classical
  simp only [Matrix.mulVec, dotProduct, krausV, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single t]
  · simp only [if_true, mul_one]
  · intro s _ hs; simp [Ne.symm hs]
  · simp

/-- A dilation vector with `A = E i a₀`, `φ = e b` is supported on fibre `t`
(independent of the chosen `t` in the statement: the vector at `(j,t')` is
`δ_{ji} * conj (K t' b a₀)`, which is the `t'`-fibre vector). -/
theorem krausV_single_apply {κ : Type} [Fintype κ] [DecidableEq κ] (K : κ → Matrix n2 n1 ℂ)
    (i a₀ : n1) (b : n2) :
    ∀ (j : n1) (t' : κ),
      ((Matrix.single i a₀ (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ
          (krausV K *ᵥ (Pi.single b (1 : ℂ)))) (j, t') =
        (if j = i then (starRingEnd ℂ) (K t' b a₀) else 0) := by
  intro j t'
  classical
  rw [krausV_mulVec_apply]
  by_cases hj : j = i
  · subst hj
    simp only [if_true]
    rw [Finset.sum_eq_single a₀]
    · simp only [Matrix.single_apply]
      rw [Finset.sum_eq_single b]
      · simp only [Pi.single_apply]
        simp
      · intro s _ hs
        simp only [Pi.single_apply, if_neg (fun h : s = b => hs h), mul_zero]
      · simp
    · intro s _ hs
      simp only [Matrix.single_apply, if_neg (show ¬(True ∧ a₀ = s) from by simp [Ne.symm hs]), zero_mul]
    · simp
  · simp only [if_neg hj]
    apply Finset.sum_eq_zero
    intro a _
    simp only [Matrix.single_apply, if_neg (show ¬(i = j ∧ a₀ = a) from by simp [Ne.symm hj]), zero_mul]

/-- If the Kraus operators `K t` (as vectors in `n2 × n1 → ℂ`) are linearly
independent, then the Kraus dilation is minimal.

Proof: we show every `Pi.single (i,t) 1` is in the dilation span `S`.
By dual annihilation it suffices: for linear `f` vanishing on `S`, `f` vanishes
on each `Pi.single (i,t) 1`.  Given such `f`, write `f_j` for its values.
Vanishing on `(E i a₀ ⊗ 1) V e_b` gives, for all `i,a₀,b`,
`∑_{t'} conj (K t' b a₀) * f (Pi.single (i,t') 1) = 0`.
Fix `i,a₀` and set `c_{t'} := f (Pi.single (i,t') 1)`.  Then for all `b`,
`∑_{t'} c_{t'} * conj (K t' b a₀) = 0`, i.e. `∑_{t'} c_{t'} • (conj ∘ K t' · a₀) = 0`
as a vector in `n2 → ℂ`... this couples `t'`; instead fix `b,a₀` and vary `i`:
for each `(i,t)` we cannot isolate.  Correct isolation: also use vectors with
general `A` and `φ`: `(A ⊗ 1) V φ` at fibre `(i,t)` is `∑_a A i a * ∑_b conj(K t b a) φ b`.
Choosing `A, φ` supported... `A` can be any matrix, in particular `A = E i a₀`
isolates row `i` but not fibre `t`.  Fibre isolation comes from independence:
the vectors `v_b := (E i a₀ ⊗ 1) V e_b` (for fixed `i,a₀`, varying `b`) span the
subspace `{w : ∀ t', w(i,t') ∈ span_b conj(K t' b a₀)}`... 

Cleanest correct argument: suppose `S ≠ ⊤`, get nonzero `f` vanishing on `S`.
For each `t`, define `ψ_t : n2 → ℂ` by `ψ_t b = f (Pi.single (i,t) (Pi.single b 1))`
for a *fixed* `i` — but `i` was arbitrary; choose the `i` from `f ≠ 0`:
some `f (Pi.single (i₀,t₀) (Pi.single b₀ 1)) ≠ 0`.
Vanishing on `(E i₀ a₀ ⊗ 1) V e_b` gives `∑_{t'} conj(K t' b a₀) * f(single (i₀,t') 1) = 0`
for all `a₀,b`.  Fix `b`: the family `t' ↦ conj(K t' b ·)`... independence of
`K` as operators says: if `∑_{t'} c_{t'} K t' = 0` (entrywise) then `c = 0`.
Our equations are `∑_{t'} f_{t'} * conj(K t' b a₀) = 0` for all `b,a₀`, i.e.
`∑_{t'} f_{t'} * conj(K t' b a₀) = 0` — conjugate: `∑ conj(f_{t'}) * K t' b a₀ = 0`
for all `b,a₀`.  By LI of `K`, `conj(f_{t'}) = 0` for all `t'`, contradicting
`f ≠ 0` at `(i₀,t₀)`. ∎ -/
theorem isMinimal_of_kraus_LI {κ : Type} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix n2 n1 ℂ)
    (hLI : LinearIndependent ℂ (fun t => (fun p : n2 × n1 => K t p.1 p.2))) :
    IsMinimalDilation (krausV K) := by
  classical
  by_contra hne
  set S : Submodule ℂ (n1 × κ → ℂ) :=
    Submodule.span ℂ {v : n1 × κ → ℂ | ∃ (A : Matrix n1 n1 ℂ) (φ : n2 → ℂ),
      v = (A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (krausV K *ᵥ φ)} with hS
  have hlt : S < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨f, hfne, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  have hfS : ∀ v ∈ S, f v = 0 := by
    intro v hv
    have hmem : f v ∈ S.map f := ⟨v, hv, rfl⟩
    rw [hf0] at hmem
    exact hmem
  -- f ≠ 0 gives a standard basis vector with f ≠ 0: every w is a sum of
  -- Pi.single p (w p), and each Pi.single p x = x • Pi.single p 1.
  obtain ⟨i₀, t₀, hfne'⟩ : ∃ (i : n1) (t : κ), f (Pi.single (i, t) (1 : ℂ)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hfne
    apply LinearMap.ext
    intro w
    have hw : w = ∑ p : n1 × κ, w p • Pi.single p (1 : ℂ) := by
      funext q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single q]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · simp
    rw [hw, map_sum]
    simp only [map_smul, hcon, smul_zero, Finset.sum_const_zero]
    rfl
  -- For this fixed i₀, coefficients c_t := f (Pi.single (i₀,t) 1) satisfy c_{t₀} ≠ 0.
  -- Vanishing on dilation vectors (E i₀ a₀ ⊗ 1) V e_b:
  have hvan : ∀ (a₀ : n1) (b : n2),
      ∑ t' : κ, (starRingEnd ℂ) (K t' b a₀) * f (Pi.single (i₀, t') (1 : ℂ)) = 0 := by
    intro a₀ b
    have hvS : ((Matrix.single i₀ a₀ (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ
        (krausV K *ᵥ (Pi.single b (1 : ℂ)))) ∈ S :=
      Submodule.subset_span ⟨_, _, rfl⟩
    have h1 := hfS _ hvS
    have hvec : ((Matrix.single i₀ a₀ (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ
          (krausV K *ᵥ (Pi.single b (1 : ℂ)))) =
        ∑ t' : κ, (starRingEnd ℂ) (K t' b a₀) • Pi.single (i₀, t') (1 : ℂ) := by
      funext ⟨j, t'⟩
      rw [krausV_single_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hj : j = i₀
      · subst hj
        simp only [if_true]
        rw [Finset.sum_eq_single t']
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · simp
      · simp only [if_neg hj]
        rw [Finset.sum_eq_zero]
        intro s _
        simp [hj]
    rw [hvec, map_sum] at h1
    simp only [map_smul, smul_eq_mul] at h1
    exact h1
  -- Conjugate: ∑_{t'} conj(c_{t'}) • K t' = 0 as vectors in n2 × n1 → ℂ.
  have hsum0 : ∑ t' : κ, (starRingEnd ℂ) (f (Pi.single (i₀, t') (1 : ℂ))) •
      (fun p : n2 × n1 => K t' p.1 p.2) = 0 := by
    funext ⟨b, a₀⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h := hvan a₀ b
    have hc := congrArg (starRingEnd ℂ) h
    simp only [map_sum, map_mul, Complex.conj_conj] at hc
    simp only [RingHom.map_zero] at hc
    rw [Finset.sum_congr rfl (g := fun t' : κ => K t' b a₀ * (starRingEnd ℂ) (f (Pi.single (i₀, t') (1 : ℂ)))) (fun t' _ => mul_comm _ _)] 
    exact hc
  -- LI gives all coefficients zero, contradicting c_{t₀} ≠ 0.
  have hall := (linearIndependent_iff' (R := ℂ)).mp hLI Finset.univ
    (fun t' => (starRingEnd ℂ) (f (Pi.single (i₀, t') (1 : ℂ)))) hsum0 t₀ (Finset.mem_univ t₀)
  exact hfne' (by simpa using hall)


/-- Gram identity for dilation vectors, in dot-product form. -/
theorem gram_identity {κ : Type} [Fintype κ] [DecidableEq κ]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ)
    {V : Matrix (n1 × κ) n2 ℂ} (hV : IsStinespringDilation T V)
    (A₁ A₂ : Matrix n1 n1 ℂ) (φ ψ : n2 → ℂ) :
    (star ((A₁ ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ φ))) ⬝ᵥ
        ((A₂ ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ ψ)) =
      (star φ) ⬝ᵥ (T (A₁ᴴ * A₂) *ᵥ ψ) := by
  classical
  rw [dotProduct_mulVec]
  -- (star ((A₁⊗1) V φ)) ᵥ* (A₂⊗1) ⬝ᵥ V ψ ;  star ((A₁⊗1) V φ) = (V φ) ᵥ* ((A₁⊗1)ᴴ)?? use star_mulVec twice
  have hstar1 : star ((A₁ ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ φ)) =
      (star (V *ᵥ φ)) ᵥ* ((A₁ ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) := star_mulVec _ _
  rw [hstar1]
  have hstar2 : star (V *ᵥ φ) = (star φ) ᵥ* Vᴴ := star_mulVec _ _
  rw [hstar2, vecMul_vecMul]
  -- now: φ* ᵥ* (Vᴴ * ((A₁⊗1)ᴴ * (A₂⊗1))) ⬝ᵥ V ψ ; Kronecker: (A₁⊗1)ᴴ * (A₂⊗1) = A₁ᴴ A₂ ⊗ (1*1)
  have hkron : (A₁ ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * (A₂ ⊗ₖ (1 : Matrix κ κ ℂ)) =
      (A₁ᴴ * A₂) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
    simp
  rw [vecMul_vecMul, hkron, ← dotProduct_mulVec]
  rw [mulVec_mulVec, ← hV (A₁ᴴ * A₂)]

/- Every minimal dilation vector is a finite combination of generators;
the Gram identity shows the map on generators `gen (A,φ) ↦ gen' (A,φ)` is
well-defined linear.  We build it via bases: extract LI subfamilies of the
two generator families spanning ⊤ (exists_linearIndependent'), then use
Gram-Schmidt-free comparison: both LI families have cardinality
`card (n1) * card κ` resp. `card n1 * card κ'`, and Gram preservation forces
`card κ = card κ'` and the bases correspond...  Simpler direct route: define
`F : (n1 × κ → ℂ) →ₗ[ℂ] (n1 × κ' → ℂ)` using `Basis.constr` on a basis of
the source built from generators by `exists_linearIndependent'` + `Basis.mk`,
sending basis vectors (subsets of generators) to the corresponding primed
generators.  Gram preservation on generators extends to all vectors, giving
isometry, hence `W`.  The full formalisation is long; we implement the key
steps: (1) LI subfamily extraction, (2) Gram preservation on span,
(3) fibre extraction of `W`, (4) unitarity from inner-product preservation. -/

/-- Entry formula for `(A ⊗ 1) *ᵥ φ` on row `(i,t)`. -/
theorem kronecker₁_mulVec_apply {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : Matrix n1 n1 ℂ) (φ : n1 × κ → ℂ) (i : n1) (t : κ) :
    ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ φ) (i, t) = ∑ a, A i a * φ (a, t) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single t]
  · simp
  · intro y _ hy
    have hne : ¬ (t = y) := Ne.symm hy
    simp [hne]
  · simp

/-- Composition of two `A ⊗ 1` actions. -/
theorem kronecker₁_comp {κ : Type} [Fintype κ] [DecidableEq κ]
    (B : Matrix n1 n1 ℂ) (ψ : n1 × κ → ℂ) (A : Matrix n1 n1 ℂ) :
    (B ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ) =
    ((B * A) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ := by
  have hmk : ∀ X Y : Matrix n1 n1 ℂ, (X ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (Y ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ
      = ((X * Y) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ := by
    intro X Y
    rw [mulVec_mulVec, ← mul_kronecker_mul]
    simp
  exact hmk B A

/-- A finite combination orthogonal (in the Gram sense) to all its own
generators is zero: the self-pairing is a sum of nonnegative terms. -/
theorem sum_eq_zero_of_gram_eq_zero {ι κ : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (gen : ι → (κ → ℂ)) (c : ι → ℂ) (u : Finset ι)
    (hdot : ∀ j, ∑ i ∈ u, c i * ((star (gen j)) ⬝ᵥ (gen i)) = 0) :
    (∑ i ∈ u, c i • gen i) = 0 := by
  have step1 : ∀ j ∈ u, (star (gen j)) ⬝ᵥ (∑ i ∈ u, c i • gen i) = 0 := by
    intro j hj
    have hexp : (star (gen j)) ⬝ᵥ (∑ i ∈ u, c i • gen i) =
        ∑ i ∈ u, c i * ((star (gen j)) ⬝ᵥ (gen i)) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hexp, hdot j]
  set w : κ → ℂ := ∑ i ∈ u, c i • gen i with hw
  have hself : (star w) ⬝ᵥ w = 0 := by
    calc (star w) ⬝ᵥ w
        = ∑ j ∈ u, (starRingEnd ℂ) (c j) * ((star (gen j)) ⬝ᵥ w) := by
          have hexp : ∀ (v : κ → ℂ), (star w) ⬝ᵥ v =
              ∑ j ∈ u, (starRingEnd ℂ) (c j) * ((star (gen j)) ⬝ᵥ v) := by
            intro v
            simp only [hw, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have h2 : star (∑ x ∈ u, c x * gen x j) =
                ∑ i ∈ u, (starRingEnd ℂ) (c i) * (starRingEnd ℂ) (gen i j) := by
              simp only [map_sum, map_mul, RCLike.star_def]
            rw [h2, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [RCLike.star_def]
            ring
          exact hexp w
      _ = 0 := Finset.sum_eq_zero fun j hj => by rw [step1 j hj]; simp
  funext x
  have hnn : ∀ y, 0 ≤ ((starRingEnd ℂ) (w y) * w y).re := by
    intro y
    rw [Complex.conj_mul', pow_two]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have h0 : (0:ℝ) ≤ ‖w y‖ * ‖w y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa using h0
  have hre : ∑ y, ((starRingEnd ℂ) (w y) * w y).re = 0 := by
    have h2 := congrArg Complex.re hself
    simp only [dotProduct, Pi.star_apply] at h2
    simpa using h2
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn y)).mp hre x (Finset.mem_univ x)
  have hnorm : ‖w x‖ ^ 2 = 0 := by
    rw [Complex.conj_mul'] at hall
    rw [pow_two] at hall ⊢
    simpa [Complex.mul_re] using hall
  exact norm_eq_zero.mp ((pow_eq_zero_iff (show (2:ℕ) ≠ 0 from by norm_num)).mp hnorm)

/-- Gram matrix of a finite combination of families. -/
theorem gram_sum {ι κ : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (v w : ι → κ → ℂ) (c d : ι → ℂ) :
    (star (∑ i, c i • v i)) ⬝ᵥ (∑ i, d i • w i)
      = ∑ j, ∑ i, (starRingEnd ℂ) (c i) * d j * ((star (v i)) ⬝ᵥ (w j)) := by
  rw [dotProduct]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, RCLike.star_def,
    Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.star_apply, RCLike.star_def]
  ring



/-- Positive-definiteness of the dot product: `⟪v,v⟫ = 0 → v = 0`. -/
theorem eq_zero_of_dot_self_eq_zero {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → ℂ) (h : (star v) ⬝ᵥ v = 0) : v = 0 := by
  funext x
  have hnn : ∀ y, 0 ≤ ((starRingEnd ℂ) (v y) * v y).re := by
    intro y
    rw [Complex.conj_mul', pow_two]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have h0 : (0:ℝ) ≤ ‖v y‖ * ‖v y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa using h0
  have hre : ∑ y, ((starRingEnd ℂ) (v y) * v y).re = 0 := by
    have h2 := congrArg Complex.re h
    simp only [dotProduct, Pi.star_apply] at h2
    simpa using h2
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn y)).mp hre x (Finset.mem_univ x)
  have hnorm : ‖v x‖ ^ 2 = 0 := by
    rw [Complex.conj_mul'] at hall
    rw [pow_two] at hall ⊢
    simpa [Complex.mul_re] using hall
  exact norm_eq_zero.mp ((pow_eq_zero_iff (show (2:ℕ) ≠ 0 from by norm_num)).mp hnorm)

/-- Moving a basis vector between fibres `n1`-components. -/
theorem kronecker₁_single_move {κ : Type} [Fintype κ] [DecidableEq κ]
    (i₀ i : n1) (t : κ) :
    ((Matrix.single i₀ i (1:ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ Pi.single (i, t) (1:ℂ))
      = Pi.single (i₀, t) 1 := by
  funext ⟨r, s⟩
  rw [kronecker₁_mulVec_apply]
  simp only [Matrix.single_apply, Pi.single_apply, Prod.eq_iff_fst_eq_snd_eq]
  by_cases hri : i₀ = r <;> by_cases hst : s = t
  · subst hri; subst hst
    simp
  · simp [hri, hst]
  · have h2 : ¬ (r = i₀) := fun h => hri h.symm
    simp [hri, hst, h2]
  · have h2 : ¬ (r = i₀) := fun h => hri h.symm
    simp [hri, hst, h2]


/-- Left-linearity of the dot product over finite sums. -/
theorem dotProduct_sum_smul {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (u : κ → ℂ) (w : ι → (κ → ℂ)) (c : ι → ℂ) (s : Finset ι) :
    (star u) ⬝ᵥ (∑ i ∈ s, c i • w i) = ∑ i ∈ s, c i * ((star u) ⬝ᵥ (w i)) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Conjugate-linearity of the dot product in the left argument over finite sums. -/
theorem star_sum_smul {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (w : ι → (κ → ℂ)) (c : ι → ℂ) (s : Finset ι) (v : κ → ℂ) :
    (star (∑ i ∈ s, c i • w i)) ⬝ᵥ v = ∑ i ∈ s, (starRingEnd ℂ) (c i) * ((star (w i)) ⬝ᵥ v) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : star (∑ x ∈ s, c x * w x j) = ∑ i ∈ s, (starRingEnd ℂ) (c i) * (starRingEnd ℂ) (w i j) := by
    simp only [map_sum, map_mul, RCLike.star_def]
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.star_def]
  ring

/-- Fibre formula for a linear map intertwining all `A ⊗ 1` actions. -/
theorem fibre_formula {κ κ' : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ']
    (F : (n1 × κ → ℂ) →ₗ[ℂ] (n1 × κ' → ℂ))
    (hFcomp : ∀ (A : Matrix n1 n1 ℂ) (ψ : n1 × κ → ℂ),
      F ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ) = (A ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (F ψ))
    (i₀ : n1)
    (x : n1 × κ → ℂ) (i : n1) (t' : κ') :
    (F x) (i, t') = ∑ t, (F (Pi.single (i₀, t) (1:ℂ))) (i₀, t') * x (i, t) := by
  classical
  have hstep : ∀ (i a : n1) (t : κ) (t' : κ'),
      (F (Pi.single (i, t) (1:ℂ))) (i, t') = (F (Pi.single (a, t) (1:ℂ))) (a, t') := by
    intro i a t t'
    have hmove : Pi.single (i, t) (1:ℂ) =
        ((Matrix.single i a (1:ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (Pi.single (a, t) (1:ℂ)) := by
      have htmp := kronecker₁_single_move i a t
      rw [htmp]
    have h2 : F (Pi.single (i, t) (1:ℂ)) =
        ((Matrix.single i a (1:ℂ)) ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (F (Pi.single (a, t) (1:ℂ))) := by
      calc F (Pi.single (i, t) (1:ℂ))
          = F (((Matrix.single i a (1:ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (Pi.single (a, t) (1:ℂ))) := by rw [hmove]
        _ = ((Matrix.single i a (1:ℂ)) ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (F (Pi.single (a, t) (1:ℂ))) := hFcomp _ _
    have h3 := congrFun h2 (i, t')
    rw [kronecker₁_mulVec_apply] at h3
    rw [h3]
    simp [Matrix.single_apply]
  have hzero : ∀ (a i : n1) (t : κ) (t' : κ'), a ≠ i →
      (F (Pi.single (a, t) (1:ℂ))) (i, t') = 0 := by
    intro a i t t' hai
    have hmove : Pi.single (a, t) (1:ℂ) =
        ((Matrix.single a a (1:ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (Pi.single (a, t) (1:ℂ)) := by
      have htmp := kronecker₁_single_move a a t
      rw [htmp]
    have h2 : F (Pi.single (a, t) (1:ℂ)) =
        ((Matrix.single a a (1:ℂ)) ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (F (Pi.single (a, t) (1:ℂ))) := by
      have e1 : F (Pi.single (a, t) (1:ℂ)) =
          F (((Matrix.single a a (1:ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (Pi.single (a, t) (1:ℂ))) :=
        congrArg F hmove
      exact e1.trans (hFcomp _ _)
    have h3 := congrFun h2 (i, t')
    rw [kronecker₁_mulVec_apply] at h3
    rw [h3]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c = a
    · have h1 : ¬ (a = i) := hai
      simp [hc, h1]
    · have h1 : ¬ (a = c) := fun h => hc h.symm
      simp [h1]
  have hx : x = ∑ p : n1 × κ, x p • Pi.single p (1:ℂ) := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Finset.sum_ite_eq']
    simp
  have hFx : F x = ∑ p : n1 × κ, x p • F (Pi.single p (1:ℂ)) := by
    have h1 : F (∑ p : n1 × κ, x p • Pi.single p (1:ℂ)) = ∑ p : n1 × κ, x p • F (Pi.single p (1:ℂ)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul]
    rw [← hx] at h1
    exact h1
  rw [hFx]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [hstep i i₀ t t']
    ring
  · intro a _ hai
    apply Finset.sum_eq_zero
    intro t _
    rw [hzero a i t t' hai]
    simp
  · simp


/-- Expanding `(A ⊗ 1) *ᵥ ψ` in the matrix-unit basis of `A`. -/
theorem kronecker₁_mulVec_expandA {κ : Type} [Fintype κ] [DecidableEq κ]
    (ψ : n1 × κ → ℂ) (A : Matrix n1 n1 ℂ) :
    (A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ
      = ∑ i, ∑ a, A i a • ((Matrix.single i a (1:ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ := by
  classical
  funext ⟨r, t⟩
  rw [kronecker₁_mulVec_apply A ψ r t]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hR : ∀ i a : n1, (((Matrix.single i a (1:ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ) (r, t)
      = if r = i then ψ (a, t) else 0 := by
    intro i a
    rw [kronecker₁_mulVec_apply]
    by_cases hri : r = i
    · subst hri
      simp only [if_true]
      rw [Finset.sum_eq_single a]
      · simp [Matrix.single_apply]
      · intro a' _ ha'
        have hne : a ≠ a' := fun h => ha' h.symm
        simp [Matrix.single_apply, hne]
      · simp
    · simp only [if_neg hri]
      apply Finset.sum_eq_zero
      intro a' _
      have hne : ¬ (i = r) := fun h => hri h.symm
      simp [Matrix.single_apply, hne]
  have step : (∑ i, ∑ a, A i a * (((Matrix.single i a (1:ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ) (r, t))
      = ∑ i, ∑ a, A i a * (if r = i then ψ (a, t) else 0) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by rw [hR i a]
  rw [step]
  symm
  rw [Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro a _
    have hne : ¬ (r = i) := fun h => hi h.symm
    simp [hne]
  · simp

/-- Expanding `(B ⊗ 1) *ᵥ (V *ᵥ φ)` in the basis of `φ`. -/
theorem kronecker₁_mulVec_expandφ {κ : Type} [Fintype κ] [DecidableEq κ]
    (V : Matrix (n1 × κ) n2 ℂ) (φ : n2 → ℂ) (B : Matrix n1 n1 ℂ) :
    (B ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ φ)
      = ∑ b, φ b • ((B ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ Pi.single b (1:ℂ))) := by
  classical
  have hφ : φ = ∑ b, φ b • Pi.single b (1:ℂ) := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Finset.sum_ite_eq']
    simp
  calc (B ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ φ)
      = (((B ⊗ₖ (1 : Matrix κ κ ℂ)).mulVecLin).comp V.mulVecLin) φ := rfl
    _ = (((B ⊗ₖ (1 : Matrix κ κ ℂ)).mulVecLin).comp V.mulVecLin) (∑ b, φ b • Pi.single b (1:ℂ)) := by
        conv_lhs => rw [hφ]
    _ = ∑ b, φ b • (((B ⊗ₖ (1 : Matrix κ κ ℂ)).mulVecLin).comp V.mulVecLin) (Pi.single b (1:ℂ)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul]
    _ = ∑ b, φ b • ((B ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ Pi.single b (1:ℂ))) := rfl

/-- Dimension bound for a minimal dilation: the specific generators
`gen (E i a, e_b)` indexed by `(n1 × n1) × n2` already span `⊤`, since every
`gen (A, φ)` is a combination of them by the two expansions above. -/
theorem card_le_of_minimal {κ : Type} [Fintype κ] [DecidableEq κ]
    (V : Matrix (n1 × κ) n2 ℂ) (hmin : IsMinimalDilation V) :
    Fintype.card κ ≤ Fintype.card n1 ^ 2 * Fintype.card n2 := by
  classical
  -- specific generator family
  set w : (n1 × n1) × n2 → (n1 × κ → ℂ) :=
    fun p => ((Matrix.single p.1.1 p.1.2 (1:ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ Pi.single p.2 (1:ℂ)) with hw
  have hgen_mem : ∀ A φ, (A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ φ) ∈ Submodule.span ℂ (Set.range w) := by
    intro A φ
    rw [kronecker₁_mulVec_expandφ V φ A]
    apply Submodule.sum_mem
    intro b _
    apply Submodule.smul_mem
    rw [kronecker₁_mulVec_expandA (V *ᵥ Pi.single b (1:ℂ)) A]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro a _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨((i, a), b), rfl⟩
  have hspanw : Submodule.span ℂ (Set.range w) = ⊤ := by
    have hle : Submodule.span ℂ {v : n1 × κ → ℂ | ∃ (A : Matrix n1 n1 ℂ) (φ : n2 → ℂ),
        v = (A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ φ)} ≤ Submodule.span ℂ (Set.range w) := by
      apply Submodule.span_le.mpr
      rintro v ⟨A, φ, rfl⟩
      exact hgen_mem A φ
    rw [hmin] at hle
    exact eq_top_iff.mpr (fun x _ => hle Submodule.mem_top)
  have hfin : Module.finrank ℂ (n1 × κ → ℂ) ≤ Fintype.card ((n1 × n1) × n2) :=
    finrank_le_of_span_eq_top hspanw
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod] at hfin
  -- `card n1 * card κ ≤ (card n1 * card n1) * card n2`; cancel `card n1 > 0`.
  have hn1 : 0 < Fintype.card n1 := Fintype.card_pos
  have hmul : Fintype.card n1 * Fintype.card κ ≤ Fintype.card n1 * (Fintype.card n1 * Fintype.card n2) := by
    have h2 : (Fintype.card n1 * Fintype.card n1) * Fintype.card n2
        = Fintype.card n1 * (Fintype.card n1 * Fintype.card n2) := by ring
    omega
  have hle := Nat.le_of_mul_le_mul_left hmul hn1
  calc Fintype.card κ ≤ Fintype.card n1 * Fintype.card n2 := hle
    _ ≤ Fintype.card n1 ^ 2 * Fintype.card n2 := by
        apply Nat.mul_le_mul_right
        calc Fintype.card n1 = Fintype.card n1 * 1 := by ring
          _ ≤ Fintype.card n1 * Fintype.card n1 := Nat.mul_le_mul_left _ hn1
          _ = Fintype.card n1 ^ 2 := by ring

theorem exists_unitary_of_minimal {κ κ' : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ']
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ)
    {V : Matrix (n1 × κ) n2 ℂ} {V' : Matrix (n1 × κ') n2 ℂ}
    (hV : IsStinespringDilation T V) (hV' : IsStinespringDilation T V')
    (hmin : IsMinimalDilation V) (hmin' : IsMinimalDilation V') :
    ∃ W : Matrix κ' κ ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      V' = ((1 : Matrix n1 n1 ℂ) ⊗ₖ W) * V := by
  classical
  -- Generator families
  set gen : (Matrix n1 n1 ℂ × (n2 → ℂ)) → (n1 × κ → ℂ) :=
    fun q => (q.1 ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ q.2) with hgen
  set gen' : (Matrix n1 n1 ℂ × (n2 → ℂ)) → (n1 × κ' → ℂ) :=
    fun q => (q.1 ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (V' *ᵥ q.2) with hgen'
  have hset : {v : n1 × κ → ℂ | ∃ (A : Matrix n1 n1 ℂ) (φ : n2 → ℂ),
      v = (A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ φ)} = Set.range gen := by
    ext w
    constructor
    · rintro ⟨A, φ, rfl⟩
      exact ⟨(A, φ), rfl⟩
    · rintro ⟨⟨A, φ⟩, rfl⟩
      exact ⟨A, φ, rfl⟩
  have hspan : Submodule.span ℂ (Set.range gen) = ⊤ := by
    rw [← hset]
    exact hmin
  have hset' : {v : n1 × κ' → ℂ | ∃ (A : Matrix n1 n1 ℂ) (φ : n2 → ℂ),
      v = (A ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (V' *ᵥ φ)} = Set.range gen' := by
    ext w
    constructor
    · rintro ⟨A, φ, rfl⟩
      exact ⟨(A, φ), rfl⟩
    · rintro ⟨⟨A, φ⟩, rfl⟩
      exact ⟨A, φ, rfl⟩
  have hspan' : Submodule.span ℂ (Set.range gen') = ⊤ := by
    rw [← hset']
    exact hmin'
  -- Gram preservation on generators
  have hgram_gen : ∀ q₁ q₂ : Matrix n1 n1 ℂ × (n2 → ℂ),
      (star (gen q₁)) ⬝ᵥ (gen q₂) = (star (gen' q₁)) ⬝ᵥ (gen' q₂) := by
    intro ⟨A₁, φ⟩ ⟨A₂, ψ⟩
    rw [hgen, hgen']
    simp only []
    rw [gram_identity T hV A₁ A₂ φ ψ, gram_identity T hV' A₁ A₂ φ ψ]
  -- LI subfamily of source generators (same index will work for target by Gram)
  obtain ⟨ι, a, hainj, hspana, hLI⟩ := exists_linearIndependent' ℂ gen
  haveI : Finite ι := hLI.finite
  haveI : Fintype ι := Fintype.ofFinite ι
  haveI : DecidableEq ι := Classical.decEq ι
  set b : Module.Basis ι ℂ (n1 × κ → ℂ) := Module.Basis.mk hLI (by rw [hspana, hspan]) with hb
  have hb_apply : ∀ i, b i = gen (a i) := fun i => Module.Basis.mk_apply _ _ _
  -- target family with same index: gen' ∘ a is LI (Gram preserved) and spans ⊤
  have hLI' : LinearIndependent ℂ (gen' ∘ a) := by
    rw [linearIndependent_iff']
    intro u c hsum t ht
    -- Gram transfer: for each j, coefficients dotted with Gram of gen∘a vanish
    have hdot : ∀ j : ι, ∑ i ∈ u, c i * ((star (gen (a j))) ⬝ᵥ (gen (a i))) = 0 := by
      intro j
      have h1 : (star (gen' (a j))) ⬝ᵥ (∑ i ∈ u, c i • (gen' ∘ a) i) = 0 := by
        have hsum' : (∑ i ∈ u, c i • (gen' ∘ a) i) = 0 := hsum
        rw [hsum']
        simp [dotProduct]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.star_apply, Function.comp_apply] at h1
      rw [Finset.sum_comm] at h1
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg := hgram_gen (a j) (a i)
      simp only [dotProduct, Pi.star_apply] at hg
      calc c i * ((star (gen (a j))) ⬝ᵥ (gen (a i)))
          = c i * (∑ x, star (gen' (a j) x) * gen' (a i) x) := by
            simp only [dotProduct, Pi.star_apply]
            rw [← hg]
        _ = ∑ x, star (gen' (a j) x) * (c i * gen' (a i) x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
    -- Now ∑_i c_i • gen(a i) is orthogonal to all gen(a j); but we need c_t = 0.
    -- Use LI of gen∘a via its basis repr: the vector w := ∑ i ∈ u, c i • gen(a i) has
    -- coordinates c; vanishing Gram against basis vectors... 
    -- Simpler: w is in span, and ⟪gen(a j), w⟫ = 0 ∀j. Since gen∘a spans ⊤ (hspana+hspan),
    -- w is orthogonal to itself? ⟪w,w⟫ = ∑_j conj(c_j)?? Use expansion of w in basis:
    -- w = ∑_{i} (coord) — but coord of ∑ c_i gen(a i) is c (LI). And ⟪gen(a j), w⟫=0 ∀j gives,
    -- expanding w = ∑_i d_i gen(a i) with d_i = if i∈u then c i else 0, the Gram system G d = 0
    -- with G invertible (LI family Gram is... ) — instead directly: consider functional
    -- f(v) = ⟪w, v⟫... w ⊥ span = ⊤, so w ⊥ w, so w = 0 by positive definiteness of dotProduct!
    have hw0 : (∑ i ∈ u, c i • (gen ∘ a) i) = 0 := by
      have hdot' : ∀ j, ∑ i ∈ u, c i * ((star ((gen ∘ a) j)) ⬝ᵥ ((gen ∘ a) i)) = 0 := hdot
      exact sum_eq_zero_of_gram_eq_zero (gen ∘ a) c u hdot'
    -- LI of gen∘a applied to hw0
    have := (linearIndependent_iff' (v := gen ∘ a)).mp hLI u c hw0 t ht
    exact this
  -- Cardinalities: `card ι = card n1 * card κ` from the source basis.
  have hcardι : Fintype.card ι = Fintype.card n1 * Fintype.card κ := by
    have h1 : Module.finrank ℂ (n1 × κ → ℂ) = Fintype.card (n1 × κ) :=
      Module.finrank_fintype_fun_eq_card ℂ
    have h3 := finrank_span_eq_card (R := ℂ) (b := fun i => (b i)) b.linearIndependent
    rw [b.span_eq, finrank_top] at h3
    rw [Fintype.card_prod] at h1
    omega
  -- Symmetric extraction on the target side, same Gram argument.
  obtain ⟨ι₂, a₂, ha₂inj, hspan2, hLI2⟩ := exists_linearIndependent' ℂ gen'
  haveI : Finite ι₂ := hLI2.finite
  haveI : Fintype ι₂ := Fintype.ofFinite ι₂
  haveI : DecidableEq ι₂ := Classical.decEq ι₂
  set b₂ : Module.Basis ι₂ ℂ (n1 × κ' → ℂ) := Module.Basis.mk hLI2 (by rw [hspan2, hspan']) with hb₂
  have hb₂_apply : ∀ i, b₂ i = gen' (a₂ i) := fun i => Module.Basis.mk_apply _ _ _
  have hLI2' : LinearIndependent ℂ (gen ∘ a₂) := by
    rw [linearIndependent_iff']
    intro u c hsum t ht
    have hdot : ∀ j : ι₂, ∑ i ∈ u, c i * ((star (gen' (a₂ j))) ⬝ᵥ (gen' (a₂ i))) = 0 := by
      intro j
      have h1 : (star (gen (a₂ j))) ⬝ᵥ (∑ i ∈ u, c i • (gen ∘ a₂) i) = 0 := by
        have hsum' : (∑ i ∈ u, c i • (gen ∘ a₂) i) = 0 := hsum
        rw [hsum']
        simp [dotProduct]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.star_apply, Function.comp_apply] at h1
      rw [Finset.sum_comm] at h1
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg := hgram_gen (a₂ j) (a₂ i)
      simp only [dotProduct, Pi.star_apply] at hg
      calc c i * ((star (gen' (a₂ j))) ⬝ᵥ (gen' (a₂ i)))
          = c i * (∑ x, star (gen (a₂ j) x) * gen (a₂ i) x) := by
            simp only [dotProduct, Pi.star_apply]
            rw [hg]
        _ = ∑ x, star (gen (a₂ j) x) * (c i * gen (a₂ i) x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
    have hw0 : (∑ i ∈ u, c i • (gen' ∘ a₂) i) = 0 := by
      have hdot' : ∀ j, ∑ i ∈ u, c i * ((star ((gen' ∘ a₂) j)) ⬝ᵥ ((gen' ∘ a₂) i)) = 0 := hdot
      exact sum_eq_zero_of_gram_eq_zero (gen' ∘ a₂) c u hdot'
    have := (linearIndependent_iff' (v := gen' ∘ a₂)).mp hLI2 u c hw0 t ht
    exact this
  have hcardι₂ : Fintype.card ι₂ = Fintype.card n1 * Fintype.card κ' := by
    have h1 : Module.finrank ℂ (n1 × κ' → ℂ) = Fintype.card (n1 × κ') :=
      Module.finrank_fintype_fun_eq_card ℂ
    have h3 := finrank_span_eq_card (R := ℂ) (b := fun i => (b₂ i)) b₂.linearIndependent
    rw [b₂.span_eq, finrank_top] at h3
    rw [Fintype.card_prod] at h1
    omega
  -- `F` (source basis → corresponding target generators) is an isometry on the basis,
  -- hence injective; symmetrically `G`.  So both finranks coincide and `card κ = card κ'`.
  -- (The isometry property is proved just below; we record the cardinality consequence there.)
  -- Coefficient transfer: every `gen' q` is the same combination of `gen' ∘ a`
  -- as `gen q` is of `gen ∘ a`.  Hence `range gen' ⊆ span (gen' ∘ a)`, so the span is `⊤`.
  have htransfer : ∀ q, gen' q = ∑ i, (b.repr (gen q)) i • gen' (a i) := by
    intro q
    -- candidate combination and its source analogue
    set cq : ι → ℂ := fun i => (b.repr (gen q)) i with hcq
    have hgenq : gen q = ∑ i, cq i • gen (a i) := by
      have h : (∑ i, cq i • b i) = ∑ i, cq i • gen (a i) :=
        Finset.sum_congr rfl fun i _ => by rw [hb_apply i]
      rw [b.sum_repr (gen q)] at h
      exact h
    -- difference on target side
    set m : n1 × κ' → ℂ := gen' q - ∑ i, cq i • gen' (a i) with hm
    -- `m` pairs to zero against every `gen' (a₂ j)`:
    have hpairm : ∀ j, (star (gen' (a₂ j))) ⬝ᵥ m = 0 := by
      intro j
      rw [hm, dotProduct_sub, dotProduct_sum_smul]
      have hg1 : (star (gen' (a₂ j))) ⬝ᵥ (gen' q) = (star (gen (a₂ j))) ⬝ᵥ (gen q) := by
        have hg := hgram_gen (a₂ j) q
        exact hg.symm
      have hg2 : ∀ i, (star (gen' (a₂ j))) ⬝ᵥ (gen' (a i)) = (star (gen (a₂ j))) ⬝ᵥ (gen (a i)) :=
        fun i => (hgram_gen (a₂ j) (a i)).symm
      rw [hg1]
      -- `∑ i, cq i * ⟪gen'(a₂j), gen'(a i)⟫ = ⟪gen(a₂j), ∑ i, cq i • gen(a i)⟫`:
      have hsum : (∑ i, cq i * ((star (gen' (a₂ j))) ⬝ᵥ (gen' (a i))))
          = (star (gen (a₂ j))) ⬝ᵥ (∑ i, cq i • gen (a i)) := by
        rw [dotProduct_sum_smul]
        exact Finset.sum_congr rfl fun i _ => by rw [hg2 i]
      rw [hsum, ← hgenq, sub_self]
    -- expand `m` in the target basis `b₂` and conclude `m = 0`
    have hm_expand : m = ∑ i, (b₂.repr m) i • gen' (a₂ i) := by
      have h : (∑ i, (b₂.repr m) i • b₂ i) = ∑ i, (b₂.repr m) i • gen' (a₂ i) :=
        Finset.sum_congr rfl fun i _ => by rw [hb₂_apply i]
      rw [b₂.sum_repr m] at h
      exact h
    have hdot : ∀ j, ∑ i ∈ Finset.univ, (b₂.repr m) i * ((star (gen' (a₂ j))) ⬝ᵥ (gen' (a₂ i))) = 0 := by
      intro j
      have hexp : (star (gen' (a₂ j))) ⬝ᵥ m
          = ∑ i ∈ Finset.univ, (b₂.repr m) i * ((star (gen' (a₂ j))) ⬝ᵥ (gen' (a₂ i))) := by
        have hstep : (star (gen' (a₂ j))) ⬝ᵥ (∑ i, (b₂.repr m) i • gen' (a₂ i))
            = ∑ i ∈ Finset.univ, (b₂.repr m) i * ((star (gen' (a₂ j))) ⬝ᵥ (gen' (a₂ i))) :=
          dotProduct_sum_smul _ _ _ _
        rw [← hm_expand] at hstep
        exact hstep
      rw [← hexp]
      exact hpairm j
    have hm0 : m = 0 := by
      have h0 := sum_eq_zero_of_gram_eq_zero (fun i => gen' (a₂ i)) (fun i => (b₂.repr m) i) Finset.univ hdot
      rw [← hm_expand] at h0
      exact h0
    -- `m = 0` gives the claim
    have : gen' q - ∑ i, cq i • gen' (a i) = 0 := hm0
    exact sub_eq_zero.mp this
  have hspan'ι : Submodule.span ℂ (Set.range (gen' ∘ a)) = ⊤ := by
    have hle : Submodule.span ℂ (Set.range gen') ≤ Submodule.span ℂ (Set.range (gen' ∘ a)) := by
      apply Submodule.span_le.mpr
      rintro y ⟨q, rfl⟩
      rw [htransfer q]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨i, rfl⟩
    rw [hspan'] at hle
    exact eq_top_iff.mpr (fun x _ => hle Submodule.mem_top)
  -- The linear map `F` from the source basis to `gen' ∘ a`.
  obtain ⟨i₀⟩ : Nonempty n1 := inferInstance
  let F : (n1 × κ → ℂ) →ₗ[ℂ] (n1 × κ' → ℂ) := b.constr ℂ (gen' ∘ a)
  have hFb : ∀ i, F (b i) = gen' (a i) := fun i => Module.Basis.constr_basis b ℂ _ i
  have hFgena : ∀ i, F (gen (a i)) = gen' (a i) := by
    intro i
    rw [← hb_apply i]
    exact hFb i
  -- Gram preservation for all vectors, by linearity from the basis.
  have hgram_basis : ∀ i j, (star (gen (a i))) ⬝ᵥ (gen (a j)) = (star (gen' (a i))) ⬝ᵥ (gen' (a j)) :=
    fun i j => hgram_gen (a i) (a j)
  have hgram : ∀ x y : n1 × κ → ℂ, (star (F x)) ⬝ᵥ (F y) = (star x) ⬝ᵥ y := by
    intro x y
    have hx : x = ∑ i, (b.repr x) i • gen (a i) := by
      have h : (∑ i, (b.repr x) i • b i) = ∑ i, (b.repr x) i • gen (a i) :=
        Finset.sum_congr rfl fun i _ => by rw [hb_apply i]
      rw [b.sum_repr x] at h
      exact h
    have hy : y = ∑ i, (b.repr y) i • gen (a i) := by
      have h : (∑ i, (b.repr y) i • b i) = ∑ i, (b.repr y) i • gen (a i) :=
        Finset.sum_congr rfl fun i _ => by rw [hb_apply i]
      rw [b.sum_repr y] at h
      exact h
    have hFx : F x = ∑ i, (b.repr x) i • gen' (a i) := by
      have h1 : F (∑ i, (b.repr x) i • gen (a i)) = ∑ i, (b.repr x) i • gen' (a i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hFgena i]
      rw [← hx] at h1
      exact h1
    have hFy : F y = ∑ i, (b.repr y) i • gen' (a i) := by
      have h1 : F (∑ i, (b.repr y) i • gen (a i)) = ∑ i, (b.repr y) i • gen' (a i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hFgena i]
      rw [← hy] at h1
      exact h1
    rw [hFx, hFy]
    conv_rhs => rw [hx, hy]
    rw [gram_sum _ _ _ _, gram_sum _ _ _ _]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hgram_basis i j]
  -- Intertwining: `F (gen q) = gen' q` for subfamily generators, then for all
  -- generators by the Gram argument applied to `A • ψ` (via `gen (A*B,ψ)`).
  have hFgen : ∀ q, F (gen q) = gen' q := by
    intro q
    -- Both sides have same Gram pairings against all `gen' (a j)`, and those span;
    -- the difference `d = F (gen q) - gen' q` pairs to `0` with `gen' (a j)` for all `j`,
    -- hence `d` is orthogonal to `span (gen' ∘ a) = ⊤`, so `⟪d,d⟫ = 0`, so `d = 0`.
    -- We use the dot-product self-pairing vanishing lemma in span form:
    -- expand `F (gen q)` and `gen‘ q` in basis `gen' ∘ a`?  Direct route:
    -- pair `F (gen q)` with `gen' (a j)`:
    have hpairF : ∀ j, (star (gen' (a j))) ⬝ᵥ (F (gen q)) = (star (gen (a j))) ⬝ᵥ (gen q) := by
      intro j
      have h1 : (star (gen' (a j))) ⬝ᵥ (F (gen q)) = (star (F (gen (a j)))) ⬝ᵥ (F (gen q)) := by
        rw [hFgena j]
      rw [h1, hgram]
    have hpair' : ∀ j, (star (gen' (a j))) ⬝ᵥ (gen' q) = (star (gen (a j))) ⬝ᵥ (gen q) := by
      intro j
      have hg := hgram_gen (a j) q
      exact hg.symm
    -- Hence for `d := F (gen q) - gen' q`, `⟪gen' (a j), d⟫ = 0` for all `j`.
    -- Expand `d` itself in the target basis `gen' ∘ a` (which spans `⊤`):
    haveI : Finite ι := inferInstance
    -- Basis of target from `hLI'` and `hspan'ι`.
    let b' : Module.Basis ι ℂ (n1 × κ' → ℂ) :=
      Module.Basis.mk hLI' (by rw [hspan'ι])
    have hb'_apply : ∀ i, b' i = gen' (a i) := fun i => Module.Basis.mk_apply _ _ _
    set d : n1 × κ' → ℂ := F (gen q) - gen' q with hd
    have hd_expand : d = ∑ i, (b'.repr d) i • gen' (a i) := by
      have h : (∑ i, (b'.repr d) i • b' i) = ∑ i, (b'.repr d) i • gen' (a i) :=
        Finset.sum_congr rfl fun i _ => by rw [hb'_apply i]
      rw [b'.sum_repr d] at h
      exact h
    have hpaird : ∀ j, (star (gen' (a j))) ⬝ᵥ d = 0 := by
      intro j
      rw [hd, dotProduct_sub, hpairF j, hpair' j, sub_self]
    -- `d = 0` directly from the Gram-vanishing lemma applied to its `b'`-expansion.
    have hd0 : d = 0 := by
      have hdot : ∀ j, ∑ i ∈ Finset.univ, (b'.repr d) i * ((star (gen' (a j))) ⬝ᵥ (gen' (a i))) = 0 := by
        intro j
        have hexp : (star (gen' (a j))) ⬝ᵥ d
            = ∑ i ∈ Finset.univ, (b'.repr d) i * ((star (gen' (a j))) ⬝ᵥ (gen' (a i))) := by
          have hstep : (star (gen' (a j))) ⬝ᵥ (∑ i, (b'.repr d) i • gen' (a i))
              = ∑ i ∈ Finset.univ, (b'.repr d) i * ((star (gen' (a j))) ⬝ᵥ (gen' (a i))) :=
            dotProduct_sum_smul _ _ _ _
          rw [← hd_expand] at hstep
          exact hstep
        rw [← hexp]
        exact hpaird j
      have h0 := sum_eq_zero_of_gram_eq_zero (fun i => gen' (a i)) (fun i => (b'.repr d) i) Finset.univ hdot
      rw [← hd_expand] at h0
      exact h0
    -- `d = 0` means `F (gen q) = gen' q`
    have : F (gen q) - gen' q = 0 := hd0
    exact sub_eq_zero.mp this
  -- Intertwining for all `A`: from `hFgen` on generators.
  have hFcomp : ∀ (A : Matrix n1 n1 ℂ) (ψ : n1 × κ → ℂ),
      F ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ) = (A ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (F ψ) := by
    intro A ψ
    -- Every `ψ` is a combination of generators `gen (B, φ) = (B⊗1) V φ`;
    -- `ψ` itself need not be a generator.  Instead: the two linear maps
    -- `ψ ↦ F ((A⊗1) ψ)` and `ψ ↦ (A⊗1)(F ψ)` agree on generators
    -- `gen (B,φ)` (since `(A⊗1) gen (B,φ) = gen (A*B,φ)` by `kronecker₁_comp`),
    -- and generators span `⊤`, so they agree everywhere.
    let G1 : (n1 × κ → ℂ) →ₗ[ℂ] (n1 × κ' → ℂ) :=
      F ∘ₗ (A ⊗ₖ (1 : Matrix κ κ ℂ)).mulVecLin
    let G2 : (n1 × κ → ℂ) →ₗ[ℂ] (n1 × κ' → ℂ) :=
      (A ⊗ₖ (1 : Matrix κ' κ' ℂ)).mulVecLin ∘ₗ F
    have hG : G1 = G2 := by
      apply LinearMap.ext_on hspan
      rintro x ⟨⟨B, φ⟩, rfl⟩
      -- `x = gen (B,φ) = (B⊗1) *ᵥ (V *ᵥ φ)`
      show F ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ gen (B, φ)) =
        (A ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (F (gen (B, φ)))
      have hgenBF : gen (B, φ) = (B ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ φ) := rfl
      have hgenAB : gen (A * B, φ) = ((A * B) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ φ) := rfl
      have hgen'AB : gen' (A * B, φ) = ((A * B) ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (V' *ᵥ φ) := rfl
      have hgen'BF : gen' (B, φ) = (B ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (V' *ᵥ φ) := rfl
      calc F ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ gen (B, φ))
          = F (((A * B) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (V *ᵥ φ)) := by
            rw [hgenBF, kronecker₁_comp]
        _ = F (gen (A * B, φ)) := by rw [hgenAB]
        _ = gen' (A * B, φ) := hFgen (A * B, φ)
        _ = ((A * B) ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (V' *ᵥ φ) := hgen'AB
        _ = (A ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ ((B ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (V' *ᵥ φ)) := by
            rw [kronecker₁_comp]
        _ = (A ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (gen' (B, φ)) := by rw [hgen'BF]
        _ = (A ⊗ₖ (1 : Matrix κ' κ' ℂ)) *ᵥ (F (gen (B, φ))) := by rw [hFgen (B, φ)]
    have hψ := LinearMap.congr_fun hG ψ
    simpa [G1, G2] using hψ
  -- The fibre matrix `W`.
  obtain ⟨i₀⟩ : Nonempty n1 := inferInstance
  set W : Matrix κ' κ ℂ := Matrix.of fun t' t => (F (Pi.single (i₀, t) (1:ℂ))) (i₀, t') with hWdef
  have hWapply : ∀ t' t, W t' t = (F (Pi.single (i₀, t) (1:ℂ))) (i₀, t') := fun t' t => rfl
  -- Fibre formula with this `W`.
  have hfibre : ∀ (x : n1 × κ → ℂ) (i : n1) (t' : κ'),
      (F x) (i, t') = ∑ t, W t' t * x (i, t) := by
    intro x i t'
    rw [fibre_formula F hFcomp i₀ x i t']
    exact Finset.sum_congr rfl fun t _ => by rw [hWapply t' t]
  -- `Wᴴ * W = 1` from Gram preservation on fibre basis vectors.
  have hWW : Wᴴ * W = 1 := by
    ext t₁ t₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    have h := hgram (Pi.single (i₀, t₁) (1:ℂ)) (Pi.single (i₀, t₂) (1:ℂ))
    -- RHS: `⟪e_{i₀,t₁}, e_{i₀,t₂}⟫ = if t₁ = t₂ then 1 else 0`
    have hRHS : (star (Pi.single (i₀, t₁) (1:ℂ))) ⬝ᵥ (Pi.single (i₀, t₂) (1:ℂ))
        = if t₁ = t₂ then 1 else 0 := by
      by_cases h12 : t₁ = t₂
      · subst h12
        simp [dotProduct, Pi.star_apply, Pi.single_apply]
      · have h21 : ¬ (t₂ = t₁) := fun h => h12 h.symm
        simp only [dotProduct, Pi.star_apply, Pi.single_apply, if_neg h12]
        apply Finset.sum_eq_zero
        intro x _
        by_cases hx1 : x = (i₀, t₂)
        · subst hx1
          simp [h21]
        · simp [hx1]
    -- LHS sum over `n1 × κ'` collapses to sum over `κ'` at first component `i₀`
    -- PLUS the fibre entries at other `a ≠ i₀` vanish by `hzero`-type argument:
    -- in fact `hfibre` already used that; here redo directly:
    -- `(F e_{i₀,t}) (a,t') = 0` for `a ≠ i₀` is the same vanishing as in `fibre_formula`.
    -- We instead compute `⟪F e, F e⟫` via `hfibre` applied to `x = F e`? No:
    -- use `hfibre` for `x = e_{i₀,t₁}` at `(a,t')`: `(F e)(a,t') = ∑ t, W t' t * e_{i₀,t₁}(a,t)`,
    -- which is `0` unless `a = i₀`, in which case `W t' t₁`.  (Shown inline below.)
    have hFe : ∀ (t : κ) (a : n1) (t' : κ'),
        (F (Pi.single (i₀, t) (1:ℂ))) (a, t') = if a = i₀ then W t' t else 0 := by
      intro t a t'
      rw [hfibre (Pi.single (i₀, t) (1:ℂ)) a t']
      by_cases hai : a = i₀
      · subst hai
        simp only [if_pos rfl]
        rw [Finset.sum_eq_single t]
        · simp [Pi.single_apply]
        · intro s _ hs
          simp [Pi.single_apply, hs]
        · simp
      · simp only [if_neg hai]
        apply Finset.sum_eq_zero
        intro s _
        have hne : ¬ ((a, s) = (i₀, t)) := by
          intro hh
          exact hai (Prod.mk.inj hh).1
        simp [Pi.single_apply, hne]
    rw [hRHS] at h
    -- `h : ⟪F e₁, F e₂⟫ = if t₁ = t₂ then 1 else 0`; LHS expands:
    have hLHS : (star (F (Pi.single (i₀, t₁) (1:ℂ)))) ⬝ᵥ (F (Pi.single (i₀, t₂) (1:ℂ)))
        = ∑ t', star (W t' t₁) * W t' t₂ := by
      simp only [dotProduct, Pi.star_apply]
      rw [Fintype.sum_prod_type]
      -- `∑ a, ∑ t', ...` ; terms with `a ≠ i₀` vanish by `hFe`
      rw [Finset.sum_eq_single i₀]
      · refine Finset.sum_congr rfl fun t' _ => ?_
        rw [hFe t₁ i₀ t', hFe t₂ i₀ t']
        simp
      · intro a _ hai
        apply Finset.sum_eq_zero
        intro t' _
        rw [hFe t₁ a t']
        simp [hai]
      · simp
    rw [hLHS] at h
    exact h
  -- `W * Wᴴ = 1` by finite-dimensionality (`card κ = card κ'` from the two finrank computations).
  have hcardκ : Fintype.card κ = Fintype.card κ' := by
    have c1 : Fintype.card ι = Fintype.card n1 * Fintype.card κ := hcardι
    have c2 : Fintype.card ι = Fintype.card n1 * Fintype.card κ' := by
      have h3 := finrank_span_eq_card (R := ℂ) (b := gen' ∘ a) hLI'
      rw [hspan'ι, finrank_top] at h3
      have h4 : Module.finrank ℂ (n1 × κ' → ℂ) = Fintype.card (n1 × κ') :=
        Module.finrank_fintype_fun_eq_card ℂ
      rw [Fintype.card_prod] at h4
      omega
    have hn1 : 0 < Fintype.card n1 := Fintype.card_pos
    have hmul : Fintype.card n1 * Fintype.card κ = Fintype.card n1 * Fintype.card κ' := by omega
    exact Nat.mul_left_cancel hn1 hmul
  have hWW' : W * Wᴴ = 1 := by
    have h := (Matrix.mul_eq_one_comm_of_card_eq κ κ' ℂ hcardκ).mp hWW
    exact h
  -- `V' = (1 ⊗ₖ W) * V`
  have hV'eq : V' = ((1 : Matrix n1 n1 ℂ) ⊗ₖ W) * V := by
    ext ⟨i, t'⟩ b
    -- LHS entry: `V' (i,t') b = (V' *ᵥ Pi.single b 1) (i,t')`
    have hL : V' (i, t') b = (V' *ᵥ Pi.single b (1:ℂ)) (i, t') := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hx
        simp [hx]
      · simp
    have hR : (((1 : Matrix n1 n1 ℂ) ⊗ₖ W) * V) (i, t') b
        = ((((1 : Matrix n1 n1 ℂ) ⊗ₖ W) * V) *ᵥ Pi.single b (1:ℂ)) (i, t') := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hx
        simp [hx]
      · simp
    rw [hL, hR]
    -- `V' *ᵥ e_b = gen' (1, e_b)`, and `((1⊗W)*V) *ᵥ e_b` entrywise via `hfibre`
    have hgen'1 : V' *ᵥ Pi.single b (1:ℂ) = gen' (1, Pi.single b (1:ℂ)) := by
      rw [hgen']
      simp
    have hgen1 : V *ᵥ Pi.single b (1:ℂ) = gen (1, Pi.single b (1:ℂ)) := by
      rw [hgen]
      simp
    have hF1 : F (gen (1, Pi.single b (1:ℂ))) = gen' (1, Pi.single b (1:ℂ)) := hFgen _
    -- RHS vector entry:
    have hRvec : ((((1 : Matrix n1 n1 ℂ) ⊗ₖ W) * V) *ᵥ Pi.single b (1:ℂ)) (i, t')
        = ∑ t, W t' t * (V *ᵥ Pi.single b (1:ℂ)) (i, t) := by
      have hmk : ∀ (M : Matrix (n1 × κ') (n1 × κ) ℂ),
          (M * V) *ᵥ Pi.single b (1:ℂ) = M *ᵥ (V *ᵥ Pi.single b (1:ℂ)) := by
        intro M
        exact (Matrix.mulVec_mulVec (Pi.single b (1:ℂ)) M V).symm
      rw [hmk]
      have hentry : ∀ ψ : n1 × κ → ℂ,
          (((1 : Matrix n1 n1 ℂ) ⊗ₖ W) *ᵥ ψ) (i, t') = ∑ t, W t' t * ψ (i, t) := by
        intro ψ
        have h1 : ∀ p : n1 × κ, (((1 : Matrix n1 n1 ℂ) ⊗ₖ W) (i, t') p) * ψ p
            = (1 : Matrix n1 n1 ℂ) i p.1 * (W t' p.2 * ψ p) := by
          intro p
          rw [Matrix.kronecker_apply]
          ring
        simp only [mulVec, dotProduct]
        rw [Finset.sum_congr rfl (g := fun p : n1 × κ => (1 : Matrix n1 n1 ℂ) i p.1 * (W t' p.2 * ψ p)) (fun p _ => h1 p)]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun t _ => ?_
          simp
        · intro a _ hai
          apply Finset.sum_eq_zero
          intro y _
          have hne : ¬ (i = a) := fun h => hai h.symm
          simp [hne]
        · simp
      exact hentry (V *ᵥ Pi.single b (1:ℂ))
    rw [hRvec, ← hfibre (V *ᵥ Pi.single b (1:ℂ)) i t']
    have e1 : F (V *ᵥ Pi.single b (1:ℂ)) = gen' (1, Pi.single b (1:ℂ)) := by
      rw [hgen1, hF1]
    rw [hgen'1, ← e1]
  exact ⟨W, hWW, hWW', hV'eq⟩

end
end KeylQIT.Channels

/-- **Theorem 2.3.2 (Stinespring dilation theorem)**: every completely positive
map `T : B(ℂ^n₁) → B(ℂ^n₂)` admits a Stinespring dilation `T(A) = V*(A ⊗ 1)V`,
with a minimal choice of dilation space; minimal dilations are unique up to a
unitary on the dilation factor; and every minimal dilation space has dimension
at most `n₁² · n₂`.  The proof goes through the Choi matrix (positive by complete
positivity), its spectral decomposition (giving Kraus operators), restriction to
the nonzero-eigenvalue part (giving minimality via orthogonality of the Kraus
family), the Gram identity on dilation generators (giving the unitary comparing
two minimal dilations), and a finrank estimate (giving the dimension bound). -/
theorem solution {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Nonempty n1]
    [Fintype n2] [DecidableEq n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (hT : KeylQIT.Channels.IsCompletelyPositive T) :
    (∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (V : Matrix (n1 × k) n2 ℂ),
      KeylQIT.Channels.IsStinespringDilation T V) ∧
    (∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (V : Matrix (n1 × k) n2 ℂ),
      KeylQIT.Channels.IsStinespringDilation T V ∧ KeylQIT.Channels.IsMinimalDilation V) ∧
    (∀ (k k' : Type) [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k']
      (V : Matrix (n1 × k) n2 ℂ) (V' : Matrix (n1 × k') n2 ℂ),
      KeylQIT.Channels.IsStinespringDilation T V → KeylQIT.Channels.IsMinimalDilation V →
      KeylQIT.Channels.IsStinespringDilation T V' → KeylQIT.Channels.IsMinimalDilation V' →
      ∃ W : Matrix k' k ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        V' = ((1 : Matrix n1 n1 ℂ) ⊗ₖ W) * V) ∧
    (∀ (k : Type) [Fintype k] [DecidableEq k] (V : Matrix (n1 × k) n2 ℂ),
      KeylQIT.Channels.IsStinespringDilation T V → KeylQIT.Channels.IsMinimalDilation V →
      Fintype.card k ≤ Fintype.card n1 ^ 2 * Fintype.card n2) := by
  classical
  obtain ⟨κ, hκf, hκd, K, hK, hLI, hcardκ⟩ := KeylQIT.Channels.exists_minimal_kraus T hT
  have hV : KeylQIT.Channels.IsStinespringDilation T (KeylQIT.Channels.krausV K) :=
    KeylQIT.Channels.isStinespring_of_kraus T K hK
  have hmin : KeylQIT.Channels.IsMinimalDilation (KeylQIT.Channels.krausV K) :=
    KeylQIT.Channels.isMinimal_of_kraus_LI K hLI
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨κ, hκf, hκd, KeylQIT.Channels.krausV K, hV⟩
  · exact ⟨κ, hκf, hκd, KeylQIT.Channels.krausV K, hV, hmin⟩
  · intro k k' _ _ _ _ V V' hV hminV hV' hminV'
    exact KeylQIT.Channels.exists_unitary_of_minimal T hV hV' hminV hminV'
  · intro k _ _ V _ hminV
    exact KeylQIT.Channels.card_le_of_minimal V hminV
