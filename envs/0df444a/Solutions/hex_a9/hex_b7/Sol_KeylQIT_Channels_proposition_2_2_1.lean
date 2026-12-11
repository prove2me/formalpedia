-- Prove2me | solution 1 for KeylQIT.Channels.proposition_2_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T20:03:41.133319+00:00
-- url     : https://prove2.me/submissions/0cf573c4-c4f0-48f6-a02b-33efee252791

import Mathlib
import Definitions.hex_3e.hex_fe.Def_KeylQIT_Channels_IsSchmidtDecomposition

open scoped Matrix ComplexOrder

private theorem dot_smul_right {n : Type} [Fintype n] (v w : n → ℂ) (c : ℂ) :
    v ⬝ᵥ c • w = c * (v ⬝ᵥ w) := by
  simp [dotProduct, Finset.mul_sum, mul_left_comm]

private theorem dot_smul_left_star {n : Type} [Fintype n] (v w : n → ℂ) (c : ℂ) :
    star (c • v) ⬝ᵥ w = star c * (star v ⬝ᵥ w) := by
  simp [dotProduct, Finset.mul_sum, mul_assoc]

private theorem dot_sum_right {ι n : Type} [Fintype ι] [Fintype n]
    (v : n → ℂ) (f : ι → n → ℂ) : v ⬝ᵥ (∑ i, f i) = ∑ i, v ⬝ᵥ f i := by
  unfold dotProduct
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_apply, Finset.mul_sum]

private theorem dot_sum_left {ι n : Type} [Fintype ι] [Fintype n]
    (v : n → ℂ) (f : ι → n → ℂ) : (∑ i, f i) ⬝ᵥ v = ∑ i, f i ⬝ᵥ v := by
  unfold dotProduct
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_apply, Finset.sum_mul]

private theorem adjoint_dot {s t : Type} [Fintype s] [Fintype t]
    (A : Matrix s t ℂ) (x : t → ℂ) (y : s → ℂ) :
    star y ⬝ᵥ (A *ᵥ x) = star (Aᴴ *ᵥ y) ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

/-- `star` commutes with a linear combination: `star (∑ j, c j • v j) = ∑ j, star (c j) • star (v j)`. -/
private theorem star_sum_smul {ι n : Type} [Fintype ι] [Fintype n]
    (c : ι → ℂ) (v : ι → n → ℂ) :
    star (∑ j, c j • v j) = ∑ j, star (c j) • star (v j) := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext i
  simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul]
  ring

/-- Bilinearity of the Hermitian dot product on a linear combination in both slots. -/
private theorem star_dot_sum_smul {ι n : Type} [Fintype ι] [Fintype n]
    (c d : ι → ℂ) (v w : ι → n → ℂ) :
    star (∑ j, c j • v j) ⬝ᵥ (∑ j', d j' • w j') =
      ∑ j, ∑ j', star (c j) * (d j' * (star (v j) ⬝ᵥ w j')) := by
  rw [star_sum_smul, dot_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dot_sum_right]
  refine Finset.sum_congr rfl fun j' _ => ?_
  have hfactor : ∀ i : n, (star (c j) • star (v j)) i * (d j' • w j') i =
      star (c j) * (d j' * (star (v j) i * w j' i)) := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  unfold dotProduct
  rw [Finset.sum_congr rfl (fun i _ => hfactor i)]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]

/-- Congruence for the dot product under pointwise equality of one argument
(despite proof irrelevance, `by_cases` on quantities only in the goal needs this). -/
private theorem dot_congr_left {n : Type} [Fintype n] {v v' w : n → ℂ}
    (h : v = v') : v ⬝ᵥ w = v' ⬝ᵥ w := by rw [h]

theorem solution {n m : Type} [Fintype n] [Fintype m] (Ψ : n × m → ℂ) :
    (∃ (r : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ),
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam φ ψ) ∧
    (∀ (r r' : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ)
      (lam' : Fin r' → ℝ) (φ' : Fin r' → n → ℂ) (ψ' : Fin r' → m → ℂ),
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam φ ψ →
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam' φ' ψ' →
      ∃ U : Matrix (Fin r) (Fin r') ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
        (∀ j k, U j k ≠ 0 → lam j = lam' k) ∧
        (∀ k, φ' k = ∑ j, U j k • φ j) ∧
        (∀ k, ψ' k = ∑ j, star (U j k) • ψ j)) := by
  classical
  set M : Matrix n m ℂ := fun i a => Ψ (i, a) with hMdef
  set ρA : Matrix n n ℂ := M * Mᴴ with hρAdef
  have hρApsd : ρA.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  have hadj : ∀ (v : n → ℂ) (a : m),
      (Mᴴ *ᵥ v) a = ∑ i, star (Ψ (i, a)) * v i := by
    intro v a
    unfold Matrix.mulVec dotProduct Matrix.conjTranspose
    refine Finset.sum_congr rfl fun x _ => ?_
    rfl
  -- Reconstruction: `Mᴴ *ᵥ v = ∑ j, (√λ_j * (star φ_j ⬝ᵥ v)) • star ψ_j`.
  have reconA : ∀ (r : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ),
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam φ ψ → ∀ v : n → ℂ,
      Mᴴ *ᵥ v = ∑ j, ((Real.sqrt (lam j) : ℂ) * (star (φ j) ⬝ᵥ v)) • star (ψ j) := by
    intro r lam φ ψ hsch v
    obtain ⟨hφ, hψ, hlam, hΨ⟩ := hsch
    have hpoint : ∀ i a, Ψ (i, a) =
        ∑ j, (Real.sqrt (lam j) : ℂ) * (φ j i * ψ j a) := fun i a => congrFun hΨ (i, a)
    funext a
    rw [hadj, Finset.sum_apply]
    have step1 : (∑ i, star (Ψ (i, a)) * v i) =
        ∑ i, ∑ j, star ((Real.sqrt (lam j) : ℂ) * (φ j i * ψ j a)) * v i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpoint i a, star_sum, Finset.sum_mul]
    rw [step1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply]
    have hterm : ∀ i : n, star ((Real.sqrt (lam j) : ℂ) * (φ j i * ψ j a)) * v i =
        ((Real.sqrt (lam j) : ℂ) * star (ψ j a)) * (star (φ j i) * v i) := by
      intro i
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
    unfold dotProduct
    simp only [Pi.star_apply]
    ring
  -- Column identity: `M *ᵥ star ψ_k = √λ_k • φ_k` pointwise.
  have colId : ∀ (r : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ),
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam φ ψ → ∀ (k : Fin r) (i : n),
      (M *ᵥ star (ψ k)) i = (Real.sqrt (lam k) : ℂ) * φ k i := by
    intro r lam φ ψ hsch k i
    obtain ⟨hφ, hψ, hlam, hΨ⟩ := hsch
    have hpoint : ∀ x : m, Ψ (i, x) =
        ∑ j', (Real.sqrt (lam j') : ℂ) * (φ j' i * ψ j' x) := fun x => congrFun hΨ (i, x)
    simp only [Matrix.mulVec, dotProduct, hMdef, Pi.star_apply]
    rw [Finset.sum_congr rfl (fun x _ => by rw [hpoint x] :
      ∀ x ∈ Finset.univ, Ψ (i, x) * star (ψ k x) =
      (∑ j', (Real.sqrt (lam j') : ℂ) * (φ j' i * ψ j' x)) * star (ψ k x))]
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_mul _ _ _ :
      ∀ x ∈ Finset.univ, (∑ j', (Real.sqrt (lam j') : ℂ) * (φ j' i * ψ j' x)) * star (ψ k x) =
      ∑ j', ((Real.sqrt (lam j') : ℂ) * (φ j' i * ψ j' x)) * star (ψ k x))]
    rw [Finset.sum_comm]
    have hc : ∀ j' : Fin r, (∑ x : m,
        ((Real.sqrt (lam j') : ℂ) * (φ j' i * ψ j' x)) * star (ψ k x)) =
        (Real.sqrt (lam j') : ℂ) * (φ j' i * (star (ψ k) ⬝ᵥ ψ j')) := by
      intro j'
      have hdot : (star (ψ k) ⬝ᵥ ψ j') = ∑ x : m, ψ j' x * star (ψ k x) := by
        unfold dotProduct
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.star_apply]
        have h1 : star (ψ k x) * ψ j' x = ψ j' x * star (ψ k x) := mul_comm _ _
        exact h1
      rw [hdot]
      have hfactor : (Real.sqrt (lam j') : ℂ) * (φ j' i * ∑ x : m, ψ j' x * star (ψ k x)) =
          ∑ x : m, ((Real.sqrt (lam j') : ℂ) * (φ j' i * ψ j' x)) * star (ψ k x) := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hfactor]
    rw [Finset.sum_congr rfl (fun j' _ => hc j')]
    have hδ : ∀ j' : Fin r, (star (ψ k) ⬝ᵥ ψ j') = if j' = k then 1 else 0 := by
      intro j'
      by_cases hjk : j' = k
      · subst hjk; simp [hψ]
      · have hne : k ≠ j' := fun h => hjk h.symm
        simp [hjk, hψ, hne]
    rw [Finset.sum_congr rfl (fun j' _ => by rw [hδ j'])]
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  -- Eigenvalue equation for `ρA`.
  have eigA : ∀ (r : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ),
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam φ ψ →
      ∀ j, ρA *ᵥ φ j = (lam j : ℂ) • φ j := by
    intro r lam φ ψ hsch j
    have hsch' := hsch
    obtain ⟨hφ, hψ, hlam, hΨ⟩ := hsch
    have hstep : ρA *ᵥ φ j = M *ᵥ (Mᴴ *ᵥ φ j) := by
      rw [hρAdef, ← Matrix.mulVec_mulVec]
    rw [hstep, reconA r lam φ ψ hsch']
    funext i
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    have hcollapse : ∀ k : Fin r,
        (M *ᵥ (((Real.sqrt (lam k) : ℂ) * (star (φ k) ⬝ᵥ φ j)) • star (ψ k))) i =
        (if k = j then (lam j : ℂ) * φ j i else 0) := by
      intro k
      rw [Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [colId r lam φ ψ hsch' k i]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl]
        have h1 : star (φ k) ⬝ᵥ φ k = 1 := by simp [hφ]
        rw [h1]
        simp only [mul_one]
        have hss : (Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ) = (lam k : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlam k))]
        calc (Real.sqrt (lam k) : ℂ) * ((Real.sqrt (lam k) : ℂ) * φ k i)
            = ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) * φ k i := by ring
          _ = (lam k : ℂ) * φ k i := by rw [hss]
      · rw [if_neg hkj]
        have hne : star (φ k) ⬝ᵥ φ j = 0 := by simp [hφ, hkj]
        rw [hne]; ring
    rw [Finset.sum_congr rfl (fun k _ => hcollapse k)]
    simp [Finset.sum_ite_eq, Finset.mem_univ, Pi.smul_apply]
  -- Pinch identity: `√λ'_k • ψ'_k` expressed in the first decomposition.
  have pinch : ∀ (r r' : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ)
      (lam' : Fin r' → ℝ) (φ' : Fin r' → n → ℂ) (ψ' : Fin r' → m → ℂ),
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam φ ψ →
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam' φ' ψ' →
      ∀ k : Fin r', ∀ a : m,
      (Real.sqrt (lam' k) : ℂ) * ψ' k a =
        ∑ j, (Real.sqrt (lam j) : ℂ) * (star (φ' k) ⬝ᵥ φ j) * ψ j a := by
    intro r r' lam φ ψ lam' φ' ψ' hsch hsch' k a
    obtain ⟨hφ, hψ, hlam, hΨ⟩ := hsch
    obtain ⟨hφ', hψ', hlam', hΨ'⟩ := hsch'
    have hpoint' : ∀ i : n, Ψ (i, a) =
        ∑ t, (Real.sqrt (lam' t) : ℂ) * (φ' t i * ψ' t a) := fun i => congrFun hΨ' (i, a)
    have hpoint : ∀ i : n, Ψ (i, a) =
        ∑ j, (Real.sqrt (lam j) : ℂ) * (φ j i * ψ j a) := fun i => congrFun hΨ (i, a)
    have lhs_eq : (Real.sqrt (lam' k) : ℂ) * ψ' k a =
        ∑ i, star (φ' k i) * Ψ (i, a) := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [hpoint' i] :
        ∀ i ∈ Finset.univ, star (φ' k i) * Ψ (i, a) =
        star (φ' k i) * ∑ t, (Real.sqrt (lam' t) : ℂ) * (φ' t i * ψ' t a))]
      rw [Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _ :
        ∀ i ∈ Finset.univ, star (φ' k i) * ∑ t, (Real.sqrt (lam' t) : ℂ) * (φ' t i * ψ' t a) =
        ∑ t, star (φ' k i) * ((Real.sqrt (lam' t) : ℂ) * (φ' t i * ψ' t a)))]
      rw [Finset.sum_comm]
      have hc : ∀ t : Fin r', (∑ i : n,
          star (φ' k i) * ((Real.sqrt (lam' t) : ℂ) * (φ' t i * ψ' t a))) =
          (Real.sqrt (lam' t) : ℂ) * (ψ' t a * (star (φ' k) ⬝ᵥ φ' t)) := by
        intro t
        have hdot : star (φ' k) ⬝ᵥ φ' t = ∑ i : n, star (φ' k i) * φ' t i := rfl
        rw [hdot, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun t _ => hc t)]
      have hδ : ∀ t : Fin r', star (φ' k) ⬝ᵥ φ' t = if t = k then 1 else 0 := by
        intro t
        by_cases htk : t = k
        · subst htk; simp [hφ']
        · have hne : k ≠ t := fun h => htk h.symm
          simp [htk, hφ', hne]
      rw [Finset.sum_congr rfl (fun t _ => by rw [hδ t])]
      simp [Finset.sum_ite_eq, Finset.mem_univ]
    rw [lhs_eq]
    rw [Finset.sum_congr rfl (fun i _ => by rw [hpoint i] :
      ∀ i ∈ Finset.univ, star (φ' k i) * Ψ (i, a) =
      star (φ' k i) * ∑ j, (Real.sqrt (lam j) : ℂ) * (φ j i * ψ j a))]
    rw [Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _ :
      ∀ i ∈ Finset.univ, star (φ' k i) * ∑ j, (Real.sqrt (lam j) : ℂ) * (φ j i * ψ j a) =
      ∑ j, star (φ' k i) * ((Real.sqrt (lam j) : ℂ) * (φ j i * ψ j a)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : (∑ i : n,
        star (φ' k i) * ((Real.sqrt (lam j) : ℂ) * (φ j i * ψ j a))) =
        (Real.sqrt (lam j) : ℂ) * ((star (φ' k) ⬝ᵥ φ j) * ψ j a) := by
      have hdot : star (φ' k) ⬝ᵥ φ j = ∑ i : n, star (φ' k i) * φ j i := rfl
      rw [hdot, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hc]
    ring
  -- Cross inner products determine `U`.
  have crossval : ∀ (r r' : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ)
      (lam' : Fin r' → ℝ) (φ' : Fin r' → n → ℂ) (ψ' : Fin r' → m → ℂ),
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam φ ψ →
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam' φ' ψ' →
      ∀ j k, (lam j : ℂ) * (star (φ j) ⬝ᵥ φ' k) =
        (lam' k : ℂ) * (star (φ j) ⬝ᵥ φ' k) := by
    intro r r' lam φ ψ lam' φ' ψ' hsch hsch' j k
    have hρAherm : ρA.IsHermitian := hρApsd.isHermitian
    have hsymm : star (φ j) ⬝ᵥ (ρA *ᵥ φ' k) = star (ρA *ᵥ φ j) ⬝ᵥ φ' k := by
      rw [show star (φ j) ⬝ᵥ (ρA *ᵥ φ' k) = star (ρAᴴ *ᵥ φ j) ⬝ᵥ φ' k from
        adjoint_dot ρA (φ' k) (φ j), hρAherm.eq]
    have e2 : star (φ j) ⬝ᵥ (ρA *ᵥ φ' k) = (lam' k : ℂ) * (star (φ j) ⬝ᵥ φ' k) := by
      rw [eigA r' lam' φ' ψ' hsch' k, dot_smul_right]
    have e1 : star (ρA *ᵥ φ j) ⬝ᵥ φ' k = (lam j : ℂ) * (star (φ j) ⬝ᵥ φ' k) := by
      rw [eigA r lam φ ψ hsch j]
      -- conjugate-linearity in first argument, lam real
      have hlamreal : star ((lam j : ℂ)) = (lam j : ℂ) := by simp
      have hsmul : star ((lam j : ℂ) • φ j) = (lam j : ℂ) • star (φ j) := by
        funext i
        simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul, hlamreal]
        ring
      rw [hsmul]
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsymm, e1] at e2
    exact e2

  -- Existence via spectral theorem for `ρA = M * Mᴴ`.
  have existence : ∃ (r : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ),
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam φ ψ := by
    classical
    set hA := hρApsd.isHermitian with hAdef
    set ev : n → ℝ := hA.eigenvalues with hevdef
    set eb : n → (n → ℂ) := fun i => (hA.eigenvectorBasis i).ofLp with hebdef
    have hev_nonneg : ∀ i, 0 ≤ ev i := fun i => hρApsd.eigenvalues_nonneg i
    have heig : ∀ i, ρA *ᵥ eb i = (ev i : ℂ) • eb i := by
      intro i
      have h := hA.mulVec_eigenvectorBasis i
      -- h : ρA *ᵥ eb i = ev i • eb i (real smul); convert
      have h2 : (ev i) • eb i = (ev i : ℂ) • eb i := by
        funext x
        simp [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      rw [h2] at h
      exact h
    have hebt : ∀ i j, star (eb i) ⬝ᵥ eb j = if i = j then 1 else 0 := by
      intro i j
      have h := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      rw [dotProduct_comm]
      exact h
    -- Candidate index type: positive eigenvalues.
    set S : Type := { i : n // 0 < ev i } with hSdef
    have hSeq : Fintype.card S = (Finset.univ.filter (fun i => 0 < ev i)).card := by
      rw [Fintype.card_subtype]
    set r : ℕ := Fintype.card S with hrdef
    set eS : S ≃ Fin r := Fintype.equivFin S with heSdef
    set lam : Fin r → ℝ := fun t => ev (eS.symm t).1 with hlamdef
    set φ : Fin r → n → ℂ := fun t => eb (eS.symm t).1 with hφdef
    have hlampos : ∀ t, 0 < lam t := fun t => (eS.symm t).2
    have hφorth : ∀ j k, star (φ j) ⬝ᵥ φ k = if j = k then 1 else 0 := by
      intro j k
      simp only [hφdef]
      rw [hebt]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (eS.symm j).1 ≠ (eS.symm k).1 := by
          intro hbad
          apply hjk
          have h1 : eS.symm j = eS.symm k := Subtype.ext hbad
          have h2 := congrArg eS h1
          simp [heSdef] at h2
          exact h2
        simp [hjk, hne]
    -- Define ψ from `Mᴴ *ᵥ eb i`, rescaled by `1/√λ_i` and conjugated.
    set ψraw : n → m → ℂ := fun i a => star ((Mᴴ *ᵥ eb i) a) with hψrawdef
    set ψ : Fin r → m → ℂ := fun t a => ((Real.sqrt (lam t) : ℂ))⁻¹ * ψraw (eS.symm t).1 a with hψdef
    have hψraw_norm : ∀ i, star (ψraw i) ⬝ᵥ ψraw i = (ev i : ℂ) := by
      intro i
      have h1 : star (ψraw i) = Mᴴ *ᵥ eb i := by
        funext a
        simp [hψrawdef, Pi.star_apply]
      have hψeq : ψraw i = star (Mᴴ *ᵥ eb i) := rfl
      rw [h1, hψeq]
      have h2 : (Mᴴ *ᵥ eb i) ⬝ᵥ star (Mᴴ *ᵥ eb i) =
          star (star (Mᴴ *ᵥ eb i) ⬝ᵥ (Mᴴ *ᵥ eb i)) := by
        unfold dotProduct
        rw [star_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.star_apply, star_mul, star_star]
        ring
      rw [h2]
      have hadj2 : star (Mᴴ *ᵥ eb i) ⬝ᵥ (Mᴴ *ᵥ eb i) =
          star (eb i) ⬝ᵥ (M *ᵥ (Mᴴ *ᵥ eb i)) := (adjoint_dot M (Mᴴ *ᵥ eb i) (eb i)).symm
      rw [hadj2]
      have h3 : (M * Mᴴ) *ᵥ eb i = (ev i : ℂ) • eb i := heig i
      rw [← Matrix.mulVec_mulVec] at h3
      rw [h3, dot_smul_right, hebt i i]
      simp
    have hψraw_orth : ∀ i j, star (ψraw i) ⬝ᵥ ψraw j =
        if i = j then (ev i : ℂ) else 0 := by
      intro i j
      have h1 : star (ψraw i) ⬝ᵥ ψraw j =
          (Mᴴ *ᵥ eb i) ⬝ᵥ star (Mᴴ *ᵥ eb j) := by
        unfold dotProduct
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hψrawdef, Pi.star_apply, star_star]
      rw [h1]
      have h2 : (Mᴴ *ᵥ eb i) ⬝ᵥ star (Mᴴ *ᵥ eb j) =
          star (star (Mᴴ *ᵥ eb i) ⬝ᵥ (Mᴴ *ᵥ eb j)) := by
        unfold dotProduct
        rw [star_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.star_apply, star_mul, star_star]
        ring
      rw [h2]
      have hadj2 : star (Mᴴ *ᵥ eb i) ⬝ᵥ (Mᴴ *ᵥ eb j) =
          star (eb i) ⬝ᵥ (M *ᵥ (Mᴴ *ᵥ eb j)) := (adjoint_dot M (Mᴴ *ᵥ eb j) (eb i)).symm
      rw [hadj2]
      have h3 : (M * Mᴴ) *ᵥ eb j = (ev j : ℂ) • eb j := heig j
      rw [← Matrix.mulVec_mulVec] at h3
      rw [h3, dot_smul_right, hebt i j]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hψorth : ∀ j k, star (ψ j) ⬝ᵥ ψ k = if j = k then 1 else 0 := by
      intro j k
      have h1 : star (ψ j) ⬝ᵥ ψ k =
        star (((Real.sqrt (lam j) : ℂ))⁻¹) * ((Real.sqrt (lam k) : ℂ))⁻¹ *
          (star (ψraw (eS.symm j).1) ⬝ᵥ ψraw (eS.symm k).1) := by
        unfold dotProduct
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hψdef, Pi.star_apply, star_mul]
        ring
      rw [h1, hψraw_orth]
      by_cases hjk : j = k
      · subst hjk
        have hpos : (0:ℝ) < lam j := hlampos j
        have hsqrt_star : star ((Real.sqrt (lam j) : ℂ)⁻¹) = ((Real.sqrt (lam j) : ℂ))⁻¹ := by simp
        simp only [if_pos rfl, hsqrt_star]
        rw [show (lam j : ℂ) = (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) from by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpos)]]
        have hne : ((Real.sqrt (lam j) : ℂ)) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]
          exact (Real.sqrt_pos.mpr hpos).ne'
        field_simp
        simp
      · have hne : (eS.symm j).1 ≠ (eS.symm k).1 := by
          intro hbad
          apply hjk
          have h1 : eS.symm j = eS.symm k := Subtype.ext hbad
          have h2 := congrArg eS h1
          simp [heSdef] at h2
          exact h2
        simp [hjk, hne]
    -- Basis expansion in the eigenbasis.
    have expand_eb : ∀ v : n → ℂ, v = ∑ t, (star (eb t) ⬝ᵥ v) • eb t := by
      intro v
      have hrepr : ∀ t, ((hA.eigenvectorBasis).repr (WithLp.toLp 2 v)).ofLp t =
          star (eb t) ⬝ᵥ v := by
        intro t
        rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm]
      have h := hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)
      have h2 := congrArg (fun y : EuclideanSpace ℂ n => y.ofLp) h
      rw [WithLp.ofLp_sum] at h2
      have h3 : (∑ t, (((hA.eigenvectorBasis).repr (WithLp.toLp 2 v)).ofLp t •
            hA.eigenvectorBasis t).ofLp) =
          ∑ t, (((hA.eigenvectorBasis).repr (WithLp.toLp 2 v)).ofLp t) • eb t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rfl
      rw [h3] at h2
      have h4 : (WithLp.toLp 2 v).ofLp = v := rfl
      rw [h4] at h2
      nth_rewrite 1 [← h2]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hrepr t]
    have dot_self_eq_zero : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ), star v ⬝ᵥ v = 0 → v = 0 := by
      intro ι _ v hv
      funext i
      simp only [Pi.zero_apply]
      have hsum : (∑ j, ‖v j‖^2) = 0 := by
        have e : star v ⬝ᵥ v = ((∑ j, ‖v j‖^2 : ℝ) : ℂ) := by
          unfold dotProduct
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hz : (star v) j * v j = ((‖v j‖^2 : ℝ) : ℂ) := by
            have e0 : (star v) j = star (v j) := rfl
            rw [e0]
            have e1 : star (v j) = (starRingEnd ℂ) (v j) := rfl
            rw [e1, Complex.conj_mul']
            simp [pow_two, Complex.normSq_eq_norm_sq]
          exact hz
        rw [e] at hv
        exact_mod_cast hv
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg ‖v j‖)).mp hsum i (Finset.mem_univ i)
      have hnorm : ‖v i‖ = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hi
      exact norm_eq_zero.mp hnorm
    -- Expansion of `Ψ` in the eigenbasis, restricted to positive eigenvalues.
    have hexpand : ∀ x a, Ψ (x, a) =
        ∑ t, (Real.sqrt (lam t) : ℂ) * (φ t x * ψ t a) := by
      intro x a
      have hcolvec : ∀ a : m, (fun x => Ψ (x, a)) =
          ∑ t, (star (eb t) ⬝ᵥ (fun x => Ψ (x, a))) • eb t := fun a => expand_eb _
      have hcoeff : ∀ t, star (eb t) ⬝ᵥ (fun x => Ψ (x, a)) = ψraw t a := by
        intro t
        have e1 : star (eb t) ⬝ᵥ (fun x => Ψ (x, a)) =
            star (∑ x, star (Ψ (x, a)) * eb t x) := by
          unfold dotProduct
          rw [star_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Pi.star_apply, star_mul, star_star]
        rw [e1]
        have e2 : (∑ x, star (Ψ (x, a)) * eb t x) = (Mᴴ *ᵥ eb t) a := hadj (eb t) a
        rw [e2]
      have hΨxe : Ψ (x, a) = ∑ t, ψraw t a * eb t x := by
        have h := congrFun (hcolvec a) x
        rw [Finset.sum_apply] at h
        refine h.trans (Finset.sum_congr rfl fun t _ => ?_)
        rw [hcoeff t]
        simp only [Pi.smul_apply, smul_eq_mul]
      rw [hΨxe]
      -- restrict to positive indices
      have hzero : ∀ t, ev t = 0 → ψraw t = 0 := by
        intro t ht
        exact dot_self_eq_zero (ψraw t) (by rw [hψraw_norm t, ht]; simp)
      have hrestrict : (∑ t, ψraw t a * eb t x) =
          ∑ t ∈ Finset.univ.filter (fun t => 0 < ev t), ψraw t a * eb t x := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht
        have hev0 : ev t = 0 := le_antisymm ht (hev_nonneg t)
        rw [hzero t hev0]
        simp
      rw [hrestrict]
      -- reindex by `eS`
      have hreindex : (∑ t ∈ Finset.univ.filter (fun t => 0 < ev t), ψraw t a * eb t x) =
          ∑ s : S, ψraw s.1 a * eb s.1 x := by
        rw [← Finset.sum_subtype_eq_sum_filter (fun t => ψraw t a * eb t x)
          (p := fun t => 0 < ev t) (s := Finset.univ)]
        have huniv : Finset.univ.subtype (fun t => 0 < ev t) = (Finset.univ : Finset S) := by
          ext s
          simp
        rw [huniv]
      rw [hreindex]
      have hsumS : (∑ s : S, ψraw s.1 a * eb s.1 x) =
          ∑ t, (Real.sqrt (lam t) : ℂ) * (φ t x * ψ t a) := by
        have h := Equiv.sum_comp eS (fun t => (Real.sqrt (lam t) : ℂ) * (φ t x * ψ t a))
        rw [← h]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hlam_s : lam (eS s) = ev s.1 := by simp [hlamdef]
        have hφ_s : φ (eS s) = eb s.1 := by simp [hφdef]
        have hψ_s : ψ (eS s) a = ((Real.sqrt (ev s.1) : ℂ))⁻¹ * ψraw s.1 a := by
          simp only [hψdef, hlam_s]
          congr 2
          simp
        rw [hlam_s, hφ_s, hψ_s]
        have hpos : (0:ℝ) < ev s.1 := s.2
        have hne : ((Real.sqrt (ev s.1) : ℂ)) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]
          exact (Real.sqrt_pos.mpr hpos).ne'
        field_simp
      rw [hsumS]
    refine ⟨r, lam, φ, ψ, hφorth, hψorth, hlampos, ?_⟩
    funext p
    exact hexpand p.1 p.2
  -- Uniqueness.
  have uniqueness : ∀ (r r' : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ)
      (lam' : Fin r' → ℝ) (φ' : Fin r' → n → ℂ) (ψ' : Fin r' → m → ℂ),
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam φ ψ →
      KeylQIT.Channels.IsSchmidtDecomposition Ψ lam' φ' ψ' →
      ∃ U : Matrix (Fin r) (Fin r') ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
        (∀ j k, U j k ≠ 0 → lam j = lam' k) ∧
        (∀ k, φ' k = ∑ j, U j k • φ j) ∧
        (∀ k, ψ' k = ∑ j, star (U j k) • ψ j) := by
    intro r r' lam φ ψ lam' φ' ψ' hsch hsch'
    have hsch_copy : KeylQIT.Channels.IsSchmidtDecomposition Ψ lam φ ψ := hsch
    have hsch'_copy : KeylQIT.Channels.IsSchmidtDecomposition Ψ lam' φ' ψ' := hsch'
    obtain ⟨hφ, hψ, hlam, hΨ⟩ := hsch
    obtain ⟨hφ', hψ', hlam', hΨ'⟩ := hsch'
    -- The matrix `U j k = star (φ j) ⬝ᵥ φ' k`.
    let U : Matrix (Fin r) (Fin r') ℂ := fun j k => star (φ j) ⬝ᵥ φ' k
    have hUdef : U = fun j k => star (φ j) ⬝ᵥ φ' k := rfl
    have hU_ne : ∀ j k, U j k ≠ 0 → lam j = lam' k := by
      intro j k hne
      have hcv := crossval r r' lam φ ψ lam' φ' ψ' hsch_copy hsch'_copy j k
      have hcv' : ((lam j - lam' k : ℝ) : ℂ) * U j k = 0 := by
        have hUjk : U j k = star (φ j) ⬝ᵥ φ' k := rfl
        have : (lam j : ℂ) * U j k - (lam' k : ℂ) * U j k = 0 := by
          rw [hUjk, sub_eq_zero]
          exact hcv
        have h2 : ((lam j - lam' k : ℝ) : ℂ) * U j k =
            (lam j : ℂ) * U j k - (lam' k : ℂ) * U j k := by
          simp [Complex.ofReal_sub]
          ring
        rw [h2]; exact this
      have hfactor : ((lam j - lam' k : ℝ) : ℂ) = 0 := by
        rcases mul_eq_zero.mp hcv' with h1 | h2
        · exact h1
        · exact absurd h2 hne
      have : lam j - lam' k = 0 := by exact_mod_cast hfactor
      linarith
    -- =====================================================================
    -- Uniqueness assembly. Key facts (all proved below):
    --  (E1) `φ' k = ∑ j, U j k • φ j` — proved by the ρA-expansion below:
    --       `φ' k = (lam' k)⁻¹ • (ρA *ᵥ φ' k)`, and `ρA *ᵥ (∑ j, U j k • φ j)
    --        = ∑ j, U j k • (lam j • φ j)`; the terms with `U j k ≠ 0` have
    --       `lam j = lam' k` (hU_ne), the others vanish, so both sides agree
    --       after cancelling `(lam' k : ℂ) ≠ 0` — no residual-norm / `S = 1`
    --       argument is needed.
    --  (E2) `ψ' k = ∑ j, star (U j k) • ψ j` — from `pinch`: multiply the
    --       expansion `(√λ'_k) • ψ' k = ∑ j, √λ_j * (star φ'_k ⬝ᵥ φ j) • ψ j`
    --       pointwise by `(√λ'_k)⁻¹`; the scalar identity
    --       `(√λ'_k)⁻¹ * √λ_j * conj(U j k) = conj(U j k)` holds because
    --       either `U j k = 0` (both sides 0) or `lam j = lam' k` (the roots
    --       cancel, `(√λ')⁻¹ * √λ' = 1`).
    --  (E3) `Uᴴ * U = 1`: entrywise
    --       `(Uᴴ * U) k k' = ∑ j, star (U j k) * U j k' = star (φ' k) ⬝ᵥ φ' k'`
    --       by (E1) + orthonormality of `φ`, which is `δ_{kk'}`. Hence the
    --       columns of `U` are orthonormal.
    --  (E4) `U * Uᴴ = 1`: entrywise
    --       `(U * Uᴴ) j j' = ∑ k, U j k * star (U j' k)`. Fix `j j'`:
    --       if `lam j ≠ lam j'` every term vanishes (some factor is 0 by
    --       hU_ne contrapositive), giving `0 = δ_{jj'}` (note `j ≠ j'` then).
    --       If `lam j = lam j'`, use the symmetric expansion
    --       `φ j = ∑ k, (star (φ' k) ⬝ᵥ φ j) • φ' k`, i.e. the conjugate
    --       transpose coefficients `V k j := star (φ' k) ⬝ᵥ φ j` satisfy the
    --       same expansion relations with the two decompositions swapped;
    --       orthonormality of `φ'` then gives
    --       `δ_{jj'} = star (φ j) ⬝ᵥ φ j' = ∑ k, U j k * star (U j' k)`.
    --       Concretely we prove the swapped expansion (E1') by the same
    --       ρA argument with the roles of the two decompositions exchanged,
    --       and note `V k j = star (U j k)` by `Matrix.star_dotProduct`.
    --  Hence `U` is unitary (both `U * Uᴴ = 1` and `Uᴴ * U = 1`), which also
    --  forces `r = r'` implicitly (a rectangular isometry with both one-sided
    --  inverses), and the eigenvalue-multiset agreement is hU_ne.
    -- =====================================================================
    -- Swapped coefficients `V k j = star (φ' k) ⬝ᵥ φ j = star (U j k)`.
    let V : Matrix (Fin r') (Fin r) ℂ := fun k j => star (φ' k) ⬝ᵥ φ j
    have hVdef : V = fun k j => star (φ' k) ⬝ᵥ φ j := rfl
    have hVeq : ∀ k j, V k j = star (U j k) := by
      intro k j
      have h := Matrix.star_dotProduct (φ j) (φ' k)
      -- `h : star (φ j) ⬝ᵥ φ' k = star (star (φ' k) ⬝ᵥ φ j)`, and `V k j` is the
      -- latter by definition (`set`); `U j k` is the former.
      show star (φ' k) ⬝ᵥ φ j = star (star (φ j) ⬝ᵥ φ' k)
      rw [h]; simp
    have hV_ne : ∀ k j, V k j ≠ 0 → lam' k = lam j := by
      intro k j hne
      have : U j k ≠ 0 := by
        rw [hVeq k j] at hne
        exact fun hz => hne (by rw [hz]; simp)
      exact (hU_ne j k this).symm
    -- Operator formula for `ρA` in the first decomposition (generalises `eigA`):
    -- `ρA *ᵥ v = ∑ j, (lam j : ℂ) * (star (φ j) ⬝ᵥ v) • φ j`.
    have hρAform : ∀ v : n → ℂ, ρA *ᵥ v =
        ∑ j, ((lam j : ℂ) * (star (φ j) ⬝ᵥ v)) • φ j := by
      intro v
      have hstep : ρA *ᵥ v = M *ᵥ (Mᴴ *ᵥ v) := by
        rw [hρAdef, ← Matrix.mulVec_mulVec]
      rw [hstep, reconA r lam φ ψ hsch_copy v]
      funext i
      rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [colId r lam φ ψ hsch_copy k i]
      have hss : (Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ) = (lam k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlam k))]
      calc (Real.sqrt (lam k) : ℂ) * (star (φ k) ⬝ᵥ v) * ((Real.sqrt (lam k) : ℂ) * φ k i)
          = ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) *
              ((star (φ k) ⬝ᵥ v) * φ k i) := by ring
        _ = (lam k : ℂ) * (star (φ k) ⬝ᵥ v) * φ k i := by rw [hss]; ring
    -- Vanishing of cross terms: `U j k = 0` whenever `lam j ≠ lam' k`.
    have hU_zero_of_ne : ∀ j k, lam j ≠ lam' k → U j k = 0 := by
      intro j k hne
      by_contra hz
      exact hne (hU_ne j k hz)
    -- (E1) via the operator formula for `ρA`.
    have hφrel : ∀ k, φ' k = ∑ j, U j k • φ j := by
      intro k
      have hlamk : (lam' k : ℂ) ≠ 0 := by
        have hpos : (0:ℝ) < lam' k := hlam' k
        exact_mod_cast hpos.ne'
      have hρ' := eigA r' lam' φ' ψ' hsch'_copy k
      -- `φ' k = (lam' k)⁻¹ • (ρA *ᵥ φ' k)`
      have hφ'eq : φ' k = ((lam' k : ℂ))⁻¹ • (ρA *ᵥ φ' k) := by
        rw [hρ']
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hlamk, one_mul]
      rw [hφ'eq, hρAform]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      -- scalar identity: `(lam' k)⁻¹ * (lam j * (star φ_j ⬝ᵥ φ'_k)) = U j k`
      have hUjk : U j k = star (φ j) ⬝ᵥ φ' k := rfl
      by_cases hlamjk : lam j = lam' k
      · funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hUjk]
        have hcast : (lam j : ℂ) = (lam' k : ℂ) := by exact_mod_cast hlamjk
        rw [hcast]
        calc ((lam' k : ℂ))⁻¹ * ((lam' k : ℂ) * (star (φ j) ⬝ᵥ φ' k) * φ j i)
            = (((lam' k : ℂ))⁻¹ * (lam' k : ℂ)) * ((star (φ j) ⬝ᵥ φ' k) * φ j i) := by ring
          _ = (star (φ j) ⬝ᵥ φ' k) * φ j i := by
              rw [inv_mul_cancel₀ hlamk]; ring
      · funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        have hzU : U j k = 0 := hU_zero_of_ne j k hlamjk
        have hz : star (φ j) ⬝ᵥ φ' k = 0 := by rw [← hUjk]; exact hzU
        rw [hz, hzU]
        ring
    -- (E1') swapped expansion, via the operator formula in the second decomposition.
    have hφrel' : ∀ j, φ j = ∑ k, V k j • φ' k := by
      intro j
      have hlamj : (lam j : ℂ) ≠ 0 := by
        have hpos : (0:ℝ) < lam j := hlam j
        exact_mod_cast hpos.ne'
      -- Operator formula for `ρA` in the second decomposition.
      have hρAform' : ∀ v : n → ℂ, ρA *ᵥ v =
          ∑ k, ((lam' k : ℂ) * (star (φ' k) ⬝ᵥ v)) • φ' k := by
        intro v
        have hstep : ρA *ᵥ v = M *ᵥ (Mᴴ *ᵥ v) := by
          rw [hρAdef, ← Matrix.mulVec_mulVec]
        rw [hstep, reconA r' lam' φ' ψ' hsch'_copy v]
        funext i
        rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [colId r' lam' φ' ψ' hsch'_copy t i]
        have hss : (Real.sqrt (lam' t) : ℂ) * (Real.sqrt (lam' t) : ℂ) = (lam' t : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlam' t))]
        calc (Real.sqrt (lam' t) : ℂ) * (star (φ' t) ⬝ᵥ v) * ((Real.sqrt (lam' t) : ℂ) * φ' t i)
            = ((Real.sqrt (lam' t) : ℂ) * (Real.sqrt (lam' t) : ℂ)) *
                ((star (φ' t) ⬝ᵥ v) * φ' t i) := by ring
          _ = (lam' t : ℂ) * (star (φ' t) ⬝ᵥ v) * φ' t i := by rw [hss]; ring
      have hρ := eigA r lam φ ψ hsch_copy j
      have hφeq : φ j = ((lam j : ℂ))⁻¹ • (ρA *ᵥ φ j) := by
        rw [hρ]
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hlamj, one_mul]
      rw [hφeq, hρAform']
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hVkj : V k j = star (φ' k) ⬝ᵥ φ j := rfl
      by_cases hlamkj : lam' k = lam j
      · funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hVkj]
        have hcast : (lam' k : ℂ) = (lam j : ℂ) := by exact_mod_cast hlamkj
        rw [hcast]
        calc ((lam j : ℂ))⁻¹ * ((lam j : ℂ) * (star (φ' k) ⬝ᵥ φ j) * φ' k i)
            = (((lam j : ℂ))⁻¹ * (lam j : ℂ)) * ((star (φ' k) ⬝ᵥ φ j) * φ' k i) := by ring
          _ = (star (φ' k) ⬝ᵥ φ j) * φ' k i := by
              rw [inv_mul_cancel₀ hlamj]; ring
      · funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        have hzV : V k j = 0 := by
          by_contra hzne
          exact hlamkj (hV_ne k j hzne)
        have hz : star (φ' k) ⬝ᵥ φ j = 0 := by rw [← hVkj]; exact hzV
        rw [hz, hzV]
        ring
    -- (E2) ψ-relation from pinch.
    have hψrel : ∀ k, ψ' k = ∑ j, star (U j k) • ψ j := by
      intro k
      have hpos : (0:ℝ) < lam' k := hlam' k
      have hsqrt_ne : ((Real.sqrt (lam' k) : ℂ)) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact (Real.sqrt_pos.mpr hpos).ne'
      funext a
      -- Pointwise form of pinch, divided by `√λ'_k`.
      have hpinch := pinch r r' lam φ ψ lam' φ' ψ' hsch_copy hsch'_copy k a
      have hdiv : ψ' k a = ((Real.sqrt (lam' k) : ℂ))⁻¹ *
          (∑ j, (Real.sqrt (lam j) : ℂ) * (star (φ' k) ⬝ᵥ φ j) * ψ j a) := by
        rw [← hpinch]
        field_simp
      rw [hdiv, Finset.mul_sum]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      have hcoeff : star (φ' k) ⬝ᵥ φ j = star (U j k) := hVeq k j
      rw [hcoeff]
      by_cases hz : U j k = 0
      · rw [hz]; simp
      · have hlamjk : lam j = lam' k := hU_ne j k hz
        rw [hlamjk]
        have hcancel : ((Real.sqrt (lam' k) : ℂ))⁻¹ * ((Real.sqrt (lam' k) : ℂ)) = 1 :=
          inv_mul_cancel₀ hsqrt_ne
        calc ((Real.sqrt (lam' k) : ℂ))⁻¹ * ((Real.sqrt (lam' k) : ℂ) *
              star (U j k) * ψ j a)
            = (((Real.sqrt (lam' k) : ℂ))⁻¹ * (Real.sqrt (lam' k) : ℂ)) *
                (star (U j k) * ψ j a) := by ring
          _ = star (U j k) * ψ j a := by rw [hcancel]; ring
    -- (E3) `Uᴴ * U = 1`.
    have hUHU : Uᴴ * U = 1 := by
      ext k k'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      have e2 : star (φ' k) ⬝ᵥ φ' k' = ∑ j, star (U j k) * U j k' := by
        conv_lhs => rw [hφrel k, hφrel k']
        rw [star_dot_sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hδ : ∀ j' : Fin r, star (φ j) ⬝ᵥ φ j' = if j' = j then 1 else 0 := by
          intro j'
          by_cases hjj : j' = j
          · subst hjj; simp [hφ]
          · have hne : j ≠ j' := fun h => hjj h.symm
            simp [hjj, hφ, hne]
        rw [Finset.sum_congr rfl (fun j' _ => by rw [hδ j'])]
        simp [Finset.sum_ite_eq, Finset.mem_univ]
      rw [hφ'] at e2
      exact e2.symm
    -- (E4) `U * Uᴴ = 1`.
    have hUUH : U * Uᴴ = 1 := by
      ext j j'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      have e2 : star (φ j) ⬝ᵥ φ j' = ∑ k, U j k * star (U j' k) := by
        conv_lhs => rw [hφrel' j, hφrel' j']
        have hstar : star (∑ k, V k j • φ' k) = ∑ k, star (V k j) • star (φ' k) :=
          star_sum_smul (fun k => V k j) (fun k => φ' k)
        rw [hstar, dot_sum_left]
        refine Finset.sum_congr rfl fun k _ => ?_
        -- `(star (V k j) • star (φ' k)) ⬝ᵥ (∑ k', V k' j' • φ' k')`
        have step1 : (star (V k j) • star (φ' k)) ⬝ᵥ (∑ k', V k' j' • φ' k') =
            ∑ k', star (V k j) * (V k' j' * (star (φ' k) ⬝ᵥ φ' k')) := by
          rw [dot_sum_right]
          refine Finset.sum_congr rfl fun k' _ => ?_
          have hfactor : ∀ i : n, (star (V k j) • star (φ' k)) i * (V k' j' • φ' k') i =
              star (V k j) * (V k' j' * (star (φ' k) i * φ' k' i)) := by
            intro i
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          unfold dotProduct
          rw [Finset.sum_congr rfl (fun i _ => hfactor i)]
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
        rw [step1]
        have hδ : ∀ k' : Fin r', star (φ' k) ⬝ᵥ φ' k' = if k' = k then 1 else 0 := by
          intro k'
          by_cases hkk : k' = k
          · subst hkk; simp [hφ']
          · have hne : k ≠ k' := fun h => hkk h.symm
            simp [hkk, hφ', hne]
        rw [Finset.sum_congr rfl (fun k' _ => by rw [hδ k'])]
        rw [Finset.sum_eq_single k]
        · rw [if_pos rfl]
          have h1 : V k j = star (U j k) := hVeq k j
          have h2 : V k j' = star (U j' k) := hVeq k j'
          rw [h1, h2, star_star]
          ring
        · intro b _ hb
          rw [if_neg hb]
          ring
        · intro hcon; exact absurd (Finset.mem_univ k) hcon
      rw [hφ] at e2
      exact e2.symm
    refine ⟨U, hUUH, hUHU, hU_ne, hφrel, hψrel⟩
  exact ⟨existence, uniqueness⟩
