-- Prove2me | solution 1 for KeylQIT.Channels.theorem_2_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:50:40.08722+00:00
-- url     : https://prove2.me/submissions/000ac807-1776-4bdc-845c-ba8a9894a756

import Mathlib
import Definitions.hex_3e.hex_fe.Def_KeylQIT_Channels_IsSchmidtDecomposition
import Definitions.hex_0e.hex_f1.Def_KeylQIT_Channels_partialTrace
import Definitions.hex_b5.hex_78.Def_KeylQIT_Channels_IsDensityOperator
import Definitions.hex_88.hex_53.Def_KeylQIT_Channels_IsCompletelyPositive
import Definitions.hex_57.hex_8e.Def_KeylQIT_Channels_idTensorDual

open scoped Matrix ComplexOrder Kronecker MatrixOrder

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


theorem solution_schmidt {n m : Type} [Fintype n] [Fintype m] (Ψ : n × m → ℂ) :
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

private theorem psd_congr {p q : Type} [Fintype p] [DecidableEq p] [Fintype q]
    (G : Matrix p q ℂ) (A : Matrix p p ℂ) (hA : A.PosSemidef) :
    (Gᴴ * A * G).PosSemidef := by
  set S := CFC.sqrt A with hSdef
  have hSpsd : S.PosSemidef := by
    have h : (CFC.sqrt A - 0).PosSemidef := CFC.sqrt_nonneg A
    simpa [hSdef] using h
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have heq : Gᴴ * A * G = (S * G)ᴴ * (S * G) := by
    rw [Matrix.conjTranspose_mul, hSpsd.isHermitian.eq, ← hsq]
    simp [Matrix.mul_assoc]
  rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem psd_kron_one {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A : Matrix p p ℂ) (hA : A.PosSemidef) :
    (A ⊗ₖ (1 : Matrix q q ℂ)).PosSemidef := by
  obtain ⟨S, hS⟩ : ∃ S : Matrix p p ℂ, Sᴴ * S = A := by
    refine ⟨CFC.sqrt A, ?_⟩
    have hpsd : (CFC.sqrt A).PosSemidef := by
      have h : (CFC.sqrt A - 0).PosSemidef := CFC.sqrt_nonneg A
      simpa using h
    rw [hpsd.isHermitian.eq]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have heq : A ⊗ₖ (1 : Matrix q q ℂ) = (S ⊗ₖ (1 : Matrix q q ℂ))ᴴ * (S ⊗ₖ (1 : Matrix q q ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hS]; simp
  rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Entry formula for `KeylQIT.Channels.idTensorDual T (KeylQIT.Channels.ketbra Ψ)` (probe9 fix: parenthesize
`(T (single …)) a b`; indices: row `(q.1,q.2)`, column `(p.1,p.2)` gives
`Ψ (p.1, a) * star (Ψ (q.1, b)) * (T (single q.2 p.2 1)) b a`). -/
private theorem idTensorDual_ketbra_apply {n n1 k : Type} [Fintype n] [DecidableEq n]
    [Fintype n1] [DecidableEq n1] [Fintype k] [DecidableEq k]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ) (Ψ : n × k → ℂ) (p q : n × n1) :
    KeylQIT.Channels.idTensorDual T (KeylQIT.Channels.ketbra Ψ) p q
      = ∑ a : k, ∑ b : k, Ψ (p.1, a) * star (Ψ (q.1, b)) * (T (Matrix.single q.2 p.2 (1:ℂ))) b a := by
  unfold KeylQIT.Channels.idTensorDual KeylQIT.Channels.ketbra Matrix.vecMulVec
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : n, ∀ y : k,
      (∑ j : n × k, Ψ (x, y) * star Ψ j *
        ((if q.1 = j.1 ∧ p.1 = x then (1:ℂ) else 0) * (T (Matrix.single q.2 p.2 (1:ℂ))) j.2 y))
      = if p.1 = x then ∑ b : k, Ψ (x, y) * star (Ψ (q.1, b)) * (T (Matrix.single q.2 p.2 (1:ℂ))) b y else 0 := by
    intro x y
    by_cases hx : p.1 = x
    · rw [if_pos hx]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hh : ∀ j2 : k, (∑ j1 : n, Ψ (x, y) * star (Ψ (j1, j2)) *
          ((if q.1 = j1 ∧ p.1 = x then (1:ℂ) else 0) * (T (Matrix.single q.2 p.2 (1:ℂ))) j2 y))
          = Ψ (x, y) * star (Ψ (q.1, j2)) * (T (Matrix.single q.2 p.2 (1:ℂ))) j2 y := by
        intro j2
        rw [Finset.sum_eq_single q.1]
        · simp [hx]
        · intro b _ hb; simp [show ¬(q.1 = b ∧ p.1 = x) from fun h => hb h.1.symm]
        · intro h; simp at h
      exact Finset.sum_congr rfl (fun j2 _ => hh j2)
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro j _
      have hnc : ¬(q.1 = j.1 ∧ p.1 = x) := fun h => hx h.2
      simp [hnc]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hinner x y))]
  rw [Finset.sum_eq_single p.1]
  · simp only [if_pos rfl]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · intro b _ hb
    simp [show ¬p.1 = b from fun h => hb h.symm]
  · intro h; simp at h

/-- `KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ) = Mᴴ * M` entrywise, `M i a = Ψ (i,a)`. -/
private theorem partialTraceLeft_ketbra_apply {n k : Type} [Fintype n] [Fintype k]
    (Ψ : n × k → ℂ) (a b : k) :
    KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ) a b
      = ∑ i, Ψ (i,a) * star (Ψ (i,b)) := by
  simp [KeylQIT.Channels.partialTraceLeft, KeylQIT.Channels.ketbra, Matrix.vecMulVec]

theorem solution {n n1 : Type} [Fintype n] [DecidableEq n] [Fintype n1] [DecidableEq n1]
    (ρ : Matrix (n × n1) (n × n1) ℂ) (hρ : KeylQIT.Channels.IsDensityOperator ρ) :
    (∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (Ψ : n × k → ℂ)
        (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ),
      star Ψ ⬝ᵥ Ψ = 1 ∧ KeylQIT.Channels.IsChannel T ∧ ρ = KeylQIT.Channels.idTensorDual T (KeylQIT.Channels.ketbra Ψ)) ∧
    (∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (Ψ : n × k → ℂ)
        (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ),
      star Ψ ⬝ᵥ Ψ = 1 ∧ KeylQIT.Channels.IsChannel T ∧ ρ = KeylQIT.Channels.idTensorDual T (KeylQIT.Channels.ketbra Ψ) ∧
      ∀ v : k → ℂ, KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ) *ᵥ v = 0 → v = 0) ∧
    (∀ (k k' : Type) [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k']
      (Ψ : n × k → ℂ) (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ)
      (Ψ' : n × k' → ℂ) (T' : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k' k' ℂ),
      star Ψ ⬝ᵥ Ψ = 1 → KeylQIT.Channels.IsChannel T → ρ = KeylQIT.Channels.idTensorDual T (KeylQIT.Channels.ketbra Ψ) →
      (∀ v : k → ℂ, KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ) *ᵥ v = 0 → v = 0) →
      star Ψ' ⬝ᵥ Ψ' = 1 → KeylQIT.Channels.IsChannel T' → ρ = KeylQIT.Channels.idTensorDual T' (KeylQIT.Channels.ketbra Ψ') →
      (∀ v : k' → ℂ, KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ') *ᵥ v = 0 → v = 0) →
      ∃ U : Matrix k k' ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        KeylQIT.Channels.ketbra Ψ' = ((1 : Matrix n n ℂ) ⊗ₖ U)ᴴ * KeylQIT.Channels.ketbra Ψ * ((1 : Matrix n n ℂ) ⊗ₖ U) ∧
        ∀ A : Matrix n1 n1 ℂ, T' A = Uᴴ * T A * U) := by
  classical
  obtain ⟨hρpsd, hρtr⟩ := hρ
  -- Purification Ψ₀(x,a) = (√ρ) x a, x,a : n×n1
  set S : Matrix (n × n1) (n × n1) ℂ := CFC.sqrt ρ with hSdef
  have hSpsd : S.PosSemidef := by
    have h : (CFC.sqrt ρ - 0).PosSemidef := CFC.sqrt_nonneg ρ
    simpa [hSdef] using h
  have hSherm : S.IsHermitian := hSpsd.isHermitian
  have hSsq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρpsd.nonneg
  set Ψ₀ : (n × n1) × (n × n1) → ℂ := fun p => S p.1 p.2 with hΨ₀def
  have hnorm₀ : star Ψ₀ ⬝ᵥ Ψ₀ = 1 := by
    have e1 : star Ψ₀ ⬝ᵥ Ψ₀ = ∑ x : n × n1, ∑ a : n × n1, star (S a x) * S a x := by
      unfold dotProduct
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      simp [hΨ₀def, Pi.star_apply]
    have e2 : (Sᴴ * S).trace = ∑ x : n × n1, ∑ a : n × n1, star (S a x) * S a x := by
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_apply]; rfl
    rw [e1, ← e2, hSherm.eq, hSsq, hρtr]
  -- Schmidt of Ψ₀: first factor n×n1, second factor n×n1
  obtain ⟨⟨r, lam, φ, ψ, hsch⟩, hschuniq⟩ := solution_schmidt Ψ₀
  obtain ⟨hφorth, hψorth, hlampos, hΨ₀exp⟩ := hsch
  -- pointwise: S x a = ∑j √λj φj x ψj a
  have hSex : ∀ x a : n × n1, S x a = ∑ j, (Real.sqrt (lam j) : ℂ) * (φ j x * ψ j a) := by
    intro x a
    have h := congrFun hΨ₀exp (x, a)
    simpa [hΨ₀def] using h
  -- ρ x a = ∑ y S x y * S y a  (S*S=ρ and S hermitian ⇒ S y a = star (S a y))
  have hSentry : ∀ x a : n × n1, ρ x a = ∑ y : n × n1, S x y * star (S a y) := by
    intro x a
    have h := congrFun (congrFun hSsq x) a
    rw [Matrix.mul_apply] at h
    refine h.symm.trans (Finset.sum_congr rfl fun y _ => ?_)
    have hy : star (S a y) = S y a := by
      have hh := congrFun (congrFun hSherm.eq y) a
      simp only [Matrix.conjTranspose_apply] at hh
      rw [hh]
    rw [hy]
  -- Truncated vectors: F j : n × (n1 × Fin r) → ℂ?  Use auxiliary Schmidt-style data on n × (Fin r × n1):
  -- Φ : Fin r → n → ℂ?  Instead directly define PsiT : n × (Fin r × n1) → ℂ,
  -- PsiT (i,(j,b)) = √λj * φ j (i,b) * 1?  Norm/faithful then involve ψ-side sums as below.
  -- We use the vectors α j b i := φ j (i,b) (in ℂ^(n×n1)) and the ψ j coordinates as weights.
  -- Define PsiT(i,(j,b)) = √λj * φ j (i,b).
  set PsiT : n × (Fin r × n1) → ℂ := fun p => (Real.sqrt (lam p.2.1) : ℂ) * φ p.2.1 (p.1, p.2.2) with hPsiTdef
  -- ∑ lam = 1 and norm of PsiT, via Schmidt orthonormality
  have hlam_sum : (∑ j, (lam j : ℂ)) = 1 := by
    have hnorm : star Ψ₀ ⬝ᵥ Ψ₀ = ∑ j, (lam j : ℂ) := by
      rw [hΨ₀exp]
      unfold dotProduct
      rw [Fintype.sum_prod_type]
      have hstar : ∀ p : (n × n1) × (n × n1),
          star (fun p => ∑ j, (Real.sqrt (lam j) : ℂ) * (φ j p.1 * ψ j p.2)) p =
            ∑ j, (Real.sqrt (lam j) : ℂ) * (star (φ j p.1) * star (ψ j p.2)) := by
        intro p
        simp only [Pi.star_apply]
        show star (∑ j, (Real.sqrt (lam j) : ℂ) * (φ j p.1 * ψ j p.2)) = _
        rw [star_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        ring
      -- pointwise product then sums over (x,a): swap to j,k then factor
      have hpt : ∀ x a : n × n1,
          (star (fun p => ∑ j, (Real.sqrt (lam j) : ℂ) * (φ j p.1 * ψ j p.2)) (x, a)) *
            ((fun p => ∑ j, (Real.sqrt (lam j) : ℂ) * (φ j p.1 * ψ j p.2)) (x, a)) =
          ∑ j, ∑ k, (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) *
            ((star (φ j x) * φ k x) * (star (ψ j a) * ψ k a)) := by
        intro x a
        rw [hstar (x,a), Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ => hpt x a))]
      -- ∑ x ∑ a ∑ j ∑ k ... = ∑ j ∑ k √λj√λk (star φj ⬝ φk) (star ψj ⬝ ψk)
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      -- now outer a, inner x, then j,k: use sum_comm repeatedly via congr
      have hswap : ∀ a : n × n1, (∑ x : n × n1, ∑ j, ∑ k, (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) *
            ((star (φ j x) * φ k x) * (star (ψ j a) * ψ k a))) =
          ∑ j, ∑ k, (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) *
            ((star (ψ j a) * ψ k a) * (star (φ j) ⬝ᵥ φ k)) := by
        intro a
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdot : (star (φ j) ⬝ᵥ φ k) = ∑ x : n × n1, star (φ j x) * φ k x := rfl
        calc (∑ x : n × n1, (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) * ((star (φ j x) * φ k x) * (star (ψ j a) * ψ k a)))
            = (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) * ((star (ψ j a) * ψ k a) * (∑ x : n × n1, star (φ j x) * φ k x)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              ring
          _ = (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) * ((star (ψ j a) * ψ k a) * (star (φ j) ⬝ᵥ φ k)) := by rw [hdot]
      rw [Finset.sum_congr rfl (fun a _ => hswap a)]
      -- goal: ∑ a ∑ j ∑ k √λj√λk ((starψj a * ψk a) * (starφj ⬝ φk)) = ∑ j lam j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      -- ∑ k ∑ a ...
      rw [Finset.sum_eq_single j]
      · rw [hφorth j j]
        simp only [if_pos rfl]
        have hψjj : (∑ a : n × n1, (star (ψ j a) * ψ j a) * (1 : ℂ)) = 1 := by
          have h : star (ψ j) ⬝ᵥ ψ j = 1 := by rw [hψorth j j]; simp
          have h2 : (∑ a : n × n1, (star (ψ j a) * ψ j a) * (1 : ℂ)) = star (ψ j) ⬝ᵥ ψ j := by
            unfold dotProduct
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [Pi.star_apply]
          rw [h2, h]
        have hss : (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) = (lam j : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlampos j))]
        calc ∑ a : n × n1, (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) * ((star (ψ j a) * ψ j a) * 1)
            = ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ)) * (∑ a, (star (ψ j a) * ψ j a) * 1) := by
              rw [Finset.mul_sum]
          _ = (lam j : ℂ) := by rw [hss, hψjj, mul_one]
      · intro k _ hk
        have h0 : star (φ j) ⬝ᵥ φ k = (0 : ℂ) := by
          rw [hφorth j k]
          exact if_neg (fun h => hk h.symm)
        rw [h0]
        simp
      · intro hcon; simp at hcon
    rw [hnorm₀] at hnorm
    exact hnorm.symm
  -- PsiT norm = ∑ lam = 1
  have hPsiTnorm : star PsiT ⬝ᵥ PsiT = 1 := by
    have e : star PsiT ⬝ᵥ PsiT = ∑ j, (lam j : ℂ) := by
      have hterm : ∀ p : n × (Fin r × n1),
          star (PsiT p) * PsiT p =
            (lam p.2.1 : ℂ) * (star (φ p.2.1 (p.1, p.2.2)) * φ p.2.1 (p.1, p.2.2)) := by
        intro p
        obtain ⟨i, j, b⟩ := p
        simp only [hPsiTdef, Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hss : (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) = (lam j : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlampos j))]
        calc starRingEnd ℂ (φ j (i,b)) * (Real.sqrt (lam j) : ℂ) * ((Real.sqrt (lam j) : ℂ) * φ j (i,b))
            = ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ)) * (star (φ j (i,b)) * φ j (i,b)) := by
              simp only [starRingEnd_apply]; ring
          _ = (lam j : ℂ) * (star (φ j (i,b)) * φ j (i,b)) := by rw [hss]
      have hdot : star PsiT ⬝ᵥ PsiT = ∑ p : n × (Fin r × n1), star (PsiT p) * PsiT p := rfl
      rw [hdot, Finset.sum_congr rfl (fun p _ => hterm p)]
      -- ∑_{(i,(j,b))} lam_j * (star φj(i,b) * φj(i,b)) = ∑ j lam_j
      have htotal : (∑ p : n × (Fin r × n1), (lam p.2.1 : ℂ) * (star (φ p.2.1 (p.1, p.2.2)) * φ p.2.1 (p.1, p.2.2))) =
          ∑ j, (lam j : ℂ) * (∑ x : n × n1, star (φ j x) * φ j x) := by
        have step1 : (∑ p : n × (Fin r × n1), (lam p.2.1 : ℂ) * (star (φ p.2.1 (p.1, p.2.2)) * φ p.2.1 (p.1, p.2.2))) =
            ∑ i : n, ∑ j, ∑ b : n1, (lam j : ℂ) * (star (φ j (i,b)) * φ j (i,b)) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro i _
          exact Fintype.sum_prod_type (fun q : Fin r × n1 => (lam q.1 : ℂ) * (star (φ q.1 (i, q.2)) * φ q.1 (i, q.2)))
        rw [step1, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        have step3 : (∑ y : n1, ∑ x : n, (lam j : ℂ) * (star (φ j (x,y)) * φ j (x,y))) =
            (lam j : ℂ) * (∑ y : n1, ∑ x : n, star (φ j (x,y)) * φ j (x,y)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun y _ => (Finset.mul_sum ..).symm)
        rw [step3]
        congr 1
        rw [Finset.sum_comm]
        exact (Fintype.sum_prod_type (fun x : n × n1 => star (φ j x) * φ j x)).symm
      rw [htotal]
      apply Finset.sum_congr rfl
      intro j _
      have hφnorm : star (φ j) ⬝ᵥ φ j = 1 := by rw [hφorth j j]; simp
      have h2 : (∑ x : n × n1, star (φ j x) * φ j x) = 1 := by
        unfold dotProduct at hφnorm
        rw [← hφnorm]
        apply Finset.sum_congr rfl
        intro x _
        simp [Pi.star_apply]
      rw [h2, mul_one]
    rw [e, hlam_sum]
  -- Schmidt of PsiT (as element of n × (Fin r × n1)): gives mu, alpha, beta with beta orthonormal on Fin r × n1.
  obtain ⟨⟨r2, mu, alpha, beta, hschT⟩, hschTuniq⟩ := solution_schmidt PsiT
  obtain ⟨halphaorth, hbetaorth, hmupos, hPsiTexp⟩ := hschT
  -- alpha : Fin r2 → n → ℂ (eigenvectors of rhoA), beta : Fin r2 → (Fin r × n1) → ℂ
  -- PsiHat (i,t) := √mu_t * alpha t i  -- faithful purification on n × Fin r2
  set PsiHat : n × Fin r2 → ℂ := fun p => (Real.sqrt (mu p.2) : ℂ) * alpha p.2 p.1 with hPsiHatdef
  have hPsiHatnorm : star PsiHat ⬝ᵥ PsiHat = 1 := by
    have e1 : star PsiHat ⬝ᵥ PsiHat = ∑ t, (mu t : ℂ) := by
      have hdot : star PsiHat ⬝ᵥ PsiHat = ∑ p : n × Fin r2, star (PsiHat p) * PsiHat p := rfl
      rw [hdot, Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      -- ∑ i, star(alpha t i) * alpha t i = 1, multiplied by mu after sqrt²
      have hterm : ∀ i : n, star (PsiHat (i,t)) * PsiHat (i,t) =
          (mu t : ℂ) * (star (alpha t i) * alpha t i) := by
        intro i
        simp only [hPsiHatdef, Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hss : (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t) : ℂ) = (mu t : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hmupos t))]
        calc starRingEnd ℂ (alpha t i) * (Real.sqrt (mu t) : ℂ) * ((Real.sqrt (mu t) : ℂ) * alpha t i)
            = ((Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t) : ℂ)) * (star (alpha t i) * alpha t i) := by
              simp only [starRingEnd_apply]; ring
          _ = (mu t : ℂ) * (star (alpha t i) * alpha t i) := by rw [hss]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
      have hnorm : (∑ i : n, star (alpha t i) * alpha t i) = 1 := by
        have h : star (alpha t) ⬝ᵥ alpha t = 1 := by rw [halphaorth t t]; simp
        unfold dotProduct at h
        rw [← h]
        apply Finset.sum_congr rfl
        intro i _
        simp [Pi.star_apply]
      rw [hnorm, mul_one]
    -- ∑ mu = ‖PsiT‖² = 1: PsiT Schmidt-expansion norm (same computation as hlam_sum but for PsiT)
    have hmu_sum : (∑ t, (mu t : ℂ)) = 1 := by
      have hnorm : star PsiT ⬝ᵥ PsiT = ∑ t, (mu t : ℂ) := by
        rw [hPsiTexp]
        unfold dotProduct
        rw [Fintype.sum_prod_type]
        have hstar : ∀ p : n × (Fin r × n1),
            star (fun p => ∑ t, (Real.sqrt (mu t) : ℂ) * (alpha t p.1 * beta t p.2)) p =
              ∑ t, (Real.sqrt (mu t) : ℂ) * (star (alpha t p.1) * star (beta t p.2)) := by
          intro p
          simp only [Pi.star_apply]
          show star (∑ t, (Real.sqrt (mu t) : ℂ) * (alpha t p.1 * beta t p.2)) = _
          rw [star_sum]
          apply Finset.sum_congr rfl
          intro t _
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
        have hpt : ∀ i : n, ∀ k : Fin r × n1,
            star (fun p => ∑ t, (Real.sqrt (mu t) : ℂ) * (alpha t p.1 * beta t p.2)) (i,k) *
              (fun p => ∑ t, (Real.sqrt (mu t) : ℂ) * (alpha t p.1 * beta t p.2)) (i,k) =
            ∑ t, ∑ t', (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t') : ℂ) *
              ((star (alpha t i) * alpha t' i) * (star (beta t k) * beta t' k)) := by
          intro i k
          rw [hstar (i,k), Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t' _
          ring
        rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => hpt i k))]
        rw [Finset.sum_comm]
        -- ∑ k ∑ i ∑ t ∑ t' ... : swap i inside k, then t outer twice
        have hswap3 : ∀ k : Fin r × n1, (∑ i : n, ∑ t, ∑ t', (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t') : ℂ) *
              ((star (alpha t i) * alpha t' i) * (star (beta t k) * beta t' k))) =
            ∑ t, ∑ t', (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t') : ℂ) *
              ((star (beta t k) * beta t' k) * (star (alpha t) ⬝ᵥ alpha t')) := by
          intro k
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t' _
          have hdot : (star (alpha t) ⬝ᵥ alpha t') = ∑ i : n, star (alpha t i) * alpha t' i := rfl
          calc (∑ i : n, (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t') : ℂ) * ((star (alpha t i) * alpha t' i) * (star (beta t k) * beta t' k)))
              = (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t') : ℂ) * ((star (beta t k) * beta t' k) * (∑ i : n, star (alpha t i) * alpha t' i)) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                ring
            _ = (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t') : ℂ) * ((star (beta t k) * beta t' k) * (star (alpha t) ⬝ᵥ alpha t')) := by rw [hdot]
        rw [Finset.sum_congr rfl (fun k _ => hswap3 k), Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_comm, Finset.sum_eq_single t]
        · have hss : (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t) : ℂ) = (mu t : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hmupos t))]
          have hal : star (alpha t) ⬝ᵥ alpha t = 1 := by rw [halphaorth t t]; simp
          have hbe : star (beta t) ⬝ᵥ beta t = 1 := by rw [hbetaorth t t]; simp
          have hbe2 : (∑ k : Fin r × n1, star (beta t k) * beta t k) = 1 := by
            unfold dotProduct at hbe
            rw [← hbe]
            apply Finset.sum_congr rfl
            intro k _
            simp [Pi.star_apply]
          calc ∑ k : Fin r × n1, (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t) : ℂ) *
                ((star (beta t k) * beta t k) * (star (alpha t) ⬝ᵥ alpha t))
              = ((Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t) : ℂ)) * ((star (alpha t) ⬝ᵥ alpha t) * (∑ k, star (beta t k) * beta t k)) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k _
                ring
            _ = (mu t : ℂ) := by rw [hss, hal, hbe2]; ring
        · intro t' _ ht'
          have h0 : star (alpha t) ⬝ᵥ alpha t' = 0 := by
            rw [halphaorth t t']
            exact if_neg (fun h => ht' h.symm)
          rw [h0]
          simp
        · intro hcon; simp at hcon
      rw [hPsiTnorm] at hnorm
      exact hnorm.symm
    rw [e1, hmu_sum]
  -- W : Matrix (Fin r × n1) (Fin r2) ℂ, W k t = beta t k (isometry: Wᴴ * W = 1)
  let W : Matrix (Fin r × n1) (Fin r2) ℂ := fun k t => beta t k
  have hWjk : ∀ k t, W k t = beta t k := fun _ _ => rfl
  have hWiso : Wᴴ * W = 1 := by
    ext s u
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    have h := hbetaorth s u
    unfold dotProduct at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro k _
    simp [hWjk, Pi.star_apply]
  -- T(A) := Wᴴ * (1 ⊗ₖ A) * W : B(n1) → B(Fin r2), the same-j contraction.
  set Tmap : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix (Fin r2) (Fin r2) ℂ :=
    { toFun := fun A => Wᴴ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ A) * W,
      map_add' := by intro A B; simp only [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul],
      map_smul' := by
        intro c A
        ext t' t
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc (∑ j_1, star (W j_1 t') * ((if j_1.1 = j.1 then 1 else 0) * (c * A j_1.2 j.2))) * W j t
            = ∑ j_1, (star (W j_1 t') * ((if j_1.1 = j.1 then 1 else 0) * (c * A j_1.2 j.2))) * W j t := Finset.sum_mul _ _ _
          _ = c * ((∑ j_1, star (W j_1 t') * ((if j_1.1 = j.1 then 1 else 0) * A j_1.2 j.2)) * W j t) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j_1 _ => ?_
              ring } with hTdef
  have hTapply : ∀ (A : Matrix n1 n1 ℂ) (t' t : Fin r2),
      Tmap A t' t = ∑ j : Fin r, ∑ b : n1, ∑ b' : n1, star (beta t' (j, b)) * A b b' * beta t (j, b') := by
    intro A t' t
    show (Wᴴ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ A) * W) t' t = _
    have hexp : (Wᴴ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ A) * W) t' t
        = ∑ k : Fin r × n1, ∑ k' : Fin r × n1, (if k'.1 = k.1 then (1:ℂ) else 0) *
            (star (beta t' k') * A k'.2 k.2 * beta t k) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hWjk]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k' _ => ?_
      by_cases h : k'.1 = k.1 <;> simp [h] <;> ring
    rw [hexp]
    calc (∑ k : Fin r × n1, ∑ k' : Fin r × n1, (if k'.1 = k.1 then (1:ℂ) else 0) *
            (star (beta t' k') * A k'.2 k.2 * beta t k))
        = ∑ j : Fin r, ∑ b : n1, ∑ j' : Fin r, ∑ b' : n1,
            (if j' = j then (1:ℂ) else 0) * (star (beta t' (j', b')) * A b' b * beta t (j, b)) := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ j : Fin r, ∑ b : n1, ∑ b' : n1, star (beta t' (j, b')) * A b' b * beta t (j, b) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'
            rw [if_neg hj']; ring
          · intro hcon; exact absurd (Finset.mem_univ j) hcon
      _ = ∑ j : Fin r, ∑ b : n1, ∑ b' : n1, star (beta t' (j, b)) * A b b' * beta t (j, b') := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
  -- Unital: T 1 = Wᴴ * (1 ⊗ₖ 1) * W = Wᴴ * W = 1.
  have hT1 : Tmap 1 = 1 := by
    show Wᴴ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix n1 n1 ℂ)) * W = 1
    rw [Matrix.one_kronecker_one, Matrix.mul_one, hWiso]
  -- Completely positive: Stinespring form, entrywise via hTapply, then psd_congr/psd_kron_one.
  have hTCP : KeylQIT.Channels.IsCompletelyPositive Tmap := by
    intro rA AA hAA
    have hG : ∀ j : Fin r, ∃ G : Matrix (n1 × Fin rA) (Fin r2 × Fin rA) ℂ,
        G = Matrix.of (fun (x : n1 × Fin rA) (y : Fin r2 × Fin rA) =>
          if x.2 = y.2 then beta y.1 (j, x.1) else (0:ℂ)) := fun j =>
      ⟨Matrix.of (fun (x : n1 × Fin rA) (y : Fin r2 × Fin rA) =>
        if x.2 = y.2 then beta y.1 (j, x.1) else (0:ℂ)), rfl⟩
    have hCPentry : ∀ (j : Fin r) (p q : Fin r2 × Fin rA),
        ((Matrix.of (fun (x : n1 × Fin rA) (y : Fin r2 × Fin rA) =>
            if x.2 = y.2 then beta y.1 (j, x.1) else (0:ℂ)))ᴴ *
          AA *
          (Matrix.of (fun (x : n1 × Fin rA) (y : Fin r2 × Fin rA) =>
            if x.2 = y.2 then beta y.1 (j, x.1) else (0:ℂ)))) p q
        = ∑ x : n1, ∑ y : n1, star (beta p.1 (j, x)) * AA (x, p.2) (y, q.2) * beta q.1 (j, y) := by
      intro j p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hinner : ∀ m' : n1 × Fin rA,
          (∑ m : n1 × Fin rA, star (if m.2 = p.2 then beta p.1 (j, m.1) else (0:ℂ)) * AA m m')
          = ∑ b : n1, star (beta p.1 (j, b)) * AA (b, p.2) m' := by
        intro m'
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single p.2]
        · simp only [ite_true, mul_comm]
        · intro a' _ ha'
          rw [if_neg (fun h => ha' h)]
          simp
        · intro hcon; exact absurd (Finset.mem_univ p.2) hcon
      rw [Finset.sum_congr rfl (fun m' _ => by rw [hinner m'])]
      calc (∑ m' : n1 × Fin rA, (∑ b : n1, star (beta p.1 (j, b)) * AA (b, p.2) m') *
              (if m'.2 = q.2 then beta q.1 (j, m'.1) else (0:ℂ)))
          = ∑ b' : n1, ∑ b : n1, star (beta p.1 (j, b)) * AA (b, p.2) (b', q.2) * beta q.1 (j, b') := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [Finset.sum_eq_single q.2]
            · simp only [ite_true, Finset.sum_mul]
            · intro a' _ ha'
              rw [if_neg (fun h => ha' h)]
              simp
            · intro hcon; exact absurd (Finset.mem_univ q.2) hcon
        _ = ∑ x : n1, ∑ y : n1, star (beta p.1 (j, x)) * AA (x, p.2) (y, q.2) * beta q.1 (j, y) := by
            rw [Finset.sum_comm]
    have hteq : KeylQIT.Channels.tensorId Tmap rA AA =
        ∑ j : Fin r, (Matrix.of (fun (x : n1 × Fin rA) (y : Fin r2 × Fin rA) =>
            if x.2 = y.2 then beta y.1 (j, x.1) else (0:ℂ)))ᴴ *
          AA *
          (Matrix.of (fun (x : n1 × Fin rA) (y : Fin r2 × Fin rA) =>
            if x.2 = y.2 then beta y.1 (j, x.1) else (0:ℂ))) := by
      ext p q
      obtain ⟨t', a⟩ := p
      obtain ⟨t, b⟩ := q
      show KeylQIT.Channels.tensorId Tmap rA AA (t', a) (t, b) = _
      unfold KeylQIT.Channels.tensorId
      have hsum : (∑ i : Fin r2 × Fin rA, ∑ k : Fin r2 × Fin rA,
          (0:ℂ)) = 0 := by simp
      have h1 : Tmap (fun i k => AA (i, a) (k, b)) t' t
          = ∑ j : Fin r, ∑ x : n1, ∑ y : n1, star (beta t' (j, x)) * ((fun i k => AA (i, a) (k, b)) x y) * beta t (j, y) :=
        hTapply _ t' t
      rw [h1]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (hCPentry j (t', a) (t, b)).symm
    rw [hteq]
    exact Matrix.posSemidef_sum Finset.univ fun j _ => psd_congr _ AA hAA
  have hTchannel : KeylQIT.Channels.IsChannel Tmap := ⟨hTCP, hT1⟩

  -- hSex sesquilinearity: ρ (i,b) (i',b') = ∑_j λ_j φ_j(i,b) star(φ_j(i',b')).
  have hρentry : ∀ (i i' : n) (b b' : n1),
      ρ (i, b) (i', b') = ∑ j : Fin r, (lam j : ℂ) * φ j (i, b) * star (φ j (i', b')) := by
    intro i i' b b'
    rw [hSentry]
    have hstar : ∀ y : n × n1, star (S (i', b') y) =
        ∑ k, (Real.sqrt (lam k) : ℂ) * (star (φ k (i', b')) * star (ψ k y)) := by
      intro y
      rw [hSex, star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    have hpt : ∀ y : n × n1, S (i, b) y * star (S (i', b') y) =
        ∑ j : Fin r, ∑ k : Fin r, (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) *
          (φ j (i,b) * star (φ k (i',b')) * (ψ j y * star (ψ k y))) := by
      intro y
      rw [hSex (i,b) y, hstar y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [Finset.sum_congr rfl (fun y _ => hpt y)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · have hss : (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) = (lam j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlampos j))]
      have hpsi_jj : (∑ y : n × n1, star (ψ j y) * ψ j y) = 1 := by
        have h := hψorth j j
        rw [if_pos rfl] at h
        unfold dotProduct at h
        rw [← h]
        exact Finset.sum_congr rfl fun y _ => by simp [Pi.star_apply]
      have hfactor : ∀ y : n × n1, (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) *
            (φ j (i,b) * star (φ j (i',b')) * (ψ j y * star (ψ j y))) =
          ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) * (φ j (i,b) * star (φ j (i',b')))) * (ψ j y * star (ψ j y)) := fun y => by ring
      rw [Finset.sum_congr rfl (fun y _ => hfactor y), ← Finset.mul_sum]
      have hswap : (∑ y : n × n1, ψ j y * star (ψ j y)) = 1 := by
        rw [← hpsi_jj]
        exact Finset.sum_congr rfl fun y _ => mul_comm _ _
      rw [hswap, hss]
      ring
    · intro k _ hjk
      have hpsi_jk : (∑ y : n × n1, ψ j y * star (ψ k y)) = 0 := by
        have h := hψorth k j
        rw [if_neg hjk] at h
        unfold dotProduct at h
        rw [← h]
        exact Finset.sum_congr rfl fun y _ => by simp [Pi.star_apply, mul_comm]
      have hfactor : ∀ y : n × n1, (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) *
            (φ j (i,b) * star (φ k (i',b')) * (ψ j y * star (ψ k y))) =
          ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam k) : ℂ) * (φ j (i,b) * star (φ k (i',b')))) * (ψ j y * star (ψ k y)) := fun y => by ring
      rw [Finset.sum_congr rfl (fun y _ => hfactor y), ← Finset.mul_sum, hpsi_jk]
      ring
    · intro hcon; exact absurd (Finset.mem_univ j) hcon
  -- ρ-entry via PsiT/beta reconstruction.
  have hPsiTPoint : ∀ (i : n) (j : Fin r) (b : n1),
      PsiT (i, (j, b)) = ∑ t, (Real.sqrt (mu t) : ℂ) * (alpha t i * beta t (j, b)) := by
    intro i j b
    have h := congrFun hPsiTexp (i, (j, b))
    simpa [hPsiTdef] using h
  have hρentryBeta : ∀ (i i' : n) (b b' : n1),
      ρ (i, b) (i', b') =
        ∑ t : Fin r2, ∑ t' : Fin r2, (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t') : ℂ) *
          (alpha t i * star (alpha t' i') * (∑ j : Fin r, beta t (j, b) * star (beta t' (j, b')))) := by
    intro i i' b b'
    have hstep : ρ (i, b) (i', b') =
        ∑ j : Fin r, PsiT (i, (j, b)) * star (PsiT (i', (j, b'))) := by
      rw [hρentry]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hss : (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) = (lam j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlampos j))]
      have hPsiTj : PsiT (i, (j, b)) = (Real.sqrt (lam j) : ℂ) * φ j (i, b) := rfl
      have hPsiTj' : PsiT (i', (j, b')) = (Real.sqrt (lam j) : ℂ) * φ j (i', b') := rfl
      rw [hPsiTj, hPsiTj']
      calc (lam j : ℂ) * φ j (i, b) * star (φ j (i', b'))
          = ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ)) * (φ j (i, b) * star (φ j (i', b'))) := by rw [hss]; ring
        _ = ((Real.sqrt (lam j) : ℂ) * φ j (i, b)) * star ((Real.sqrt (lam j) : ℂ) * φ j (i', b')) := by
              simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
              ring
    rw [hstep]
    have hstarT : ∀ (j : Fin r),
        star (PsiT (i', (j, b'))) =
          ∑ t' : Fin r2, (Real.sqrt (mu t') : ℂ) * (star (alpha t' i') * star (beta t' (j, b'))) := by
      intro j
      rw [hPsiTPoint i' j b', star_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    -- expand pointwise, then pull j-sum inwards to t,t'
    have hpt : ∀ j : Fin r, PsiT (i, (j, b)) * star (PsiT (i', (j, b'))) =
        ∑ t : Fin r2, ∑ t' : Fin r2, (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t') : ℂ) *
          (alpha t i * star (alpha t' i') * (beta t (j, b) * star (beta t' (j, b')))) := by
      intro j
      rw [hPsiTPoint, hstarT j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      ring
    rw [Finset.sum_congr rfl (fun j _ => hpt j)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum]
  -- T on matrix units.
  have hTsingle : ∀ (b' b : n1) (t' t : Fin r2),
      Tmap (Matrix.single b' b (1 : ℂ)) t' t =
        ∑ j : Fin r, star (beta t' (j, b')) * beta t (j, b) := by
    intro b' b t' t
    rw [hTapply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single b']
    · rw [Finset.sum_eq_single b]
      · rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩]; ring
      · intro y _ hy
        have hne : ¬(b' = b' ∧ b = y) := by
          rintro ⟨-, h2⟩
          exact hy h2.symm
        rw [Matrix.single_apply, if_neg hne]; ring
      · intro h; simp at h
    · intro x _ hx
      apply Finset.sum_eq_zero; intro y _
      have hne : ¬(b' = x ∧ b = y) := by
        rintro ⟨h1, -⟩
        exact hx h1.symm
      rw [Matrix.single_apply, if_neg hne]; ring
    · intro h; simp at h
  -- ρ = KeylQIT.Channels.idTensorDual Tmap (KeylQIT.Channels.ketbra PsiHat)
  have hρeq : ρ = KeylQIT.Channels.idTensorDual Tmap (KeylQIT.Channels.ketbra PsiHat) := by
    ext p q
    obtain ⟨i, b⟩ := p
    obtain ⟨i', b'⟩ := q
    rw [idTensorDual_ketbra_apply, hρentryBeta]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hT1 : (Tmap (Matrix.single b' b (1 : ℂ))) a' a =
        ∑ j : Fin r, star (beta a' (j, b')) * beta a (j, b) := hTsingle b' b a' a
    rw [hT1]
    have hPsi : ∀ t : Fin r2, ∀ x : n, PsiHat (x, t) = (Real.sqrt (mu t) : ℂ) * alpha t x := by
      intro t x
      rfl
    rw [hPsi a i, hPsi a' i']
    have hswap : (∑ j : Fin r, star (beta a' (j, b')) * beta a (j, b)) =
        ∑ j : Fin r, beta a (j, b) * star (beta a' (j, b')) := by
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hswap]
    have hs : star ((Real.sqrt (mu a') : ℂ) * alpha a' i') =
        (Real.sqrt (mu a') : ℂ) * star (alpha a' i') := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hs]
    ring
  -- Faithfulness of PsiHat: (tr_H KeylQIT.Channels.ketbra PsiHat) v = 0 → v = 0.
  have hfaith : ∀ v : Fin r2 → ℂ,
      KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra PsiHat) *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hP : ∀ s t : Fin r2,
        KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra PsiHat) s t =
          (Real.sqrt (mu s) : ℂ) * (Real.sqrt (mu t) : ℂ) * (star (alpha t) ⬝ᵥ alpha s) := by
      intro s t
      rw [partialTraceLeft_ketbra_apply]
      have hterm : ∀ i : n, PsiHat (i, s) * star (PsiHat (i, t)) =
          ((Real.sqrt (mu s) : ℂ) * (Real.sqrt (mu t) : ℂ)) * (alpha s i * star (alpha t i)) := by
        intro i
        have hs : star (PsiHat (i, t)) = (Real.sqrt (mu t) : ℂ) * star (alpha t i) := by
          show star ((Real.sqrt (mu t) : ℂ) * alpha t i) = _
          rw [star_mul]
          have hsc : star ((Real.sqrt (mu t) : ℂ)) = (Real.sqrt (mu t) : ℂ) := by simp
          rw [hsc]
          ring
        rw [hs]
        ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
      congr 1
      have hdot : (star (alpha t) ⬝ᵥ alpha s) = ∑ i, alpha s i * star (alpha t i) := by
        unfold dotProduct
        exact Finset.sum_congr rfl fun i _ => by simp [Pi.star_apply, mul_comm]
      rw [hdot]
    have hrow : ∀ t : Fin r2,
        (KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra PsiHat) *ᵥ v) t =
          (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t) : ℂ) * v t := by
      intro t
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_congr rfl (fun s _ => by rw [hP t s] :
        ∀ s ∈ Finset.univ, KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra PsiHat) t s * v s = _)]
      rw [Finset.sum_eq_single t]
      · have hα : star (alpha t) ⬝ᵥ alpha t = 1 := by rw [halphaorth t t]; simp
        rw [hα]
        ring
      · intro s _ hs
        have h0 : star (alpha s) ⬝ᵥ alpha t = 0 := by
          rw [halphaorth s t]
          exact if_neg hs
        rw [h0]
        ring
      · intro hcon; simp at hcon
    funext t
    have ht := congrFun hv t
    rw [hrow t] at ht
    have hsqrt : (Real.sqrt (mu t) : ℂ) * (Real.sqrt (mu t) : ℂ) = (mu t : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hmupos t))]
    have hmune : (mu t : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (hmupos t).ne'
    rw [hsqrt] at ht
    simp only [Pi.zero_apply] at ht
    exact (mul_eq_zero.mp ht).resolve_left hmune
  -- Existence packages.
  have hex1 : ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (Ψ : n × k → ℂ)
        (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ),
      star Ψ ⬝ᵥ Ψ = 1 ∧ KeylQIT.Channels.IsChannel T ∧ ρ = KeylQIT.Channels.idTensorDual T (KeylQIT.Channels.ketbra Ψ) :=
    ⟨Fin r2, inferInstance, inferInstance, PsiHat, Tmap, hPsiHatnorm, hTchannel, hρeq⟩
  have hex2 : ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (Ψ : n × k → ℂ)
        (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ),
      star Ψ ⬝ᵥ Ψ = 1 ∧ KeylQIT.Channels.IsChannel T ∧ ρ = KeylQIT.Channels.idTensorDual T (KeylQIT.Channels.ketbra Ψ) ∧
      ∀ v : k → ℂ, KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ) *ᵥ v = 0 → v = 0 :=
    ⟨Fin r2, inferInstance, inferInstance, PsiHat, Tmap, hPsiHatnorm, hTchannel, hρeq, hfaith⟩
  -- Uniqueness.
  have huniq : ∀ (k k' : Type) [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k']
      (Ψ : n × k → ℂ) (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k k ℂ)
      (Ψ' : n × k' → ℂ) (T' : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix k' k' ℂ),
      star Ψ ⬝ᵥ Ψ = 1 → KeylQIT.Channels.IsChannel T → ρ = KeylQIT.Channels.idTensorDual T (KeylQIT.Channels.ketbra Ψ) →
      (∀ v : k → ℂ, KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ) *ᵥ v = 0 → v = 0) →
      star Ψ' ⬝ᵥ Ψ' = 1 → KeylQIT.Channels.IsChannel T' → ρ = KeylQIT.Channels.idTensorDual T' (KeylQIT.Channels.ketbra Ψ') →
      (∀ v : k' → ℂ, KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ') *ᵥ v = 0 → v = 0) →
      ∃ U : Matrix k k' ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        KeylQIT.Channels.ketbra Ψ' = ((1 : Matrix n n ℂ) ⊗ₖ U)ᴴ * KeylQIT.Channels.ketbra Ψ * ((1 : Matrix n n ℂ) ⊗ₖ U) ∧
        ∀ A : Matrix n1 n1 ℂ, T' A = Uᴴ * T A * U := by
    intro k k' _ _ _ _ Ψ T Ψ' T' hΨnorm hTch hρΨ hfaithΨ hΨ'norm hT'ch hρΨ' hfaithΨ'
    classical
    -- Schmidt decompositions of Ψ, Ψ' with eigenvalue lists = diagonal of partial traces.
    -- Columns: for Ψ as n×k, M i a = Ψ(i,a); KeylQIT.Channels.partialTraceLeft(KeylQIT.Channels.ketbra Ψ) = Mᴴ*M (s×s).
    -- Use solution_schmidt on Ψ and Ψ' directly; faithfulness forces all singular values >0 and counts equal r=r'.
    obtain ⟨⟨rΨ, lamΨ, φΨ, ψΨ, hschΨ⟩, huniqΨ⟩ := solution_schmidt Ψ
    obtain ⟨hφΨ, hψΨ, hlamΨpos, hΨexp⟩ := hschΨ
    obtain ⟨⟨rΨ', lamΨ', φΨ', ψΨ', hschΨ'⟩, huniqΨ'⟩ := solution_schmidt Ψ'
    obtain ⟨hφΨ', hψΨ', hlamΨ'pos, hΨ'exp⟩ := hschΨ'
    -- Notation: A := tr_{n1} ρ (entries), U0 from cross inner products.
    -- ∑_b single b b 1 = 1
    have hsingle1 : (∑ b : n1, Matrix.single b b (1:ℂ)) = 1 := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1,-⟩; exact hb h1
      · intro h; simp at h
    -- T unital: ∑_b T(single b b 1) = 1
    have hTsum1 : (∑ b : n1, T (Matrix.single b b (1:ℂ))) = 1 := by
      rw [← map_sum, hsingle1]
      exact hTch.2
    have hT'sum1 : (∑ b : n1, T' (Matrix.single b b (1:ℂ))) = 1 := by
      rw [← map_sum, hsingle1]
      exact hT'ch.2
    -- A entries via Ψ-Schmidt
    have hAform : ∀ i i' : n, (∑ b : n1, ρ (i, b) (i', b)) =
        ∑ j : Fin rΨ, (lamΨ j : ℂ) * φΨ j i * star (φΨ j i') := by
      intro i i'
      have hstep : (∑ b : n1, ρ (i, b) (i', b)) = ∑ a : k, Ψ (i, a) * star (Ψ (i', a)) := by
        have h1 : ∀ b : n1, ρ (i, b) (i', b) =
            ∑ a : k, ∑ a' : k, Ψ (i, a) * star (Ψ (i', a')) * (T (Matrix.single b b (1:ℂ))) a' a := by
          intro b
          have h := congrFun (congrFun hρΨ (i, b)) (i', b)
          rw [idTensorDual_ketbra_apply] at h
          exact h
        rw [Finset.sum_congr rfl (fun b _ => h1 b)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        have hterm : ∀ a' : k, (∑ b : n1, Ψ (i, a) * star (Ψ (i', a')) * (T (Matrix.single b b (1:ℂ))) a' a) =
            Ψ (i, a) * star (Ψ (i', a')) * (∑ b : n1, (T (Matrix.single b b (1:ℂ))) a' a) := by
          intro a'
          rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun a' _ => hterm a')]
        have hTsum : ∀ a' : k, (∑ b : n1, (T (Matrix.single b b (1:ℂ))) a' a) = if a' = a then 1 else 0 := by
          intro a'
          rw [← Matrix.sum_apply, hTsum1]
          by_cases haa : a' = a
          · subst haa; simp
          · rw [if_neg haa, Matrix.one_apply_ne haa]
        rw [Finset.sum_congr rfl (fun a' _ => by rw [hTsum a'] :
          ∀ a' ∈ Finset.univ, Ψ (i, a) * star (Ψ (i', a')) * (∑ b : n1, (T (Matrix.single b b (1:ℂ))) a' a) =
            Ψ (i, a) * star (Ψ (i', a')) * (if a' = a then (1:ℂ) else 0))]
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'
          rw [if_neg ha']
          ring
        · intro hcon; simp at hcon
      rw [hstep]
      -- sesquilinear collapse over a using ψΨ orthonormality (same computation as hρentry)
      have hΨpt : ∀ (i : n) (a : k), Ψ (i, a) = ∑ j, (Real.sqrt (lamΨ j) : ℂ) * (φΨ j i * ψΨ j a) := by
        intro i a
        exact congrFun hΨexp (i, a)
      have hpt : ∀ a : k, Ψ (i, a) * star (Ψ (i', a)) =
          ∑ j : Fin rΨ, ∑ j' : Fin rΨ, (Real.sqrt (lamΨ j) : ℂ) * (Real.sqrt (lamΨ j') : ℂ) *
            (φΨ j i * star (φΨ j' i') * (ψΨ j a * star (ψΨ j' a))) := by
        intro a
        have hs : star (Ψ (i', a)) = ∑ j', (Real.sqrt (lamΨ j') : ℂ) * (star (φΨ j' i') * star (ψΨ j' a)) := by
          rw [hΨpt i' a, star_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
        rw [hΨpt i a, hs, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun a _ => hpt a)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · have hss : (Real.sqrt (lamΨ j) : ℂ) * (Real.sqrt (lamΨ j) : ℂ) = (lamΨ j : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlamΨpos j))]
        have hψjj : (∑ a : k, star (ψΨ j a) * ψΨ j a) = 1 := by
          have h := hψΨ j j
          rw [if_pos rfl] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun a _ => by simp [Pi.star_apply]
        have hfactor : ∀ a : k, (Real.sqrt (lamΨ j) : ℂ) * (Real.sqrt (lamΨ j) : ℂ) *
              (φΨ j i * star (φΨ j i') * (ψΨ j a * star (ψΨ j a))) =
            ((Real.sqrt (lamΨ j) : ℂ) * (Real.sqrt (lamΨ j) : ℂ) * (φΨ j i * star (φΨ j i'))) * (ψΨ j a * star (ψΨ j a)) := fun a => by ring
        rw [Finset.sum_congr rfl (fun a _ => hfactor a), ← Finset.mul_sum]
        have hswap : (∑ a : k, ψΨ j a * star (ψΨ j a)) = 1 := by
          rw [← hψjj]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hswap, hss]
        ring
      · intro j' _ hj'
        have hψjk : (∑ a : k, ψΨ j a * star (ψΨ j' a)) = 0 := by
          have h := hψΨ j' j
          rw [if_neg hj'] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun a _ => by simp [Pi.star_apply, mul_comm]
        have hfactor : ∀ a : k, (Real.sqrt (lamΨ j) : ℂ) * (Real.sqrt (lamΨ j') : ℂ) *
              (φΨ j i * star (φΨ j' i') * (ψΨ j a * star (ψΨ j' a))) =
            ((Real.sqrt (lamΨ j) : ℂ) * (Real.sqrt (lamΨ j') : ℂ) * (φΨ j i * star (φΨ j' i'))) * (ψΨ j a * star (ψΨ j' a)) := fun a => by ring
        rw [Finset.sum_congr rfl (fun a _ => hfactor a), ← Finset.mul_sum, hψjk]
        ring
      · intro hcon; exact absurd (Finset.mem_univ j) hcon
    have hAform' : ∀ i i' : n, (∑ b : n1, ρ (i, b) (i', b)) =
        ∑ j' : Fin rΨ', (lamΨ' j' : ℂ) * φΨ' j' i * star (φΨ' j' i') := by
      intro i i'
      -- identical computation with primed data; proved by same steps with hρΨ', hT'sum1, hΨ'exp
      have hstep : (∑ b : n1, ρ (i, b) (i', b)) = ∑ a' : k', Ψ' (i, a') * star (Ψ' (i', a')) := by
        have h1 : ∀ b : n1, ρ (i, b) (i', b) =
            ∑ a : k', ∑ a'' : k', Ψ' (i, a) * star (Ψ' (i', a'')) * (T' (Matrix.single b b (1:ℂ))) a'' a := by
          intro b
          have h := congrFun (congrFun hρΨ' (i, b)) (i', b)
          rw [idTensorDual_ketbra_apply] at h
          exact h
        rw [Finset.sum_congr rfl (fun b _ => h1 b)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        have hterm : ∀ a'' : k', (∑ b : n1, Ψ' (i, a) * star (Ψ' (i', a'')) * (T' (Matrix.single b b (1:ℂ))) a'' a) =
            Ψ' (i, a) * star (Ψ' (i', a'')) * (∑ b : n1, (T' (Matrix.single b b (1:ℂ))) a'' a) := by
          intro a''
          rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun a'' _ => hterm a'')]
        have hTsum : ∀ a'' : k', (∑ b : n1, (T' (Matrix.single b b (1:ℂ))) a'' a) = if a'' = a then 1 else 0 := by
          intro a''
          rw [← Matrix.sum_apply, hT'sum1]
          by_cases haa : a'' = a
          · subst haa; simp
          · rw [if_neg haa, Matrix.one_apply_ne haa]
        rw [Finset.sum_congr rfl (fun a'' _ => by rw [hTsum a''] :
          ∀ a'' ∈ Finset.univ, Ψ' (i, a) * star (Ψ' (i', a'')) * (∑ b : n1, (T' (Matrix.single b b (1:ℂ))) a'' a) =
            Ψ' (i, a) * star (Ψ' (i', a'')) * (if a'' = a then (1:ℂ) else 0))]
        rw [Finset.sum_eq_single a]
        · simp
        · intro a'' _ ha''
          rw [if_neg ha'']
          ring
        · intro hcon; simp at hcon
      rw [hstep]
      have hΨpt : ∀ (i : n) (a : k'), Ψ' (i, a) = ∑ j, (Real.sqrt (lamΨ' j) : ℂ) * (φΨ' j i * ψΨ' j a) := by
        intro i a
        exact congrFun hΨ'exp (i, a)
      have hpt : ∀ a : k', Ψ' (i, a) * star (Ψ' (i', a)) =
          ∑ j : Fin rΨ', ∑ j' : Fin rΨ', (Real.sqrt (lamΨ' j) : ℂ) * (Real.sqrt (lamΨ' j') : ℂ) *
            (φΨ' j i * star (φΨ' j' i') * (ψΨ' j a * star (ψΨ' j' a))) := by
        intro a
        have hs : star (Ψ' (i', a)) = ∑ j', (Real.sqrt (lamΨ' j') : ℂ) * (star (φΨ' j' i') * star (ψΨ' j' a)) := by
          rw [hΨpt i' a, star_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
        rw [hΨpt i a, hs, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun a _ => hpt a)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · have hss : (Real.sqrt (lamΨ' j) : ℂ) * (Real.sqrt (lamΨ' j) : ℂ) = (lamΨ' j : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlamΨ'pos j))]
        have hψjj : (∑ a : k', star (ψΨ' j a) * ψΨ' j a) = 1 := by
          have h := hψΨ' j j
          rw [if_pos rfl] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun a _ => by simp [Pi.star_apply]
        have hfactor : ∀ a : k', (Real.sqrt (lamΨ' j) : ℂ) * (Real.sqrt (lamΨ' j) : ℂ) *
              (φΨ' j i * star (φΨ' j i') * (ψΨ' j a * star (ψΨ' j a))) =
            ((Real.sqrt (lamΨ' j) : ℂ) * (Real.sqrt (lamΨ' j) : ℂ) * (φΨ' j i * star (φΨ' j i'))) * (ψΨ' j a * star (ψΨ' j a)) := fun a => by ring
        rw [Finset.sum_congr rfl (fun a _ => hfactor a), ← Finset.mul_sum]
        have hswap : (∑ a : k', ψΨ' j a * star (ψΨ' j a)) = 1 := by
          rw [← hψjj]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hswap, hss]
        ring
      · intro j' _ hj'
        have hψjk : (∑ a : k', ψΨ' j a * star (ψΨ' j' a)) = 0 := by
          have h := hψΨ' j' j
          rw [if_neg hj'] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun a _ => by simp [Pi.star_apply, mul_comm]
        have hfactor : ∀ a : k', (Real.sqrt (lamΨ' j) : ℂ) * (Real.sqrt (lamΨ' j') : ℂ) *
              (φΨ' j i * star (φΨ' j' i') * (ψΨ' j a * star (ψΨ' j' a))) =
            ((Real.sqrt (lamΨ' j) : ℂ) * (Real.sqrt (lamΨ' j') : ℂ) * (φΨ' j i * star (φΨ' j' i'))) * (ψΨ' j a * star (ψΨ' j' a)) := fun a => by ring
        rw [Finset.sum_congr rfl (fun a _ => hfactor a), ← Finset.mul_sum, hψjk]
        ring
      · intro hcon; exact absurd (Finset.mem_univ j) hcon
    -- A matrix and its properties.
    set Amat : Matrix n n ℂ := fun i i' => ∑ b : n1, ρ (i, b) (i', b) with hAdef
    have hAeig : ∀ j i, (Amat *ᵥ φΨ j) i = (lamΨ j:ℂ) * φΨ j i := by
      intro j i
      simp only [Matrix.mulVec, dotProduct]
      have h1 : ∀ i' : n, Amat i i' * φΨ j i' =
          ∑ j', (lamΨ j':ℂ) * φΨ j' i * (star (φΨ j' i') * φΨ j i') := by
        intro i'
        have h2 : Amat i i' = ∑ j', (lamΨ j':ℂ) * φΨ j' i * star (φΨ j' i') := hAform i i'
        rw [h2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j' _ => by ring
      rw [Finset.sum_congr rfl (fun i' _ => h1 i')]
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · rw [← Finset.mul_sum]
        have hdot : (∑ i' : n, star (φΨ j i') * φΨ j i') = 1 := by
          have h := hφΨ j j
          rw [if_pos rfl] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i' _ => by simp [Pi.star_apply]
        rw [hdot]
        ring
      · intro j' _ hj'
        rw [← Finset.mul_sum]
        have hdot : (∑ i' : n, star (φΨ j' i') * φΨ j i') = 0 := by
          have h := hφΨ j' j
          rw [if_neg hj'] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i' _ => by simp [Pi.star_apply]
        rw [hdot]
        ring
      · intro hcon; exact absurd (Finset.mem_univ j) hcon
    have hAeig' : ∀ j' i, (Amat *ᵥ φΨ' j') i = (lamΨ' j':ℂ) * φΨ' j' i := by
      intro j' i
      simp only [Matrix.mulVec, dotProduct]
      have h1 : ∀ i' : n, Amat i i' * φΨ' j' i' =
          ∑ j'', (lamΨ' j'':ℂ) * φΨ' j'' i * (star (φΨ' j'' i') * φΨ' j' i') := by
        intro i'
        have h2 : Amat i i' = ∑ j'', (lamΨ' j'':ℂ) * φΨ' j'' i * star (φΨ' j'' i') := hAform' i i'
        rw [h2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j'' _ => by ring
      rw [Finset.sum_congr rfl (fun i' _ => h1 i')]
      rw [Finset.sum_comm, Finset.sum_eq_single j']
      · rw [← Finset.mul_sum]
        have hdot : (∑ i' : n, star (φΨ' j' i') * φΨ' j' i') = 1 := by
          have h := hφΨ' j' j'
          rw [if_pos rfl] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i' _ => by simp [Pi.star_apply]
        rw [hdot]
        ring
      · intro j'' _ hj''
        rw [← Finset.mul_sum]
        have hdot : (∑ i' : n, star (φΨ' j'' i') * φΨ' j' i') = 0 := by
          have h := hφΨ' j'' j'
          rw [if_neg hj''] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i' _ => by simp [Pi.star_apply]
        rw [hdot]
        ring
      · intro hcon; exact absurd (Finset.mem_univ j') hcon
    have hAherm : Amatᴴ = Amat := by
      ext i i'
      simp only [Matrix.conjTranspose_apply]
      have h1 : star (Amat i' i) = ∑ j : Fin rΨ, (lamΨ j:ℂ) * φΨ j i * star (φΨ j i') := by
        have h2 : Amat i' i = ∑ j : Fin rΨ, (lamΨ j:ℂ) * φΨ j i' * star (φΨ j i) := hAform i' i
        rw [h2, star_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlam : star ((lamΨ j:ℂ)) = (lamΨ j:ℂ) := by simp
        simp only [star_mul, hlam, star_star]
        ring
      rw [h1]
      exact (hAform i i').symm
    -- dot conjugate symmetry helper
    have hdotstar : ∀ x y : n → ℂ, star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
      intro x y
      unfold dotProduct
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [Pi.star_apply, star_mul, mul_comm]
    -- cross eigenvalue vanishing
    have hcross : ∀ j j', lamΨ j ≠ lamΨ' j' → star (φΨ j) ⬝ᵥ φΨ' j' = 0 := by
      intro j j' hne
      have hsymm : star (φΨ j) ⬝ᵥ (Amat *ᵥ φΨ' j') = star (Amat *ᵥ φΨ j) ⬝ᵥ φΨ' j' := by
        rw [show star (φΨ j) ⬝ᵥ (Amat *ᵥ φΨ' j') = star (Amatᴴ *ᵥ φΨ j) ⬝ᵥ φΨ' j' from
          adjoint_dot Amat (φΨ' j') (φΨ j), hAherm]
      have hAeigVec : ∀ (v : Fin rΨ → n → ℂ) (l : Fin rΨ → ℝ), (∀ j i, (Amat *ᵥ v j) i = (l j:ℂ) * v j i) → ∀ j, Amat *ᵥ v j = (l j:ℂ) • v j := by
        intro v l hv j
        funext i
        rw [hv j i]
        simp [Pi.smul_apply, smul_eq_mul]
      have e2 : star (φΨ j) ⬝ᵥ (Amat *ᵥ φΨ' j') = (lamΨ' j':ℂ) * (star (φΨ j) ⬝ᵥ φΨ' j') := by
        have hv : Amat *ᵥ φΨ' j' = (lamΨ' j':ℂ) • φΨ' j' := by
          funext i
          rw [hAeig' j' i]
          simp [Pi.smul_apply, smul_eq_mul]
        rw [hv, dot_smul_right]
      have e1 : star (Amat *ᵥ φΨ j) ⬝ᵥ φΨ' j' = (lamΨ j:ℂ) * (star (φΨ j) ⬝ᵥ φΨ' j') := by
        have hv : Amat *ᵥ φΨ j = (lamΨ j:ℂ) • φΨ j := by
          funext i
          rw [hAeig j i]
          simp [Pi.smul_apply, smul_eq_mul]
        rw [hv]
        have hlamreal : star ((lamΨ j:ℂ)) = (lamΨ j:ℂ) := by simp
        have hsmul : star ((lamΨ j:ℂ) • φΨ j) = (lamΨ j:ℂ) • star (φΨ j) := by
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
      have hcast : (lamΨ j:ℂ) ≠ (lamΨ' j':ℂ) := by
        intro h
        exact hne (by exact_mod_cast h)
      have hdiff : ((lamΨ' j':ℂ) - (lamΨ j:ℂ)) * (star (φΨ j) ⬝ᵥ φΨ' j') = 0 := by
        linear_combination -e2
      have hne2 : ((lamΨ' j':ℂ) - (lamΨ j:ℂ)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hcast)
      exact (mul_eq_zero.mp hdiff).resolve_left hne2
    -- Completeness of φΨ in λ'-eigenspaces and vice versa (probe39 pattern).
    have hcomplete : ∀ {r1 : ℕ} (lam1 : Fin r1 → ℝ) (φ1 : Fin r1 → n → ℂ)
        (hφ1 : ∀ a b, star (φ1 a) ⬝ᵥ φ1 b = if a = b then 1 else 0)
        (hA1 : ∀ i i', Amat i i' = ∑ j, (lam1 j:ℂ) * φ1 j i * star (φ1 j i'))
        (hAeig1 : ∀ j i, (Amat *ᵥ φ1 j) i = (lam1 j:ℂ) * φ1 j i)
        (v : ℝ) (hv : 0 < v) (w : n → ℂ) (hw : ∀ i, (Amat *ᵥ w) i = (v:ℂ) * w i)
        (hc : ∀ j, lam1 j ≠ v → star (φ1 j) ⬝ᵥ w = 0) (i : n),
        w i = ∑ j : Fin r1, (if lam1 j = v then star (φ1 j) ⬝ᵥ w else 0) * φ1 j i := by
      intro r1 lam1 φ1 hφ1 hA1 hAeig1 v hv w hw hc i
      classical
      set u : n → ℂ := fun i => ∑ j : Fin r1, (if lam1 j = v then star (φ1 j) ⬝ᵥ w else 0) * φ1 j i with hudef
      have hdot_sub : ∀ j, star (φ1 j) ⬝ᵥ (w - u) = star (φ1 j) ⬝ᵥ w - star (φ1 j) ⬝ᵥ u := by
        intro j
        unfold dotProduct
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i' _ => by simp [Pi.sub_apply, mul_sub]
      have hdot_u : ∀ j, star (φ1 j) ⬝ᵥ u = if lam1 j = v then star (φ1 j) ⬝ᵥ w else 0 := by
        intro j
        have hterm : ∀ i' : n, star (φ1 j) i' * u i' =
            ∑ j' : Fin r1, (if lam1 j' = v then star (φ1 j') ⬝ᵥ w else 0) * (star (φ1 j) i' * φ1 j' i') := by
          intro i'
          show star (φ1 j) i' * (∑ j' : Fin r1, (if lam1 j' = v then star (φ1 j') ⬝ᵥ w else 0) * φ1 j' i') = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j' _ => by ring
        unfold dotProduct
        rw [Finset.sum_congr rfl (fun i' _ => hterm i')]
        rw [Finset.sum_comm, Finset.sum_eq_single j]
        · rw [← Finset.mul_sum]
          have hdot : (∑ i' : n, star (φ1 j) i' * φ1 j i') = 1 := by
            have h := hφ1 j j
            rw [if_pos rfl] at h
            unfold dotProduct at h
            rw [← h]
          rw [hdot]
          by_cases hj : lam1 j = v
          · rw [if_pos hj, if_pos hj, mul_one]
            rfl
          · rw [if_neg hj, if_neg hj]; simp
        · intro j' _ hj'
          rw [← Finset.mul_sum]
          have hdot : (∑ i' : n, star (φ1 j) i' * φ1 j' i') = 0 := by
            have h := hφ1 j j'
            rw [if_neg (fun h => hj' h.symm)] at h
            unfold dotProduct at h
            rw [← h]
          rw [hdot]
          ring
        · intro hcon; exact absurd (Finset.mem_univ j) hcon
      have horth : ∀ j, star (φ1 j) ⬝ᵥ (w - u) = 0 := by
        intro j
        rw [hdot_sub, hdot_u]
        by_cases hj : lam1 j = v
        · rw [if_pos hj, sub_self]
        · rw [if_neg hj, hc j hj, sub_self]
      have hA0 : ∀ i, (Amat *ᵥ (w - u)) i = 0 := by
        intro i
        simp only [Matrix.mulVec, dotProduct]
        have h1 : ∀ i' : n, Amat i i' * (w - u) i' =
            ∑ j', (lam1 j':ℂ) * φ1 j' i * (star (φ1 j' i') * (w - u) i') := by
          intro i'
          rw [hA1 i i', Finset.sum_mul]
          exact Finset.sum_congr rfl fun j' _ => by ring
        rw [Finset.sum_congr rfl (fun i' _ => h1 i')]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j' _
        rw [← Finset.mul_sum]
        have hdot : (∑ i' : n, star (φ1 j' i') * (w - u) i') = 0 := by
          have h := horth j'
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i' _ => by simp [Pi.star_apply]
        rw [hdot]
        ring
      have hAu : ∀ i, (Amat *ᵥ u) i = (v:ℂ) * u i := by
        intro i
        simp only [Matrix.mulVec, dotProduct]
        have hterm : ∀ i' : n, Amat i i' * u i' =
            ∑ j : Fin r1, (if lam1 j = v then star (φ1 j) ⬝ᵥ w else 0) * (Amat i i' * φ1 j i') := by
          intro i'
          show Amat i i' * (∑ j : Fin r1, (if lam1 j = v then star (φ1 j) ⬝ᵥ w else 0) * φ1 j i') = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl (fun i' _ => hterm i')]
        rw [Finset.sum_comm]
        show _ = (v:ℂ) * (∑ j : Fin r1, (if lam1 j = v then star (φ1 j) ⬝ᵥ w else 0) * φ1 j i)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdot : (∑ i' : n, Amat i i' * φ1 j i') = (lam1 j:ℂ) * φ1 j i := by
          have h := hAeig1 j i
          simpa [Matrix.mulVec, dotProduct] using h
        by_cases hj : lam1 j = v
        · rw [if_pos hj]
          calc (∑ i' : n, (star (φ1 j) ⬝ᵥ w) * (Amat i i' * φ1 j i')) =
                (star (φ1 j) ⬝ᵥ w) * (∑ i' : n, Amat i i' * φ1 j i') := by rw [Finset.mul_sum]
            _ = (v:ℂ) * ((star (φ1 j) ⬝ᵥ w) * φ1 j i) := by
                  rw [hdot, hj]
                  ring
        · rw [if_neg hj]
          simp [hdot]
      have hAwu : ∀ i, (Amat *ᵥ (w - u)) i = (v:ℂ) * (w - u) i := by
        intro i
        have h1 : (Amat *ᵥ (w - u)) i = (Amat *ᵥ w) i - (Amat *ᵥ u) i := by
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub]
          rw [Finset.sum_sub_distrib]
        rw [h1, hw i, hAu i]
        simp [Pi.sub_apply, mul_sub]
      have hvne : (v:ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact hv.ne'
      have hwi : (v:ℂ) * (w - u) i = 0 := by
        rw [← hAwu i, hA0 i]
      have hzero : (w - u) i = 0 := (mul_eq_zero.mp hwi).resolve_left hvne
      have hsub : w i - u i = 0 := hzero
      have hui : u i = ∑ j : Fin r1, (if lam1 j = v then star (φ1 j) ⬝ᵥ w else 0) * φ1 j i := rfl
      rw [hui] at hsub
      exact sub_eq_zero.mp hsub
    -- expansions both ways
    have hexp' : ∀ (j' : Fin rΨ') (i : n), φΨ' j' i =
        ∑ j : Fin rΨ, (if lamΨ j = lamΨ' j' then star (φΨ j) ⬝ᵥ φΨ' j' else 0) * φΨ j i := by
      intro j' i
      exact hcomplete lamΨ φΨ hφΨ hAform hAeig (lamΨ' j') (hlamΨ'pos j') (φΨ' j') (hAeig' j') (fun j hj => hcross j j' hj) i
    have hexp : ∀ (j : Fin rΨ) (i : n), φΨ j i =
        ∑ j' : Fin rΨ', (if lamΨ' j' = lamΨ j then star (φΨ' j') ⬝ᵥ φΨ j else 0) * φΨ' j' i := by
      intro j i
      refine hcomplete lamΨ' φΨ' hφΨ' hAform' hAeig' (lamΨ j) (hlamΨpos j) (φΨ j) (hAeig j) (fun j' hj' => ?_) i
      have hne : lamΨ j ≠ lamΨ' j' := fun h => hj' h.symm
      have hc0 : star (φΨ j) ⬝ᵥ φΨ' j' = 0 := hcross j j' hne
      have h1 := hdotstar (φΨ j) (φΨ' j')
      rw [hc0] at h1
      simpa using h1.symm
    -- P-formulas: KeylQIT.Channels.partialTraceLeft(KeylQIT.Channels.ketbra Ψ) entries in Schmidt terms.
    have hPform : ∀ a b : k,
        KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ) a b =
          ∑ j : Fin rΨ, (lamΨ j:ℂ) * ψΨ j a * star (ψΨ j b) := by
      intro a b
      rw [partialTraceLeft_ketbra_apply]
      have hΨpt : ∀ (i : n) (a : k), Ψ (i, a) = ∑ j, (Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a) := by
        intro i a
        exact congrFun hΨexp (i, a)
      have hpt : ∀ i : n, Ψ (i, a) * star (Ψ (i, b)) =
          ∑ j : Fin rΨ, ∑ j' : Fin rΨ, (Real.sqrt (lamΨ j):ℂ) * (Real.sqrt (lamΨ j'):ℂ) *
            (ψΨ j a * star (ψΨ j' b) * (φΨ j i * star (φΨ j' i))) := by
        intro i
        have hs : star (Ψ (i, b)) = ∑ j', (Real.sqrt (lamΨ j'):ℂ) * (star (φΨ j' i) * star (ψΨ j' b)) := by
          rw [hΨpt i b, star_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
        rw [hΨpt i a, hs, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun i _ => hpt i)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · have hss : (Real.sqrt (lamΨ j):ℂ) * (Real.sqrt (lamΨ j):ℂ) = (lamΨ j:ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlamΨpos j))]
        have hφjj : (∑ i : n, star (φΨ j i) * φΨ j i) = 1 := by
          have h := hφΨ j j
          rw [if_pos rfl] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i _ => by simp [Pi.star_apply]
        have hfactor : ∀ i : n, (Real.sqrt (lamΨ j):ℂ) * (Real.sqrt (lamΨ j):ℂ) *
              (ψΨ j a * star (ψΨ j b) * (φΨ j i * star (φΨ j i))) =
            ((Real.sqrt (lamΨ j):ℂ) * (Real.sqrt (lamΨ j):ℂ) * (ψΨ j a * star (ψΨ j b))) * (φΨ j i * star (φΨ j i)) := fun i => by ring
        rw [Finset.sum_congr rfl (fun i _ => hfactor i), ← Finset.mul_sum]
        have hswap : (∑ i : n, φΨ j i * star (φΨ j i)) = 1 := by
          rw [← hφjj]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hswap, hss]
        ring
      · intro j' _ hj'
        have hφjk : (∑ i : n, φΨ j i * star (φΨ j' i)) = 0 := by
          have h := hφΨ j' j
          rw [if_neg hj'] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i _ => by simp [Pi.star_apply, mul_comm]
        have hfactor : ∀ i : n, (Real.sqrt (lamΨ j):ℂ) * (Real.sqrt (lamΨ j'):ℂ) *
              (ψΨ j a * star (ψΨ j' b) * (φΨ j i * star (φΨ j' i))) =
            ((Real.sqrt (lamΨ j):ℂ) * (Real.sqrt (lamΨ j'):ℂ) * (ψΨ j a * star (ψΨ j' b))) * (φΨ j i * star (φΨ j' i)) := fun i => by ring
        rw [Finset.sum_congr rfl (fun i _ => hfactor i), ← Finset.mul_sum, hφjk]
        ring
      · intro hcon; exact absurd (Finset.mem_univ j) hcon
    have hPform' : ∀ a b : k',
        KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ') a b =
          ∑ j : Fin rΨ', (lamΨ' j:ℂ) * ψΨ' j a * star (ψΨ' j b) := by
      intro a b
      rw [partialTraceLeft_ketbra_apply]
      have hΨpt : ∀ (i : n) (a : k'), Ψ' (i, a) = ∑ j, (Real.sqrt (lamΨ' j):ℂ) * (φΨ' j i * ψΨ' j a) := by
        intro i a
        exact congrFun hΨ'exp (i, a)
      have hpt : ∀ i : n, Ψ' (i, a) * star (Ψ' (i, b)) =
          ∑ j : Fin rΨ', ∑ j' : Fin rΨ', (Real.sqrt (lamΨ' j):ℂ) * (Real.sqrt (lamΨ' j'):ℂ) *
            (ψΨ' j a * star (ψΨ' j' b) * (φΨ' j i * star (φΨ' j' i))) := by
        intro i
        have hs : star (Ψ' (i, b)) = ∑ j', (Real.sqrt (lamΨ' j'):ℂ) * (star (φΨ' j' i) * star (ψΨ' j' b)) := by
          rw [hΨpt i b, star_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
        rw [hΨpt i a, hs, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun i _ => hpt i)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · have hss : (Real.sqrt (lamΨ' j):ℂ) * (Real.sqrt (lamΨ' j):ℂ) = (lamΨ' j:ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hlamΨ'pos j))]
        have hφjj : (∑ i : n, star (φΨ' j i) * φΨ' j i) = 1 := by
          have h := hφΨ' j j
          rw [if_pos rfl] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i _ => by simp [Pi.star_apply]
        have hfactor : ∀ i : n, (Real.sqrt (lamΨ' j):ℂ) * (Real.sqrt (lamΨ' j):ℂ) *
              (ψΨ' j a * star (ψΨ' j b) * (φΨ' j i * star (φΨ' j i))) =
            ((Real.sqrt (lamΨ' j):ℂ) * (Real.sqrt (lamΨ' j):ℂ) * (ψΨ' j a * star (ψΨ' j b))) * (φΨ' j i * star (φΨ' j i)) := fun i => by ring
        rw [Finset.sum_congr rfl (fun i _ => hfactor i), ← Finset.mul_sum]
        have hswap : (∑ i : n, φΨ' j i * star (φΨ' j i)) = 1 := by
          rw [← hφjj]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hswap, hss]
        ring
      · intro j' _ hj'
        have hφjk : (∑ i : n, φΨ' j i * star (φΨ' j' i)) = 0 := by
          have h := hφΨ' j' j
          rw [if_neg hj'] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i _ => by simp [Pi.star_apply, mul_comm]
        have hfactor : ∀ i : n, (Real.sqrt (lamΨ' j):ℂ) * (Real.sqrt (lamΨ' j'):ℂ) *
              (ψΨ' j a * star (ψΨ' j' b) * (φΨ' j i * star (φΨ' j' i))) =
            ((Real.sqrt (lamΨ' j):ℂ) * (Real.sqrt (lamΨ' j'):ℂ) * (ψΨ' j a * star (ψΨ' j' b))) * (φΨ' j i * star (φΨ' j' i)) := fun i => by ring
        rw [Finset.sum_congr rfl (fun i _ => hfactor i), ← Finset.mul_sum, hφjk]
        ring
      · intro hcon; exact absurd (Finset.mem_univ j) hcon
    -- ψ completeness from faithfulness: expansion of arbitrary vectors, δ-form.
    have hψcomplete : ∀ (w : k → ℂ) (a : k), w a =
        ∑ j : Fin rΨ, (star (ψΨ j) ⬝ᵥ w) * ψΨ j a := by
      intro w a
      -- w' := w - ∑... is orthogonal to all ψΨ j, hence P *ᵥ w' = 0, hence w' = 0.
      set u : k → ℂ := fun a => ∑ j : Fin rΨ, (star (ψΨ j) ⬝ᵥ w) * ψΨ j a with hudef
      have hdot_u : ∀ j, star (ψΨ j) ⬝ᵥ u = star (ψΨ j) ⬝ᵥ w := by
        intro j
        have hterm : ∀ a' : k, star (ψΨ j) a' * u a' =
            ∑ j' : Fin rΨ, (star (ψΨ j') ⬝ᵥ w) * (star (ψΨ j) a' * ψΨ j' a') := by
          intro a'
          show star (ψΨ j) a' * (∑ j' : Fin rΨ, (star (ψΨ j') ⬝ᵥ w) * ψΨ j' a') = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j' _ => by ring
        unfold dotProduct
        rw [Finset.sum_congr rfl (fun a' _ => hterm a')]
        rw [Finset.sum_comm, Finset.sum_eq_single j]
        · rw [← Finset.mul_sum]
          have hdot : (∑ a' : k, star (ψΨ j) a' * ψΨ j a') = 1 := by
            have h := hψΨ j j
            rw [if_pos rfl] at h
            unfold dotProduct at h
            rw [← h]
          rw [hdot, mul_one]
          rfl
        · intro j' _ hj'
          rw [← Finset.mul_sum]
          have hdot : (∑ a' : k, star (ψΨ j) a' * ψΨ j' a') = 0 := by
            have h := hψΨ j j'
            rw [if_neg (fun h => hj' h.symm)] at h
            unfold dotProduct at h
            rw [← h]
          rw [hdot]
          ring
        · intro hcon; exact absurd (Finset.mem_univ j) hcon
      have horth : ∀ j, star (ψΨ j) ⬝ᵥ (w - u) = 0 := by
        intro j
        have h1 : star (ψΨ j) ⬝ᵥ (w - u) = star (ψΨ j) ⬝ᵥ w - star (ψΨ j) ⬝ᵥ u := by
          unfold dotProduct
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a' _ => by simp [Pi.sub_apply, mul_sub]
        rw [h1, hdot_u j, sub_self]
      have hPw : KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ) *ᵥ (w - u) = 0 := by
        funext a
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have h1 : ∀ b : k, KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ) a b * (w - u) b =
            ∑ j : Fin rΨ, (lamΨ j:ℂ) * ψΨ j a * (star (ψΨ j b) * (w - u) b) := by
          intro b
          rw [hPform a b, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl (fun b _ => h1 b)]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j _
        rw [← Finset.mul_sum]
        have hdot : (∑ b : k, star (ψΨ j b) * (w - u) b) = 0 := by
          have h := horth j
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun b _ => by simp [Pi.star_apply]
        rw [hdot]
        ring
      have hw0 : w - u = 0 := hfaithΨ (w - u) hPw
      have hsub : w a - u a = 0 := by
        have h := congrFun hw0 a
        simpa using h
      have hua : u a = ∑ j : Fin rΨ, (star (ψΨ j) ⬝ᵥ w) * ψΨ j a := rfl
      rw [hua] at hsub
      exact sub_eq_zero.mp hsub
    have hψ'delta : ∀ a a' : k, (∑ j : Fin rΨ, ψΨ j a' * star (ψΨ j a)) = if a' = a then 1 else 0 := by
      intro a a'
      have h1 := hψcomplete (Pi.single a (1:ℂ)) a'
      have hdot : ∀ j : Fin rΨ, star (ψΨ j) ⬝ᵥ Pi.single a (1:ℂ) = star (ψΨ j a) := by
        intro j
        unfold dotProduct
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h; simp at h
      rw [Finset.sum_congr rfl (fun j _ => by rw [hdot j] :
        ∀ j ∈ Finset.univ, (star (ψΨ j) ⬝ᵥ Pi.single a (1:ℂ)) * ψΨ j a' = star (ψΨ j a) * ψΨ j a')] at h1
      have h2 : (∑ j : Fin rΨ, star (ψΨ j a) * ψΨ j a') = (∑ j : Fin rΨ, ψΨ j a' * star (ψΨ j a)) := by
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [← h2, ← h1]
      by_cases haa : a' = a
      · subst haa
        simp
      · rw [if_neg haa]
        simp [Pi.single_apply, Ne.symm haa]
    have hψcomplete' : ∀ (w : k' → ℂ) (a : k'), w a =
        ∑ j : Fin rΨ', (star (ψΨ' j) ⬝ᵥ w) * ψΨ' j a := by
      intro w a
      set u : k' → ℂ := fun a => ∑ j : Fin rΨ', (star (ψΨ' j) ⬝ᵥ w) * ψΨ' j a with hudef
      have hdot_u : ∀ j, star (ψΨ' j) ⬝ᵥ u = star (ψΨ' j) ⬝ᵥ w := by
        intro j
        have hterm : ∀ a' : k', star (ψΨ' j) a' * u a' =
            ∑ j' : Fin rΨ', (star (ψΨ' j') ⬝ᵥ w) * (star (ψΨ' j) a' * ψΨ' j' a') := by
          intro a'
          show star (ψΨ' j) a' * (∑ j' : Fin rΨ', (star (ψΨ' j') ⬝ᵥ w) * ψΨ' j' a') = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j' _ => by ring
        unfold dotProduct
        rw [Finset.sum_congr rfl (fun a' _ => hterm a')]
        rw [Finset.sum_comm, Finset.sum_eq_single j]
        · rw [← Finset.mul_sum]
          have hdot : (∑ a' : k', star (ψΨ' j) a' * ψΨ' j a') = 1 := by
            have h := hψΨ' j j
            rw [if_pos rfl] at h
            unfold dotProduct at h
            rw [← h]
          rw [hdot, mul_one]
          rfl
        · intro j' _ hj'
          rw [← Finset.mul_sum]
          have hdot : (∑ a' : k', star (ψΨ' j) a' * ψΨ' j' a') = 0 := by
            have h := hψΨ' j j'
            rw [if_neg (fun h => hj' h.symm)] at h
            unfold dotProduct at h
            rw [← h]
          rw [hdot]
          ring
        · intro hcon; exact absurd (Finset.mem_univ j) hcon
      have horth : ∀ j, star (ψΨ' j) ⬝ᵥ (w - u) = 0 := by
        intro j
        have h1 : star (ψΨ' j) ⬝ᵥ (w - u) = star (ψΨ' j) ⬝ᵥ w - star (ψΨ' j) ⬝ᵥ u := by
          unfold dotProduct
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a' _ => by simp [Pi.sub_apply, mul_sub]
        rw [h1, hdot_u j, sub_self]
      have hPw : KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ') *ᵥ (w - u) = 0 := by
        funext a
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have h1 : ∀ b : k', KeylQIT.Channels.partialTraceLeft (KeylQIT.Channels.ketbra Ψ') a b * (w - u) b =
            ∑ j : Fin rΨ', (lamΨ' j:ℂ) * ψΨ' j a * (star (ψΨ' j b) * (w - u) b) := by
          intro b
          rw [hPform' a b, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl (fun b _ => h1 b)]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j _
        have hdot : (∑ b : k', star (ψΨ' j b) * (w - u) b) = 0 := by
          have h := horth j
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun b _ => by simp [Pi.star_apply]
        have hfactor : (∑ b : k', (lamΨ' j:ℂ) * ψΨ' j a * (star (ψΨ' j b) * (w - u) b)) =
            ((lamΨ' j:ℂ) * ψΨ' j a) * (∑ b : k', star (ψΨ' j b) * (w - u) b) := by
          rw [Finset.mul_sum]
        rw [hfactor, hdot]
        ring
      have hw0 : w - u = 0 := hfaithΨ' (w - u) hPw
      have hsub : w a - u a = 0 := by
        have h := congrFun hw0 a
        simpa using h
      have hua : u a = ∑ j : Fin rΨ', (star (ψΨ' j) ⬝ᵥ w) * ψΨ' j a := rfl
      rw [hua] at hsub
      exact sub_eq_zero.mp hsub
    have hψ'delta' : ∀ a a' : k', (∑ j : Fin rΨ', ψΨ' j a' * star (ψΨ' j a)) = if a' = a then 1 else 0 := by
      intro a a'
      have h1 := hψcomplete' (Pi.single a (1:ℂ)) a'
      have hdot : ∀ j : Fin rΨ', star (ψΨ' j) ⬝ᵥ Pi.single a (1:ℂ) = star (ψΨ' j a) := by
        intro j
        unfold dotProduct
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h; simp at h
      rw [Finset.sum_congr rfl (fun j _ => by rw [hdot j] :
        ∀ j ∈ Finset.univ, (star (ψΨ' j) ⬝ᵥ Pi.single a (1:ℂ)) * ψΨ' j a' = star (ψΨ' j a) * ψΨ' j a')] at h1
      have h2 : (∑ j : Fin rΨ', star (ψΨ' j a) * ψΨ' j a') = (∑ j : Fin rΨ', ψΨ' j a' * star (ψΨ' j a)) := by
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [← h2, ← h1]
      by_cases haa : a' = a
      · subst haa
        simp
      · rw [if_neg haa]
        simp [Pi.single_apply, Ne.symm haa]
    -- c_{jj'} := star (φΨ' j') ⬝ᵥ φΨ j ; orthogonality identities.
    set cc : Fin rΨ → Fin rΨ' → ℂ := fun j j' => star (φΨ' j') ⬝ᵥ φΨ j with hccdef
    have hcc0 : ∀ j j', lamΨ j ≠ lamΨ' j' → cc j j' = 0 := by
      intro j j' hne
      have h1 := hcross j j' hne
      have h2 := hdotstar (φΨ j) (φΨ' j')
      rw [h1] at h2
      have h3 : star (star (φΨ j) ⬝ᵥ φΨ' j') = 0 := by rw [h1]; simp
      have hccdef' : cc j j' = star (φΨ' j') ⬝ᵥ φΨ j := rfl
      rw [hccdef']
      have hstar : star (star (φΨ' j') ⬝ᵥ φΨ j) = star (φΨ j) ⬝ᵥ φΨ' j' := hdotstar (φΨ' j') (φΨ j)
      rw [h1] at hstar
      have hinj : star (star (φΨ' j') ⬝ᵥ φΨ j) = star (0:ℂ) := by rw [hstar]; simp
      exact star_injective hinj
    have hccstar : ∀ j j', star (cc j j') = star (φΨ j) ⬝ᵥ φΨ' j' := by
      intro j j'
      show star (star (φΨ' j') ⬝ᵥ φΨ j) = _
      exact hdotstar (φΨ' j') (φΨ j)
    have hccOrth1 : ∀ j'₁ j'₂ : Fin rΨ',
        (∑ j : Fin rΨ, cc j j'₁ * (if lamΨ j = lamΨ' j'₂ then star (φΨ j) ⬝ᵥ φΨ' j'₂ else 0)) =
          if j'₁ = j'₂ then 1 else 0 := by
      intro j'₁ j'₂
      have h1 : star (φΨ' j'₁) ⬝ᵥ φΨ' j'₂ =
          ∑ j : Fin rΨ, cc j j'₁ * (if lamΨ j = lamΨ' j'₂ then star (φΨ j) ⬝ᵥ φΨ' j'₂ else 0) := by
        have hexp1 : φΨ' j'₁ = ∑ j : Fin rΨ, (if lamΨ j = lamΨ' j'₁ then star (φΨ j) ⬝ᵥ φΨ' j'₁ else 0) • φΨ j := by
          funext i
          rw [hexp' j'₁ i, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
        conv_lhs => rw [hexp1]
        -- star(∑ coeff • φ) ⬝ᵥ φ'₂ = ∑ star(coeff) * (starφ ⬝ φ'₂) via star_sum_smul-style computation
        have hstar1 : star (∑ j : Fin rΨ, (if lamΨ j = lamΨ' j'₁ then star (φΨ j) ⬝ᵥ φΨ' j'₁ else 0) • φΨ j) =
            ∑ j : Fin rΨ, (if lamΨ j = lamΨ' j'₁ then cc j j'₁ else 0) • star (φΨ j) := by
          rw [star_sum_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : lamΨ j = lamΨ' j'₁
          · rw [if_pos hj, if_pos hj]
            congr 1
            exact hdotstar (φΨ j) (φΨ' j'₁)
          · rw [if_neg hj, if_neg hj]
            simp
        rw [hstar1]
        unfold dotProduct
        rw [Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_apply, Finset.sum_mul] : ∀ x ∈ Finset.univ, (∑ j, ((if lamΨ j = lamΨ' j'₁ then cc j j'₁ else 0) • star (φΨ j))) x * φΨ' j'₂ x = ∑ j, ((if lamΨ j = lamΨ' j'₁ then cc j j'₁ else 0) • star (φΨ j)) x * φΨ' j'₂ x)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        -- ∑ i, ((if..) • starφ_j) i * φ'_j'₂ i = (if..) * (starφ_j ⬝ φ'_j'₂)
        have hterm : ∀ i : n, ((if lamΨ j = lamΨ' j'₁ then cc j j'₁ else 0) • star (φΨ j)) i * φΨ' j'₂ i =
            (if lamΨ j = lamΨ' j'₁ then cc j j'₁ else 0) * (star (φΨ j) i * φΨ' j'₂ i) := by
          intro i
          simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul]
          ring
        rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
        by_cases hj1 : lamΨ j = lamΨ' j'₁
        · rw [if_pos hj1]
          by_cases hj2 : lamΨ j = lamΨ' j'₂
          · rw [if_pos hj2]
          · rw [if_neg hj2]
            have hdot0 : (∑ i, star (φΨ j) i * φΨ' j'₂ i) = 0 := by
              have h := hcross j j'₂ hj2
              unfold dotProduct at h
              simpa [Pi.star_apply] using h
            rw [hdot0, mul_zero]
        · rw [if_neg hj1]
          simp only [zero_mul]
          by_cases hj2 : lamΨ j = lamΨ' j'₂
          · rw [if_pos hj2]
            have hc0 : cc j j'₁ = 0 := hcc0 j j'₁ hj1
            rw [hc0]
            simp
          · rw [if_neg hj2]
            simp
      rw [← h1]
      exact hφΨ' j'₁ j'₂
    have hccOrth2 : ∀ j₁ j₂ : Fin rΨ,
        (∑ j' : Fin rΨ', (if lamΨ' j' = lamΨ j₁ then cc j₁ j' else 0) * star (cc j₂ j')) =
          if j₁ = j₂ then 1 else 0 := by
      intro j₁ j₂
      have h1 : star (φΨ j₁) ⬝ᵥ φΨ j₂ =
          ∑ j' : Fin rΨ', (if lamΨ' j' = lamΨ j₁ then star (cc j₁ j') else 0) * (star (φΨ' j') ⬝ᵥ φΨ j₂) := by
        have hexp1 : φΨ j₁ = ∑ j' : Fin rΨ', (if lamΨ' j' = lamΨ j₁ then star (φΨ' j') ⬝ᵥ φΨ j₁ else 0) • φΨ' j' := by
          funext i
          rw [hexp j₁ i, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
        conv_lhs => rw [hexp1]
        have hstar1 : star (∑ j' : Fin rΨ', (if lamΨ' j' = lamΨ j₁ then star (φΨ' j') ⬝ᵥ φΨ j₁ else 0) • φΨ' j') =
            ∑ j' : Fin rΨ', (if lamΨ' j' = lamΨ j₁ then star (cc j₁ j') else 0) • star (φΨ' j') := by
          rw [star_sum_smul]
          refine Finset.sum_congr rfl fun j' _ => ?_
          by_cases hj : lamΨ' j' = lamΨ j₁
          · simp only [hj, if_true]
            rfl
          · simp only [hj, if_false, star_zero, zero_smul]
        rw [hstar1]
        unfold dotProduct
        rw [Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_apply, Finset.sum_mul] : ∀ x ∈ Finset.univ, (∑ j', ((if lamΨ' j' = lamΨ j₁ then star (cc j₁ j') else 0) • star (φΨ' j'))) x * φΨ j₂ x = ∑ j', ((if lamΨ' j' = lamΨ j₁ then star (cc j₁ j') else 0) • star (φΨ' j')) x * φΨ j₂ x)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        have hterm : ∀ i : n, ((if lamΨ' j' = lamΨ j₁ then star (cc j₁ j') else 0) • star (φΨ' j')) i * φΨ j₂ i =
            (if lamΨ' j' = lamΨ j₁ then star (cc j₁ j') else 0) * (star (φΨ' j') i * φΨ j₂ i) := by
          intro i
          simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul]
          ring
        rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
      have h2 : star (φΨ j₁) ⬝ᵥ φΨ j₂ = if j₁ = j₂ then 1 else 0 := hφΨ j₁ j₂
      rw [h2] at h1
      -- goal form: ∑ (if.. cc) * star(cc) = if.. ; h1 form: ∑ (if.. star cc) * cc = if..
      -- convert: h1 terms: apply star to h1 and use star_sum
      have h3 : star (∑ j' : Fin rΨ', (if lamΨ' j' = lamΨ j₁ then star (cc j₁ j') else 0) * cc j₂ j') =
          star (if j₁ = j₂ then (1:ℂ) else 0) := by rw [h1]
      rw [star_sum] at h3
      have h4 : ∀ j' : Fin rΨ', star ((if lamΨ' j' = lamΨ j₁ then star (cc j₁ j') else 0) * cc j₂ j') =
          (if lamΨ' j' = lamΨ j₁ then cc j₁ j' else 0) * star (cc j₂ j') := by
        intro j'
        by_cases hj : lamΨ' j' = lamΨ j₁
        · rw [if_pos hj, if_pos hj, star_mul, star_star]
          rw [mul_comm]
        · rw [if_neg hj, if_neg hj]
          simp
      rw [Finset.sum_congr rfl (fun j' _ => h4 j')] at h3
      by_cases hjj : j₁ = j₂
      · subst hjj
        rw [if_pos rfl] at h3
        simpa using h3
      · rw [if_neg hjj] at h3
        rw [if_neg hjj]
        simpa using h3
    -- Final assembly: unitary U : k → k' from ψ-overlaps weighted by cc.
    set E : Fin rΨ → Fin rΨ' → ℂ := fun j j' => if lamΨ j = lamΨ' j' then cc j j' else 0 with hEdef
    have hEstar : ∀ j j', star (E j j') = if lamΨ j = lamΨ' j' then star (φΨ j) ⬝ᵥ φΨ' j' else 0 := by
      intro j j'
      by_cases hj : lamΨ j = lamΨ' j'
      · have h1 : E j j' = cc j j' := if_pos hj
        rw [h1, if_pos hj]
        exact hccstar j j'
      · have h1 : E j j' = 0 := if_neg hj
        rw [h1, if_neg hj]
        simp
    have hE0 : ∀ j j', lamΨ j ≠ lamΨ' j' → E j j' = 0 := fun j j' h => if_neg h
    set U : Matrix k k' ℂ := fun a a' => ∑ j : Fin rΨ, ∑ j' : Fin rΨ', ψΨ j a * E j j' * star (ψΨ' j' a') with hUdef
    have hUstar : ∀ a a', star (U a a') =
        ∑ j : Fin rΨ, ∑ j' : Fin rΨ', star (ψΨ j a) * star (E j j') * ψΨ' j' a' := by
      intro a a'
      show star (∑ j : Fin rΨ, ∑ j' : Fin rΨ', ψΨ j a * E j j' * star (ψΨ' j' a')) = _
      rw [star_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      simp only [star_mul, star_star]
      ring
    -- ∑_a star(U a a') * Ψ(i,a) = Ψ'(i,a')
    have hΨ'U : ∀ (i : n) (a' : k'), (∑ a : k, star (U a a') * Ψ (i, a)) = Ψ' (i, a') := by
      intro i a'
      have hΨpt : ∀ (x : n) (a : k), Ψ (x, a) = ∑ j, (Real.sqrt (lamΨ j):ℂ) * (φΨ j x * ψΨ j a) :=
        fun x a => congrFun hΨexp (x, a)
      have hΨ'pt : ∀ (x : n) (a' : k'), Ψ' (x, a') = ∑ j', (Real.sqrt (lamΨ' j'):ℂ) * (φΨ' j' x * ψΨ' j' a') :=
        fun x a' => congrFun hΨ'exp (x, a')
      have hterm1 : ∀ a : k, star (U a a') * Ψ (i, a) =
          ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', ∑ j : Fin rΨ,
            (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * ((Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a)) := by
        intro a
        rw [hUstar a a', hΨpt i a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
      have hswap : (∑ a : k, ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', ∑ j : Fin rΨ,
            (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * ((Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a))) =
          ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j : Fin rΨ, ∑ a : k,
            (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * ((Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a)) := by
        calc (∑ a : k, ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', ∑ j : Fin rΨ,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * ((Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a)))
            = ∑ j1 : Fin rΨ, ∑ a : k, ∑ j' : Fin rΨ', ∑ j : Fin rΨ,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * ((Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a)) :=
              Finset.sum_comm
          _ = ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', ∑ a : k, ∑ j : Fin rΨ,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * ((Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a)) :=
              Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
          _ = ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', ∑ j : Fin rΨ, ∑ a : k,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * ((Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a)) :=
              Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j' _ => Finset.sum_comm
          _ = ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j : Fin rΨ, ∑ a : k,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * ((Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a)) :=
              Finset.sum_comm
      rw [Finset.sum_congr rfl (fun a _ => hterm1 a), hswap, hΨ'pt i a']
      refine Finset.sum_congr rfl fun j' _ => ?_
      -- collapse inner a-sum (ψ-delta), then j-sum, then j1-sum via hexp'
      have hinner : ∀ j1 : Fin rΨ, ∀ j : Fin rΨ,
          (∑ a : k, (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') *
            ((Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a))) =
          ((Real.sqrt (lamΨ j):ℂ) * φΨ j i * (star (E j1 j') * ψΨ' j' a')) * (if j1 = j then 1 else 0) := by
        intro j1 j
        have hfactor : ∀ a : k, (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') *
              ((Real.sqrt (lamΨ j):ℂ) * (φΨ j i * ψΨ j a)) =
            ((Real.sqrt (lamΨ j):ℂ) * φΨ j i * (star (E j1 j') * ψΨ' j' a')) * (star (ψΨ j1 a) * ψΨ j a) := fun a => by ring
        rw [Finset.sum_congr rfl (fun a _ => hfactor a), ← Finset.mul_sum]
        congr 1
        have h := hψΨ j1 j
        unfold dotProduct at h
        rw [← h]
        exact Finset.sum_congr rfl fun a _ => by simp [Pi.star_apply]
      rw [Finset.sum_congr rfl (fun j1 _ => Finset.sum_congr rfl (fun j _ => hinner j1 j))]
      have hcollapse : ∀ j1 : Fin rΨ, (∑ j : Fin rΨ, ((Real.sqrt (lamΨ j):ℂ) * φΨ j i * (star (E j1 j') * ψΨ' j' a')) * (if j1 = j then 1 else 0)) =
          (Real.sqrt (lamΨ j1):ℂ) * φΨ j1 i * (star (E j1 j') * ψΨ' j' a') := by
        intro j1
        rw [Finset.sum_eq_single j1]
        · simp
        · intro j _ hj
          rw [if_neg (fun h => hj h.symm)]
          ring
        · intro hcon; exact absurd (Finset.mem_univ j1) hcon
      rw [Finset.sum_congr rfl (fun j1 _ => hcollapse j1)]
      -- RHS: sqrt(lam' j') * (φ' j' i * ψ' j' a'); expand φ' via hexp'
      have hterm2 : ∀ j1 : Fin rΨ, (Real.sqrt (lamΨ j1):ℂ) * φΨ j1 i * (star (E j1 j') * ψΨ' j' a') =
          (Real.sqrt (lamΨ' j'):ℂ) * ψΨ' j' a' *
            ((if lamΨ j1 = lamΨ' j' then star (φΨ j1) ⬝ᵥ φΨ' j' else 0) * φΨ j1 i) := by
        intro j1
        rw [hEstar j1 j']
        by_cases hj : lamΨ j1 = lamΨ' j'
        · rw [if_pos hj, hj]
          ring
        · rw [if_neg hj]
          simp
      rw [Finset.sum_congr rfl (fun j1 _ => hterm2 j1), ← Finset.mul_sum, ← hexp' j' i]
      ring

    -- Uᴴ * U = 1 : (UᴴU)_{a' a''} = ∑_a star(U a a') * U a a''
    have hUhU : Uᴴ * U = 1 := by
      ext a' a''
      rw [Matrix.mul_apply]
      have hterm : ∀ a : k, Uᴴ a' a * U a a'' =
          ∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ',
            (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) := by
        intro a
        have h1 : Uᴴ a' a = star (U a a') := rfl
        rw [h1, hUstar a a']
        show (∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') *
            (∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ', ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) = _
        simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun a _ => hterm a)]
      have hswap : (∑ a : k, ∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ',
            (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a''))) =
          ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ',
            (star (E j1 j') * ψΨ' j' a' * (E j2 j'' * star (ψΨ' j'' a''))) * (∑ a : k, star (ψΨ j1 a) * ψΨ j2 a) := by
        calc (∑ a : k, ∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ',
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')))
            = ∑ j2 : Fin rΨ, ∑ a : k, ∑ j'' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ',
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) := Finset.sum_comm
          _ = ∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ', ∑ a : k, ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ',
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) :=
              Finset.sum_congr rfl fun j2 _ => Finset.sum_comm
          _ = ∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ a : k, ∑ j' : Fin rΨ',
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) :=
              Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j'' _ => Finset.sum_comm
          _ = ∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', ∑ a : k,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) :=
              Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j'' _ => Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
          _ = ∑ j'' : Fin rΨ', ∑ j2 : Fin rΨ, ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', ∑ a : k,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) := Finset.sum_comm
          _ = ∑ j'' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j2 : Fin rΨ, ∑ j' : Fin rΨ', ∑ a : k,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) := Finset.sum_congr rfl fun j'' _ => Finset.sum_comm
          _ = ∑ j'' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', ∑ j2 : Fin rΨ, ∑ a : k,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) := Finset.sum_congr rfl fun j'' _ => Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
          _ = ∑ j' : Fin rΨ', ∑ j'' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j2 : Fin rΨ, ∑ a : k,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) := by
              exact (Finset.sum_congr rfl fun j'' _ => Finset.sum_comm).trans Finset.sum_comm
          _ = ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j'' : Fin rΨ', ∑ j2 : Fin rΨ, ∑ a : k,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) := Finset.sum_congr rfl fun j' _ => Finset.sum_comm
          _ = ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ', ∑ a : k,
                (star (ψΨ j1 a) * star (E j1 j') * ψΨ' j' a') * (ψΨ j2 a * E j2 j'' * star (ψΨ' j'' a'')) :=
              Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
          _ = ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ',
                (star (E j1 j') * ψΨ' j' a' * (E j2 j'' * star (ψΨ' j'' a''))) * (∑ a : k, star (ψΨ j1 a) * ψΨ j2 a) := by
              refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j'' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              ring
      rw [hswap]
      have hdelta : ∀ j1 j2 : Fin rΨ, (∑ a : k, star (ψΨ j1 a) * ψΨ j2 a) = if j1 = j2 then 1 else 0 := by
        intro j1 j2
        have h := hψΨ j1 j2
        unfold dotProduct at h
        rw [← h]
        exact Finset.sum_congr rfl fun a _ => by simp [Pi.star_apply]
      rw [Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun j1 _ => Finset.sum_congr rfl (fun j2 _ => Finset.sum_congr rfl (fun j'' _ => by rw [hdelta j1 j2] : ∀ j'' ∈ Finset.univ, (star (E j1 j') * ψΨ' j' a' * (E j2 j'' * star (ψΨ' j'' a''))) * (∑ a : k, star (ψΨ j1 a) * ψΨ j2 a) = (star (E j1 j') * ψΨ' j' a' * (E j2 j'' * star (ψΨ' j'' a''))) * (if j1 = j2 then 1 else 0)))))]
      have hcollapse : ∀ j' : Fin rΨ', ∀ j1 : Fin rΨ,
          (∑ j2 : Fin rΨ, ∑ j'' : Fin rΨ', (star (E j1 j') * ψΨ' j' a' * (E j2 j'' * star (ψΨ' j'' a''))) * (if j1 = j2 then 1 else 0)) =
            ∑ j'' : Fin rΨ', star (E j1 j') * ψΨ' j' a' * (E j1 j'' * star (ψΨ' j'' a'')) := by
        intro j' j1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j'' _ => ?_
        rw [Finset.sum_eq_single j1]
        · simp
        · intro j2 _ hj2
          rw [if_neg (fun h => hj2 h.symm)]
          ring
        · intro hcon; exact absurd (Finset.mem_univ j1) hcon
      rw [Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun j1 _ => hcollapse j' j1))]
      rw [Finset.sum_congr rfl (fun j' _ => Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun j1 j'' => star (E j1 j') * ψΨ' j' a' * (E j1 j'' * star (ψΨ' j'' a''))))]
      have hEorth : ∀ j' j'' : Fin rΨ', (∑ j1 : Fin rΨ, star (E j1 j') * E j1 j'') = if j' = j'' then 1 else 0 := by
        intro j' j''
        -- Termwise: star(E j1 j') * E j1 j'' = star(cc j1 j') * (if lamΨ j1 = lamΨ' j'' then cc j1 j'' else 0)
        -- because E j1 j' = if lamΨ j1 = lam' j' then cc else 0, and if lam Ψ j1 ≠ lam' j'' then E j1 j'' =0,
        -- also cc j1 j' = 0 when lamΨ j1 ≠ lam' j' (hcc0), so star(E)=star(cc) OR both sides zero... check:
        -- case lam j1 = lam' j'': E j1 j'' = cc; star(E j1 j') = if.. then star(cc j1 j') else 0.
        --   RHS term: star(cc j1 j') * cc j1 j''. If lam j1 ≠ lam' j' then cc j1 j'=0 so star=0 matches.
        -- case lam j1 ≠ lam' j'': E=0 LHS=0; RHS: cc j1 j''=0 by hcc0 (lam j1 = lam' j'' false) so RHS=0.
        have hterm : ∀ j1 : Fin rΨ, star (E j1 j') * E j1 j'' =
            star (cc j1 j') * (if lamΨ j1 = lamΨ' j'' then cc j1 j'' else 0) := by
          intro j1
          by_cases h2 : lamΨ j1 = lamΨ' j''
          · have hE2 : E j1 j'' = cc j1 j'' := if_pos h2
            rw [hE2, if_pos h2]
            by_cases h1 : lamΨ j1 = lamΨ' j'
            · have hE1 : E j1 j' = cc j1 j' := if_pos h1
              rw [hE1]
            · have hE1 : E j1 j' = 0 := if_neg h1
              have hc0 : cc j1 j' = 0 := hcc0 j1 j' h1
              rw [hE1, hc0]
          · have hE2 : E j1 j'' = 0 := if_neg h2
            have hc0 : cc j1 j'' = 0 := hcc0 j1 j'' h2
            simp only [hE2, if_neg h2, mul_zero]
        rw [Finset.sum_congr rfl (fun j1 _ => hterm j1)]
        -- conjugate: star(cc j1 j') = star(φΨ j1) ⬝ᵥ φΨ' j' (hccstar). So term = (star φ_j1 ⬝ φ'_j') * (if lam j1=lam'j'' then cc j1 j'' else 0)
        -- Sum over j1: by hccOrth1 with (j'₁:=j', j'₂:=j'') after rewriting cc j j'₁ * ... hmm hccOrth1 LHS: ∑ j, cc j j'₁ * (if lam j = lam' j'₂ then star φ_j ⬝ φ'_j'₂ else 0)
        -- Our sum: ∑ j1, star(cc j1 j') * (if lam j1 = lam' j'' then cc j1 j'' else 0)
        -- star_sum conjugate of hccOrth1 j' j'' : star LHS = ∑ star(cc j j') * star(if..) ; star(if lam=lam'j'' then starφ⬝φ'j'' else 0) = if.. then cc j j'' else 0 (by hccstar symm: star(starφ⬝φ')=cc? hccstar: star(cc)=starφ⬝φ'; so star(starφ⬝φ') = star(star cc)=cc)
        have h1 := hccOrth1 j' j''
        have hconj : (∑ j1 : Fin rΨ, star (cc j1 j') * (if lamΨ j1 = lamΨ' j'' then cc j1 j'' else 0)) =
            star (∑ j1 : Fin rΨ, cc j1 j' * (if lamΨ j1 = lamΨ' j'' then star (φΨ j1) ⬝ᵥ φΨ' j'' else 0)) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun j1 _ => ?_
          by_cases hj : lamΨ j1 = lamΨ' j''
          · rw [if_pos hj, if_pos hj, star_mul]
            have hcc2 : star (star (φΨ j1) ⬝ᵥ φΨ' j'') = cc j1 j'' := by
              have h := hccstar j1 j''
              rw [← h, star_star]
            rw [hcc2, mul_comm]
          · rw [if_neg hj, if_neg hj]
            simp
        rw [hconj, h1]
        by_cases hjj : j' = j''
        · subst hjj; simp
        · rw [if_neg hjj]; simp
      have hfactor : ∀ j' j'' : Fin rΨ', (∑ j1 : Fin rΨ, star (E j1 j') * ψΨ' j' a' * (E j1 j'' * star (ψΨ' j'' a''))) =
          (ψΨ' j' a') * (star (ψΨ' j'' a'')) * (∑ j1 : Fin rΨ, star (E j1 j') * E j1 j'') := by
        intro j' j''
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun j'' _ => hfactor j' j'')),
        Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun j'' _ => by rw [hEorth j' j''] : ∀ j'' ∈ Finset.univ, ψΨ' j' a' * star (ψΨ' j'' a'') * (∑ j1 : Fin rΨ, star (E j1 j') * E j1 j'') = ψΨ' j' a' * star (ψΨ' j'' a'') * (if j' = j'' then 1 else 0)))]
      have hcollapse2 : ∀ j' : Fin rΨ', (∑ j'' : Fin rΨ', ψΨ' j' a' * star (ψΨ' j'' a'') * (if j' = j'' then 1 else 0)) =
          ψΨ' j' a' * star (ψΨ' j' a'') := by
        intro j'
        rw [Finset.sum_eq_single j']
        · simp
        · intro j'' _ hj''
          rw [if_neg (fun h => hj'' h.symm)]
          ring
        · intro hcon; exact absurd (Finset.mem_univ j') hcon
      rw [Finset.sum_congr rfl (fun j' _ => hcollapse2 j')]
      have hdelta' : (∑ j' : Fin rΨ', ψΨ' j' a' * star (ψΨ' j' a'')) = if a' = a'' then 1 else 0 := by
        have h := hψ'delta' a'' a'
        by_cases haa : a' = a''
        · subst haa
          simpa using h
        · rw [if_neg haa] at h ⊢
          rw [← h]
      rw [hdelta']
      by_cases haa : a' = a''
      · subst haa
        simp
      · rw [if_neg haa]
        exact (Matrix.one_apply_ne haa).symm
    have hEorth2 : ∀ j j1 : Fin rΨ, (∑ j' : Fin rΨ', E j j' * star (E j1 j')) = if j = j1 then 1 else 0 := by
      intro j j1
      have hterm : ∀ j' : Fin rΨ', E j j' * star (E j1 j') =
          (if lamΨ' j' = lamΨ j then cc j j' else 0) * star (cc j1 j') := by
        intro j'
        by_cases hj : lamΨ j = lamΨ' j'
        · have hE : E j j' = cc j j' := if_pos hj
          rw [hE, if_pos hj.symm]
          by_cases hj1 : lamΨ j1 = lamΨ' j'
          · have hE1 : E j1 j' = cc j1 j' := if_pos hj1
            rw [hE1]
          · have hE1 : E j1 j' = 0 := if_neg hj1
            have hc0 : cc j1 j' = 0 := hcc0 j1 j' hj1
            rw [hE1, hc0]
        · have hE : E j j' = 0 := if_neg hj
          rw [hE, if_neg (fun h => hj h.symm)]
          simp
      rw [Finset.sum_congr rfl (fun j' _ => hterm j')]
      exact hccOrth2 j j1
    have hUUh : U * Uᴴ = 1 := by
      ext a a''
      rw [Matrix.mul_apply]
      have hterm : ∀ a' : k', U a a' * Uᴴ a' a'' =
          ∑ j : Fin rΨ, ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j'' : Fin rΨ',
            (ψΨ j a * E j j' * star (ψΨ' j' a')) * (star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a') := by
        intro a'
        have h1 : Uᴴ a' a'' = star (U a'' a') := rfl
        rw [h1, hUstar a'' a']
        show (∑ j : Fin rΨ, ∑ j' : Fin rΨ', ψΨ j a * E j j' * star (ψΨ' j' a')) *
            (∑ j1 : Fin rΨ, ∑ j'' : Fin rΨ', star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a') = _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun a' _ => hterm a')]
      have hswap : (∑ a' : k', ∑ j : Fin rΨ, ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j'' : Fin rΨ',
            (ψΨ j a * E j j' * star (ψΨ' j' a')) * (star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a')) =
          ∑ j : Fin rΨ, ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', ∑ j'' : Fin rΨ', ∑ a' : k',
            (ψΨ j a * E j j' * star (ψΨ' j' a')) * (star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a') := by
        calc (∑ a' : k', ∑ j : Fin rΨ, ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j'' : Fin rΨ',
                (ψΨ j a * E j j' * star (ψΨ' j' a')) * (star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a'))
            = ∑ j : Fin rΨ, ∑ a' : k', ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j'' : Fin rΨ',
                (ψΨ j a * E j j' * star (ψΨ' j' a')) * (star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a') := Finset.sum_comm
          _ = ∑ j : Fin rΨ, ∑ j' : Fin rΨ', ∑ a' : k', ∑ j1 : Fin rΨ, ∑ j'' : Fin rΨ',
                (ψΨ j a * E j j' * star (ψΨ' j' a')) * (star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a') :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ j : Fin rΨ, ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ a' : k', ∑ j'' : Fin rΨ',
                (ψΨ j a * E j j' * star (ψΨ' j' a')) * (star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a') :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => Finset.sum_comm
          _ = ∑ j : Fin rΨ, ∑ j' : Fin rΨ', ∑ j1 : Fin rΨ, ∑ j'' : Fin rΨ', ∑ a' : k',
                (ψΨ j a * E j j' * star (ψΨ' j' a')) * (star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a') :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
          _ = ∑ j : Fin rΨ, ∑ j1 : Fin rΨ, ∑ j' : Fin rΨ', ∑ j'' : Fin rΨ', ∑ a' : k',
                (ψΨ j a * E j j' * star (ψΨ' j' a')) * (star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a') :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [hswap]
      have hinner : ∀ j : Fin rΨ, ∀ j1 : Fin rΨ, ∀ j' : Fin rΨ', ∀ j'' : Fin rΨ',
          (∑ a' : k', (ψΨ j a * E j j' * star (ψΨ' j' a')) * (star (ψΨ j1 a'') * star (E j1 j'') * ψΨ' j'' a')) =
            (ψΨ j a * E j j') * (star (ψΨ j1 a'') * star (E j1 j'')) * (∑ a' : k', star (ψΨ' j' a') * ψΨ' j'' a') := by
        intro j j1 j' j''
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j1 _ => Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun j'' _ => hinner j j1 j' j''))))]
      have hdelta' : ∀ j' j'' : Fin rΨ', (∑ a' : k', star (ψΨ' j' a') * ψΨ' j'' a') = if j' = j'' then 1 else 0 := by
        intro j' j''
        have h := hψΨ' j' j''
        unfold dotProduct at h
        rw [← h]
        exact Finset.sum_congr rfl fun a' _ => by simp [Pi.star_apply]
      rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j1 _ => Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun j'' _ => by rw [hdelta' j' j''] : ∀ j'' ∈ Finset.univ, (ψΨ j a * E j j') * (star (ψΨ j1 a'') * star (E j1 j'')) * (∑ a' : k', star (ψΨ' j' a') * ψΨ' j'' a') = (ψΨ j a * E j j') * (star (ψΨ j1 a'') * star (E j1 j'')) * (if j' = j'' then 1 else 0)))))]
      have hcollapse : ∀ j : Fin rΨ, ∀ j1 : Fin rΨ, ∀ j' : Fin rΨ',
          (∑ j'' : Fin rΨ', (ψΨ j a * E j j') * (star (ψΨ j1 a'') * star (E j1 j'')) * (if j' = j'' then 1 else 0)) =
            (ψΨ j a * E j j') * (star (ψΨ j1 a'') * star (E j1 j')) := by
        intro j j1 j'
        rw [Finset.sum_eq_single j']
        · simp
        · intro j'' _ hj''
          rw [if_neg (fun h => hj'' h.symm)]
          ring
        · intro hcon; exact absurd (Finset.mem_univ j') hcon
      rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j1 _ => Finset.sum_congr rfl (fun j' _ => hcollapse j j1 j')))]
      have hcollapse2 : ∀ j : Fin rΨ, ∀ j1 : Fin rΨ,
          (∑ j' : Fin rΨ', (ψΨ j a * E j j') * (star (ψΨ j1 a'') * star (E j1 j'))) =
            (ψΨ j a * star (ψΨ j1 a'')) * (if j = j1 then 1 else 0) := by
        intro j j1
        have hfactor : ∀ j' : Fin rΨ', (ψΨ j a * E j j') * (star (ψΨ j1 a'') * star (E j1 j')) =
            (ψΨ j a * star (ψΨ j1 a'')) * (E j j' * star (E j1 j')) := fun j' => by ring
        rw [Finset.sum_congr rfl (fun j' _ => hfactor j'), ← Finset.mul_sum, hEorth2 j j1]
      rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j1 _ => hcollapse2 j j1))]
      have hcollapse3 : ∀ j : Fin rΨ,
          (∑ j1 : Fin rΨ, (ψΨ j a * star (ψΨ j1 a'')) * (if j = j1 then 1 else 0)) =
            ψΨ j a * star (ψΨ j a'') := by
        intro j
        rw [Finset.sum_eq_single j]
        · simp
        · intro j1 _ hj1
          rw [if_neg (fun h => hj1 h.symm)]
          ring
        · intro hcon; exact absurd (Finset.mem_univ j) hcon
      rw [Finset.sum_congr rfl (fun j _ => hcollapse3 j)]
      rw [Matrix.one_apply]
      exact hψ'delta a'' a
    have hKvh : ∀ (i : n) (a' : k'), (((1 : Matrix n n ℂ) ⊗ₖ U)ᴴ *ᵥ Ψ) (i, a') = Ψ' (i, a') := by
      intro i a'
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (x : n) (a : k), ((1 : Matrix n n ℂ) ⊗ₖ U)ᴴ (i, a') (x, a) * Ψ (x, a) =
          (if i = x then star (U a a') else 0) * Ψ (x, a) := by
        intro x a
        simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul, star_one]
        by_cases hxx : i = x
        · subst hxx; simp
        · rw [if_neg hxx, if_neg (fun h => hxx h.symm)]
          simp
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ => hterm x a))]
      rw [Finset.sum_eq_single i]
      · simp only [if_pos (rfl : i = i), one_mul]
        exact hΨ'U i a'
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro a _
        rw [if_neg (fun h => hx h.symm)]
        ring
      · intro hcon; simp at hcon
    have hketbra : KeylQIT.Channels.ketbra Ψ' = ((1 : Matrix n n ℂ) ⊗ₖ U)ᴴ * KeylQIT.Channels.ketbra Ψ * ((1 : Matrix n n ℂ) ⊗ₖ U) := by
      unfold KeylQIT.Channels.ketbra
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
      have hstar : star (Ψ) ᵥ* ((1 : Matrix n n ℂ) ⊗ₖ U) = star (((1 : Matrix n n ℂ) ⊗ₖ U)ᴴ *ᵥ Ψ) := by
        funext q
        obtain ⟨i', a'⟩ := q
        simp only [Matrix.vecMul, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mulVec]
        rw [star_sum, Fintype.sum_prod_type, Fintype.sum_prod_type_right, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single i']
        · simp; ring
        · intro b _ hb
          rw [if_neg (fun h => hb h)]
          simp
        · intro hcon; simp at hcon
      rw [hstar]
      congr 1
      · funext q
        obtain ⟨i, a'⟩ := q
        exact (hKvh i a').symm
      · funext q
        obtain ⟨i, a'⟩ := q
        rw [Pi.star_apply, Pi.star_apply, hKvh i a']
    have hφc : ∀ (j : Fin rΨ) (a : k), (∑ i : n, star (φΨ j i) * Ψ (i, a)) =
        (Real.sqrt (lamΨ j):ℂ) * ψΨ j a := by
      intro j a
      have hΨpt : ∀ (i : n) (a0 : k), Ψ (i, a0) = ∑ j', (Real.sqrt (lamΨ j'):ℂ) * (φΨ j' i * ψΨ j' a0) :=
        fun i a0 => congrFun hΨexp (i, a0)
      rw [Finset.sum_congr rfl (fun i _ => by rw [hΨpt i a, Finset.mul_sum] :
        ∀ i ∈ Finset.univ, star (φΨ j i) * Ψ (i, a) = ∑ j', star (φΨ j i) * ((Real.sqrt (lamΨ j'):ℂ) * (φΨ j' i * ψΨ j' a)))]
      rw [Finset.sum_comm]
      have hfactor : ∀ (j' : Fin rΨ) (i : n), star (φΨ j i) * ((Real.sqrt (lamΨ j'):ℂ) * (φΨ j' i * ψΨ j' a)) =
          ((Real.sqrt (lamΨ j'):ℂ) * ψΨ j' a) * (star (φΨ j i) * φΨ j' i) := fun j' i => by ring
      rw [Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun i _ => hfactor j' i))]
      rw [Finset.sum_congr rfl (fun j' _ => by rw [← Finset.mul_sum] :
        ∀ j' ∈ Finset.univ, (∑ i : n, ((Real.sqrt (lamΨ j'):ℂ) * ψΨ j' a) * (star (φΨ j i) * φΨ j' i)) =
          ((Real.sqrt (lamΨ j'):ℂ) * ψΨ j' a) * (∑ i : n, star (φΨ j i) * φΨ j' i))]
      rw [Finset.sum_eq_single j]
      · have hdot : (∑ i : n, star (φΨ j i) * φΨ j i) = 1 := by
          have h := hφΨ j j
          rw [if_pos rfl] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i _ => by simp [Pi.star_apply]
        rw [hdot, mul_one]
      · intro j' _ hj'
        have hdot : (∑ i : n, star (φΨ j i) * φΨ j' i) = 0 := by
          have h := hφΨ j j'
          rw [if_neg (fun hh => hj' hh.symm)] at h
          unfold dotProduct at h
          rw [← h]
          exact Finset.sum_congr rfl fun i _ => by simp [Pi.star_apply]
        rw [hdot, mul_zero]
      · intro hcon; exact absurd (Finset.mem_univ j) hcon
    have hφc2 : ∀ (j : Fin rΨ) (a : k), (∑ i : n, φΨ j i * star (Ψ (i, a))) =
        (Real.sqrt (lamΨ j):ℂ) * star (ψΨ j a) := by
      intro j a
      have h := hφc j a
      have h2 : star (∑ i : n, star (φΨ j i) * Ψ (i, a)) = star ((Real.sqrt (lamΨ j):ℂ) * ψΨ j a) := by rw [h]
      rw [star_sum] at h2
      have h3 : (∑ i : n, φΨ j i * star (Ψ (i, a))) = star (∑ i : n, star (φΨ j i) * Ψ (i, a)) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [star_mul, star_star]
        rw [mul_comm]
      rw [h3, h]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    have hstarΨ' : ∀ (i : n) (a' : k'), star (Ψ' (i, a')) = ∑ a : k, U a a' * star (Ψ (i, a)) := by
      intro i a'
      rw [← hΨ'U i a', star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul, star_star, mul_comm]
    have hTrel : ∀ A : Matrix n1 n1 ℂ, T' A = Uᴴ * T A * U := by
      intro A
      ext a' a''
      have hΨ'c : ∀ (j : Fin rΨ) (a' : k'), (∑ i : n, star (φΨ j i) * Ψ' (i, a')) =
          (Real.sqrt (lamΨ j):ℂ) * (∑ a : k, star (U a a') * ψΨ j a) := by
        intro j a'
        have h1 : ∀ i : n, star (φΨ j i) * Ψ' (i, a') =
            ∑ a : k, star (U a a') * (star (φΨ j i) * Ψ (i, a)) := by
          intro i
          rw [← hΨ'U i a', Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, hφc j a]
        ring
      have hΨ'c2 : ∀ (j : Fin rΨ) (a' : k'), (∑ i : n, φΨ j i * star (Ψ' (i, a'))) =
          (Real.sqrt (lamΨ j):ℂ) * (∑ a : k, U a a' * star (ψΨ j a)) := by
        intro j a'
        have h1 : ∀ i : n, φΨ j i * star (Ψ' (i, a')) =
            ∑ a : k, U a a' * (φΨ j i * star (Ψ (i, a))) := by
          intro i
          rw [hstarΨ' i a', Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, hφc2 j a]
        ring
      -- Transport identities.  Write S1(T,b,b',j,j2) for the φΨ-pinch of ρ via T,
      -- and S2(T',U,b,b',j,j2) for the same pinch via T' rewritten with Ψ'=UᴴΨ.
      -- Both equal √λj √λj2 * ∑ ψ starψ * T(single) resp. its U-conjugated form.
      have hfac : ∀ (i i' : n) (j j2 : Fin rΨ) (b b' : n1),
          star (φΨ j i) * (∑ a : k, ∑ a0 : k, Ψ (i, a) * star (Ψ (i', a0)) * (T (Matrix.single b' b (1:ℂ))) a0 a) * φΨ j2 i' =
            ∑ a : k, ∑ a0 : k, (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0)))) := by
        intro i i' j j2 b b'
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a0 _ => ?_
        ring
      have hswapT : ∀ (b b' : n1) (j j2 : Fin rΨ),
          (∑ i : n, ∑ i' : n, ∑ a : k, ∑ a0 : k,
            (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0))))) =
            ∑ a : k, ∑ a0 : k, (T (Matrix.single b' b (1:ℂ))) a0 a *
              ((∑ i : n, star (φΨ j i) * Ψ (i, a)) * (∑ i' : n, φΨ j2 i' * star (Ψ (i', a0)))) := by
        intro b b' j j2
        have e1 : (∑ i : n, ∑ i' : n, ∑ a : k, ∑ a0 : k,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0))))) =
            ∑ i' : n, ∑ i : n, ∑ a : k, ∑ a0 : k,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0)))) := Finset.sum_comm
        rw [e1]
        have e2 : ∀ i' : n, (∑ i : n, ∑ a : k, ∑ a0 : k,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0))))) =
            ∑ a : k, ∑ i : n, ∑ a0 : k,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0)))) := fun i' => Finset.sum_comm
        rw [Finset.sum_congr rfl (fun i' _ => e2 i')]
        have e3 : (∑ i' : n, ∑ a : k, ∑ i : n, ∑ a0 : k,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0))))) =
            ∑ a : k, ∑ i' : n, ∑ i : n, ∑ a0 : k,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0)))) := Finset.sum_comm
        rw [e3]
        have e4 : ∀ a : k, (∑ i' : n, ∑ i : n, ∑ a0 : k,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0))))) =
            ∑ i : n, ∑ i' : n, ∑ a0 : k,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0)))) := fun a => Finset.sum_comm
        rw [Finset.sum_congr rfl (fun a _ => e4 a)]
        have e5 : ∀ (a : k) (i : n), (∑ i' : n, ∑ a0 : k,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0))))) =
            ∑ a0 : k, ∑ i' : n,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0)))) := fun a i => Finset.sum_comm
        rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => e5 a i))]
        have e6 : (∑ a : k, ∑ i : n, ∑ a0 : k, ∑ i' : n,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0))))) =
            ∑ a : k, ∑ a0 : k, ∑ i : n, ∑ i' : n,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0)))) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [e6]
        have e7 : ∀ (a a0 : k), (∑ i : n, ∑ i' : n,
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0))))) =
            (T (Matrix.single b' b (1:ℂ))) a0 a *
              ((∑ i : n, star (φΨ j i) * Ψ (i, a)) * (∑ i' : n, φΨ j2 i' * star (Ψ (i', a0)))) := by
          intro a a0
          have t1 : ∀ i : n, (∑ i' : n, (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0))))) =
              (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (∑ i' : n, φΨ j2 i' * star (Ψ (i', a0)))) := by
            intro i
            have h : ∀ i' ∈ (Finset.univ : Finset n),
                (star (φΨ j i) * Ψ (i, a)) * ((T (Matrix.single b' b (1:ℂ))) a0 a * (φΨ j2 i' * star (Ψ (i', a0)))) =
                  ((star (φΨ j i) * Ψ (i, a)) * (T (Matrix.single b' b (1:ℂ))) a0 a) * (φΨ j2 i' * star (Ψ (i', a0))) := fun i' _ => by ring
            rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
            ring
          rw [Finset.sum_congr rfl (fun i _ => t1 i), ← Finset.sum_mul]
          rw [Finset.mul_sum, ← Finset.mul_sum]
          ring
        rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a0 _ => e7 a a0))]
      have hTlhs : ∀ (b b' : n1) (j j2 : Fin rΨ),
          (∑ i : n, ∑ i' : n, star (φΨ j i) * (∑ a : k, ∑ a0 : k, Ψ (i, a) * star (Ψ (i', a0)) * (T (Matrix.single b' b (1:ℂ))) a0 a) * φΨ j2 i') =
            (Real.sqrt (lamΨ j):ℂ) * (Real.sqrt (lamΨ j2):ℂ) * (∑ a : k, ∑ a0 : k, ψΨ j a * star (ψΨ j2 a0) * (T (Matrix.single b' b (1:ℂ))) a0 a) := by
        intro b b' j j2
        rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => hfac i i' j j2 b b'))]
        rw [hswapT b b' j j2]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [hφc j a, hφc2 j2 a0]
        ring
      -- The Ψ'-transport: pinch ρ (via T') by φΨ and rewrite Ψ' through U.
      have hfacU : ∀ (i i' : n) (j j2 : Fin rΨ) (b b' : n1),
          star (φΨ j i) * (∑ a' : k', ∑ a0' : k', Ψ' (i, a') * star (Ψ' (i', a0')) * (T' (Matrix.single b' b (1:ℂ))) a0' a') * φΨ j2 i' =
            ∑ a' : k', ∑ a0' : k', (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
              ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a)))) := by
        intro i i' j j2 b b'
        have h1 : ∀ a' : k', Ψ' (i, a') = ∑ a : k, star (U a a') * Ψ (i, a) := fun a' => (hΨ'U i a').symm
        have h2 : ∀ a0' : k', star (Ψ' (i', a0')) = ∑ a : k, U a a0' * star (Ψ (i', a)) := fun a0' => hstarΨ' i' a0'
        rw [Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun a0' _ => by rw [h1 a', h2 a0'] :
          ∀ a0' ∈ Finset.univ, Ψ' (i, a') * star (Ψ' (i', a0')) * (T' (Matrix.single b' b (1:ℂ))) a0' a' =
            (∑ a : k, star (U a a') * Ψ (i, a)) * (∑ a : k, U a a0' * star (Ψ (i', a))) * (T' (Matrix.single b' b (1:ℂ))) a0' a'))]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a0' _ => ?_
        have hstar2 : star (∑ a : k, star (U a a0') * Ψ (i', a)) = ∑ a : k, U a a0' * star (Ψ (i', a)) := by
          rw [star_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [star_mul, star_star, mul_comm]
        rw [hstar2]
        have hA : (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) =
            star (φΨ j i) * (∑ a : k, star (U a a') * Ψ (i, a)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [hA]
        ring
      have hswapU : ∀ (b b' : n1) (j j2 : Fin rΨ),
          (∑ i : n, ∑ i' : n, ∑ a' : k', ∑ a0' : k',
            (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
              ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a))))) =
            ∑ a' : k', ∑ a0' : k', (T' (Matrix.single b' b (1:ℂ))) a0' a' *
              ((∑ i : n, star (φΨ j i) * Ψ' (i, a')) * (∑ i' : n, φΨ j2 i' * star (Ψ' (i', a0')))) := by
        intro b b' j j2
        have e1 : (∑ i : n, ∑ i' : n, ∑ a' : k', ∑ a0' : k',
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a))))) =
            ∑ i' : n, ∑ i : n, ∑ a' : k', ∑ a0' : k',
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a)))) := Finset.sum_comm
        rw [e1]
        have e2 : ∀ i' : n, (∑ i : n, ∑ a' : k', ∑ a0' : k',
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a))))) =
            ∑ a' : k', ∑ i : n, ∑ a0' : k',
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a)))) := fun i' => Finset.sum_comm
        rw [Finset.sum_congr rfl (fun i' _ => e2 i')]
        have e3 : (∑ i' : n, ∑ a' : k', ∑ i : n, ∑ a0' : k',
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a))))) =
            ∑ a' : k', ∑ i' : n, ∑ i : n, ∑ a0' : k',
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a)))) := Finset.sum_comm
        rw [e3]
        have e4 : ∀ a' : k', (∑ i' : n, ∑ i : n, ∑ a0' : k',
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a))))) =
            ∑ i : n, ∑ i' : n, ∑ a0' : k',
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a)))) := fun a' => Finset.sum_comm
        rw [Finset.sum_congr rfl (fun a' _ => e4 a')]
        have e5 : ∀ (a' : k') (i : n), (∑ i' : n, ∑ a0' : k',
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a))))) =
            ∑ a0' : k', ∑ i' : n,
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a)))) := fun a' i => Finset.sum_comm
        rw [Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun i _ => e5 a' i))]
        have e6 : (∑ a' : k', ∑ i : n, ∑ a0' : k', ∑ i' : n,
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a))))) =
            ∑ a' : k', ∑ a0' : k', ∑ i : n, ∑ i' : n,
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a)))) :=
          Finset.sum_congr rfl fun a' _ => Finset.sum_comm
        rw [e6]
        have e7 : ∀ (a' a0' : k'), (∑ i : n, ∑ i' : n,
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a))))) =
            (T' (Matrix.single b' b (1:ℂ))) a0' a' *
              ((∑ i : n, star (φΨ j i) * Ψ' (i, a')) * (∑ i' : n, φΨ j2 i' * star (Ψ' (i', a0')))) := by
          intro a' a0'
          have hFi : ∀ i : n, (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) =
              star (φΨ j i) * Ψ' (i, a') := by
            intro i
            rw [← hΨ'U i a', Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
          have hstar : ∀ i' : n, star (∑ a : k, star (U a a0') * Ψ (i', a)) = star (Ψ' (i', a0')) := by
            intro i'
            rw [hΨ'U i' a0']
          have hterm : ∀ i : n, ∀ i' ∈ (Finset.univ : Finset n),
              (∑ a : k, star (φΨ j i) * star (U a a') * Ψ (i, a)) *
                ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (∑ a : k, star (U a a0') * Ψ (i', a)))) =
              (star (φΨ j i) * Ψ' (i, a')) * ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (Ψ' (i', a0')))) := by
            intro i i' _
            rw [hFi i, hstar i']
          rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' hmem => hterm i i' hmem))]
          have h1 : ∀ i : n, (∑ i' : n, (star (φΨ j i) * Ψ' (i, a')) * ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (Ψ' (i', a0'))))) =
              (star (φΨ j i) * Ψ' (i, a')) * ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (∑ i' : n, φΨ j2 i' * star (Ψ' (i', a0')))) := by
            intro i
            have h : ∀ i' ∈ (Finset.univ : Finset n),
                (star (φΨ j i) * Ψ' (i, a')) * ((T' (Matrix.single b' b (1:ℂ))) a0' a' * (φΨ j2 i' * star (Ψ' (i', a0')))) =
                  ((star (φΨ j i) * Ψ' (i, a')) * (T' (Matrix.single b' b (1:ℂ))) a0' a') * (φΨ j2 i' * star (Ψ' (i', a0'))) := fun i' _ => by ring
            rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
            ring
          rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_mul]
          rw [Finset.mul_sum, ← Finset.mul_sum]
          ring
        rw [Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun a0' _ => e7 a' a0'))]
      have hTlhsU : ∀ (b b' : n1) (j j2 : Fin rΨ),
          (∑ i : n, ∑ i' : n, star (φΨ j i) * (∑ a' : k', ∑ a0' : k', Ψ' (i, a') * star (Ψ' (i', a0')) * (T' (Matrix.single b' b (1:ℂ))) a0' a') * φΨ j2 i') =
            (Real.sqrt (lamΨ j):ℂ) * (Real.sqrt (lamΨ j2):ℂ) *
              (∑ a' : k', ∑ a0' : k', (∑ a : k, star (U a a') * ψΨ j a) * star (∑ a : k, star (U a a0') * ψΨ j2 a) * (T' (Matrix.single b' b (1:ℂ))) a0' a') := by
        intro b b' j j2
        rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => hfacU i i' j j2 b b'))]
        rw [hswapU b b' j j2]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a0' _ => ?_
        rw [hΨ'c j a', hΨ'c2 j2 a0']
        have hstar2 : star (∑ a : k, star (U a a0') * ψΨ j2 a) = ∑ a : k, U a a0' * star (ψΨ j2 a) := by
          rw [star_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [star_mul, star_star, mul_comm]
        rw [hstar2]
        ring
      -- The two pinches agree (both equal the φΨ-pinch of ρ).
      have hpinch : ∀ (b b' : n1) (j j2 : Fin rΨ),
          (∑ i : n, ∑ i' : n, star (φΨ j i) * (∑ a : k, ∑ a0 : k, Ψ (i, a) * star (Ψ (i', a0)) * (T (Matrix.single b' b (1:ℂ))) a0 a) * φΨ j2 i') =
            (∑ i : n, ∑ i' : n, star (φΨ j i) * (∑ a' : k', ∑ a0' : k', Ψ' (i, a') * star (Ψ' (i', a0')) * (T' (Matrix.single b' b (1:ℂ))) a0' a') * φΨ j2 i') := by
        intro b b' j j2
        have hρ1 : ∀ (i i' : n), (∑ a : k, ∑ a0 : k, Ψ (i, a) * star (Ψ (i', a0)) * (T (Matrix.single b' b (1:ℂ))) a0 a) = ρ (i, b) (i', b') := by
          intro i i'
          have h := congrFun (congrFun hρΨ (i, b)) (i', b')
          rw [idTensorDual_ketbra_apply] at h
          exact h.symm
        have hρ2 : ∀ (i i' : n), (∑ a' : k', ∑ a0' : k', Ψ' (i, a') * star (Ψ' (i', a0')) * (T' (Matrix.single b' b (1:ℂ))) a0' a') = ρ (i, b) (i', b') := by
          intro i i'
          have h := congrFun (congrFun hρΨ' (i, b)) (i', b')
          rw [idTensorDual_ketbra_apply] at h
          exact h.symm
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by rw [hρ1 i i', hρ2 i i']
      -- Cancel the √ factors (√λ > 0) and compare the ψΨ-pinched T / T' singletons.
      have hsqrt : ∀ j : Fin rΨ, (Real.sqrt (lamΨ j):ℂ) ≠ 0 := by
        intro j
        rw [Complex.ofReal_ne_zero]
        exact (Real.sqrt_pos.mpr (hlamΨpos j)).ne'
      have hTsingle : ∀ (b b' : n1) (j j2 : Fin rΨ),
          (∑ a : k, ∑ a0 : k, ψΨ j a * star (ψΨ j2 a0) * (T (Matrix.single b' b (1:ℂ))) a0 a) =
            (∑ a' : k', ∑ a0' : k', (∑ a : k, star (U a a') * ψΨ j a) * star (∑ a : k, star (U a a0') * ψΨ j2 a) * (T' (Matrix.single b' b (1:ℂ))) a0' a') := by
        intro b b' j j2
        have h1 : (Real.sqrt (lamΨ j):ℂ) * (Real.sqrt (lamΨ j2):ℂ) *
              (∑ a : k, ∑ a0 : k, ψΨ j a * star (ψΨ j2 a0) * (T (Matrix.single b' b (1:ℂ))) a0 a) =
            (Real.sqrt (lamΨ j):ℂ) * (Real.sqrt (lamΨ j2):ℂ) *
              (∑ a' : k', ∑ a0' : k', (∑ a : k, star (U a a') * ψΨ j a) * star (∑ a : k, star (U a a0') * ψΨ j2 a) * (T' (Matrix.single b' b (1:ℂ))) a0' a') := by
          rw [← hTlhs b b' j j2, hpinch b b' j j2, hTlhsU b b' j j2]
        exact mul_left_cancel₀ (mul_ne_zero (hsqrt j) (hsqrt j2)) h1
      -- Recover T' A = Uᴴ * T A * U from the singleton identities by linearity
      -- in A (Matrix.single spanning) and the ψΨ-completeness expansion.
      have hAexp : ∀ A : Matrix n1 n1 ℂ, A = ∑ b' : n1, ∑ b : n1,
          A b' b • Matrix.single b' b (1 : ℂ) := by
        intro A
        ext x y
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro b _ hb; rw [if_neg (fun h => hb h.2)]; ring
          · intro hcon; simp at hcon
        · intro b' _ hb'; apply Finset.sum_eq_zero; intro b _; rw [if_neg (fun h => hb' h.1)]; ring
        · intro hcon; simp at hcon
      have hTexp : ∀ {m : Type} [Fintype m] [DecidableEq m] (S : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix m m ℂ) (A : Matrix n1 n1 ℂ),
          S A = ∑ b' : n1, ∑ b : n1, A b' b • S (Matrix.single b' b (1 : ℂ)) := by
        intro m _ _ S A
        have hS : (S A) = S (∑ b' : n1, ∑ b : n1, A b' b • Matrix.single b' b (1 : ℂ)) := by
          congr 1
          exact hAexp A
        rw [hS, map_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun b _ => map_smul S (A b' b) _
      have hdelta : ∀ j1 j2 : Fin rΨ, (∑ a : k, star (ψΨ j1 a) * ψΨ j2 a) =
          if j1 = j2 then 1 else 0 := by
        intro j1 j2
        have h := hψΨ j1 j2
        unfold dotProduct at h
        rw [← h]
        exact Finset.sum_congr rfl fun a _ => by simp [Pi.star_apply]
      have hEorth : ∀ j' j'' : Fin rΨ', (∑ j1 : Fin rΨ, star (E j1 j') * E j1 j'') = if j' = j'' then 1 else 0 := by
          intro j' j''
          -- Termwise: star(E j1 j') * E j1 j'' = star(cc j1 j') * (if lamΨ j1 = lamΨ' j'' then cc j1 j'' else 0)
          -- because E j1 j' = if lamΨ j1 = lam' j' then cc else 0, and if lam Ψ j1 ≠ lam' j'' then E j1 j'' =0,
          -- also cc j1 j' = 0 when lamΨ j1 ≠ lam' j' (hcc0), so star(E)=star(cc) OR both sides zero... check:
          -- case lam j1 = lam' j'': E j1 j'' = cc; star(E j1 j') = if.. then star(cc j1 j') else 0.
          --   RHS term: star(cc j1 j') * cc j1 j''. If lam j1 ≠ lam' j' then cc j1 j'=0 so star=0 matches.
          -- case lam j1 ≠ lam' j'': E=0 LHS=0; RHS: cc j1 j''=0 by hcc0 (lam j1 = lam' j'' false) so RHS=0.
          have hterm : ∀ j1 : Fin rΨ, star (E j1 j') * E j1 j'' =
              star (cc j1 j') * (if lamΨ j1 = lamΨ' j'' then cc j1 j'' else 0) := by
            intro j1
            by_cases h2 : lamΨ j1 = lamΨ' j''
            · have hE2 : E j1 j'' = cc j1 j'' := if_pos h2
              rw [hE2, if_pos h2]
              by_cases h1 : lamΨ j1 = lamΨ' j'
              · have hE1 : E j1 j' = cc j1 j' := if_pos h1
                rw [hE1]
              · have hE1 : E j1 j' = 0 := if_neg h1
                have hc0 : cc j1 j' = 0 := hcc0 j1 j' h1
                rw [hE1, hc0]
            · have hE2 : E j1 j'' = 0 := if_neg h2
              have hc0 : cc j1 j'' = 0 := hcc0 j1 j'' h2
              simp only [hE2, if_neg h2, mul_zero]
          rw [Finset.sum_congr rfl (fun j1 _ => hterm j1)]
          -- conjugate: star(cc j1 j') = star(φΨ j1) ⬝ᵥ φΨ' j' (hccstar). So term = (star φ_j1 ⬝ φ'_j') * (if lam j1=lam'j'' then cc j1 j'' else 0)
          -- Sum over j1: by hccOrth1 with (j'₁:=j', j'₂:=j'') after rewriting cc j j'₁ * ... hmm hccOrth1 LHS: ∑ j, cc j j'₁ * (if lam j = lam' j'₂ then star φ_j ⬝ φ'_j'₂ else 0)
          -- Our sum: ∑ j1, star(cc j1 j') * (if lam j1 = lam' j'' then cc j1 j'' else 0)
          -- star_sum conjugate of hccOrth1 j' j'' : star LHS = ∑ star(cc j j') * star(if..) ; star(if lam=lam'j'' then starφ⬝φ'j'' else 0) = if.. then cc j j'' else 0 (by hccstar symm: star(starφ⬝φ')=cc? hccstar: star(cc)=starφ⬝φ'; so star(starφ⬝φ') = star(star cc)=cc)
          have h1 := hccOrth1 j' j''
          have hconj : (∑ j1 : Fin rΨ, star (cc j1 j') * (if lamΨ j1 = lamΨ' j'' then cc j1 j'' else 0)) =
              star (∑ j1 : Fin rΨ, cc j1 j' * (if lamΨ j1 = lamΨ' j'' then star (φΨ j1) ⬝ᵥ φΨ' j'' else 0)) := by
            rw [star_sum]
            refine Finset.sum_congr rfl fun j1 _ => ?_
            by_cases hj : lamΨ j1 = lamΨ' j''
            · rw [if_pos hj, if_pos hj, star_mul]
              have hcc2 : star (star (φΨ j1) ⬝ᵥ φΨ' j'') = cc j1 j'' := by
                have h := hccstar j1 j''
                rw [← h, star_star]
              rw [hcc2, mul_comm]
            · rw [if_neg hj, if_neg hj]
              simp
          rw [hconj, h1]
          by_cases hjj : j' = j''
          · subst hjj; simp
          · rw [if_neg hjj]; simp
      have hTrelfin : ∀ A : Matrix n1 n1 ℂ, T' A = Uᴴ * T A * U := by
        intro A
        rw [hTexp T' A, hTexp T A, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        -- singleton identity, entrywise
        ext x' x''
        have hsingle : ∀ (b b' : n1),
            T' (Matrix.single b' b (1 : ℂ)) x' x'' =
              (Uᴴ * T (Matrix.single b' b (1 : ℂ)) * U) x' x'' := by
          intro b b'
          have hE2 : ∀ (j : Fin rΨ) (a' : k'),
              (∑ a : k, star (U a a') * ψΨ j a) =
                ∑ j' : Fin rΨ', star (E j j') * ψΨ' j' a' := by
            intro j a'
            have step1 : ∀ a : k, star (U a a') * ψΨ j a =
                ∑ j1 : Fin rΨ, ∑ j1' : Fin rΨ',
                  (star (E j1 j1') * ψΨ' j1' a') * (star (ψΨ j1 a) * ψΨ j a) := by
              intro a
              rw [hUstar a a', Finset.sum_mul]
              refine Finset.sum_congr rfl fun j1 _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j1' _ => by ring
            rw [Finset.sum_congr rfl (fun a _ => step1 a), Finset.sum_comm]
            have step2 : ∀ j1 : Fin rΨ, (∑ a : k, ∑ j1' : Fin rΨ',
                (star (E j1 j1') * ψΨ' j1' a') * (star (ψΨ j1 a) * ψΨ j a)) =
                ∑ j1' : Fin rΨ', (star (E j1 j1') * ψΨ' j1' a') *
                  (∑ a : k, star (ψΨ j1 a) * ψΨ j a) := by
              intro j1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j1' _ => ?_
              rw [Finset.mul_sum]
            rw [Finset.sum_congr rfl (fun j1 _ => step2 j1)]
            have step3 : ∀ j1 : Fin rΨ, ∀ j1' : Fin rΨ',
                (star (E j1 j1') * ψΨ' j1' a') * (∑ a : k, star (ψΨ j1 a) * ψΨ j a) =
                  (star (E j1 j1') * ψΨ' j1' a') * (if j1 = j then 1 else 0) := by
              intro j1 j1'
              rw [hdelta j1 j]
            rw [Finset.sum_congr rfl (fun j1 _ => Finset.sum_congr rfl (fun j1' _ => step3 j1 j1'))]
            rw [Finset.sum_eq_single j]
            · exact Finset.sum_congr rfl fun j1' _ => by rw [if_pos rfl]; ring
            · intro j1 _ hj1
              apply Finset.sum_eq_zero
              intro j1' _
              rw [if_neg hj1]
              ring
            · intro hcon; simp at hcon
          have hEstarC : ∀ (j : Fin rΨ) (a' : k'),
              star (∑ a : k, star (U a a') * ψΨ j a) =
                ∑ j' : Fin rΨ', E j j' * star (ψΨ' j' a') := by
            intro j a'
            rw [hE2 j a', star_sum]
            exact Finset.sum_congr rfl fun j' _ => by
              rw [star_mul, star_star, mul_comm]
          have hccoll : ∀ (y z : k'),
              (∑ j : Fin rΨ, (∑ a : k, star (U a y) * ψΨ j a) *
                star (∑ a : k, star (U a z) * ψΨ j a)) =
                ∑ p : Fin rΨ', ψΨ' p y * star (ψΨ' p z) := by
            intro y z
            have hj : ∀ j : Fin rΨ, (∑ a : k, star (U a y) * ψΨ j a) *
                star (∑ a : k, star (U a z) * ψΨ j a) =
                ∑ p : Fin rΨ', ∑ p' : Fin rΨ',
                  (ψΨ' p y * star (ψΨ' p' z)) * (star (E j p) * E j p') := by
              intro j
              rw [hE2 j y, hEstarC j z, Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by ring
            rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_comm]
            have h2 : ∀ p : Fin rΨ', (∑ j : Fin rΨ, ∑ p' : Fin rΨ',
                (ψΨ' p y * star (ψΨ' p' z)) * (star (E j p) * E j p')) =
                ∑ p' : Fin rΨ', (ψΨ' p y * star (ψΨ' p' z)) *
                  (∑ j : Fin rΨ, star (E j p) * E j p') := by
              intro p
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p' _ => ?_
              rw [Finset.mul_sum]
            rw [Finset.sum_congr rfl (fun p _ => h2 p)]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_congr rfl (fun p' _ => by rw [hEorth p p'] :
              ∀ p' ∈ Finset.univ, (ψΨ' p y * star (ψΨ' p' z)) *
                (∑ j : Fin rΨ, star (E j p) * E j p') =
                (ψΨ' p y * star (ψΨ' p' z)) * (if p = p' then 1 else 0))]
            rw [Finset.sum_eq_single p]
            · rw [if_pos rfl]; ring
            · intro p' _ hp'
              rw [if_neg (fun h => hp' h.symm)]
              ring
            · intro hcon; simp at hcon
          have hA : (∑ j : Fin rΨ, ∑ j2 : Fin rΨ,
              (∑ a : k, star (U a x') * ψΨ j a) *
                star (∑ a : k, star (U a x'') * ψΨ j2 a) *
                (∑ a : k, ∑ a0 : k, ψΨ j2 a * star (ψΨ j a0) * T (Matrix.single b' b (1 : ℂ)) a0 a)) = T' (Matrix.single b' b (1 : ℂ)) x' x'' := by
            have hterm : ∀ (j j2 : Fin rΨ),
                (∑ a : k, star (U a x') * ψΨ j a) *
                  star (∑ a : k, star (U a x'') * ψΨ j2 a) *
                  (∑ a : k, ∑ a0 : k, ψΨ j2 a * star (ψΨ j a0) * T (Matrix.single b' b (1 : ℂ)) a0 a) =
                ∑ a' : k', ∑ a0' : k',
                  T' (Matrix.single b' b (1 : ℂ)) a0' a' * ((∑ a : k, star (U a x') * ψΨ j a) *
                    star (∑ a : k, star (U a a0') * ψΨ j a)) *
                    ((∑ a : k, star (U a a') * ψΨ j2 a) *
                      star (∑ a : k, star (U a x'') * ψΨ j2 a)) := by
              intro j j2
              rw [hTsingle b b' j2 j, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a0' _ => ?_
              ring
            rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j2 _ => hterm j j2))]
            -- permute ∑ j, ∑ j2, ∑ a', ∑ a0'  →  ∑ a', ∑ a0', ∑ j, ∑ j2
            rw [Finset.sum_congr rfl (fun j _ => Finset.sum_comm
              (s := Finset.univ (α := Fin rΨ)) (t := Finset.univ (α := k')))]
            rw [Finset.sum_comm (s := Finset.univ (α := Fin rΨ)) (t := Finset.univ (α := k'))]
            rw [Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun j _ => Finset.sum_comm
              (s := Finset.univ (α := Fin rΨ)) (t := Finset.univ (α := k'))))]
            rw [Finset.sum_congr rfl (fun a' _ => Finset.sum_comm
              (s := Finset.univ (α := Fin rΨ)) (t := Finset.univ (α := k')))]
            have hfact : ∀ (a' a0' : k'), (∑ j : Fin rΨ, ∑ j2 : Fin rΨ,
                T' (Matrix.single b' b (1 : ℂ)) a0' a' * ((∑ a : k, star (U a x') * ψΨ j a) *
                    star (∑ a : k, star (U a a0') * ψΨ j a)) *
                  ((∑ a : k, star (U a a') * ψΨ j2 a) *
                    star (∑ a : k, star (U a x'') * ψΨ j2 a))) =
                (T' (Matrix.single b' b (1 : ℂ)) a0' a' * (if x' = a0' then 1 else 0)) * (if a' = x'' then 1 else 0) := by
              intro a' a0'
              have e1 : ∀ (j j2 : Fin rΨ),
                  T' (Matrix.single b' b (1 : ℂ)) a0' a' * ((∑ a : k, star (U a x') * ψΨ j a) *
                      star (∑ a : k, star (U a a0') * ψΨ j a)) *
                    ((∑ a : k, star (U a a') * ψΨ j2 a) *
                      star (∑ a : k, star (U a x'') * ψΨ j2 a)) =
                  (T' (Matrix.single b' b (1 : ℂ)) a0' a' * ((∑ a : k, star (U a x') * ψΨ j a) *
                      star (∑ a : k, star (U a a0') * ψΨ j a))) *
                    ((∑ a : k, star (U a a') * ψΨ j2 a) *
                      star (∑ a : k, star (U a x'') * ψΨ j2 a)) := fun j j2 => by ring
              rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j2 _ => e1 j j2))]
              rw [← Finset.sum_mul_sum, ← Finset.mul_sum, hccoll x' a0', hccoll a' x'',
                hψ'delta' a0' x', hψ'delta' x'' a']
            rw [Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun a0' _ => hfact a' a0'))]
            rw [Finset.sum_eq_single x'']
            · rw [Finset.sum_eq_single x']
              · rw [if_pos rfl, if_pos rfl]; ring
              · intro a0' _ ha0'
                rw [if_neg (fun h => ha0' h.symm)]
                ring
              · intro hcon; simp at hcon
            · intro a' _ ha'
              apply Finset.sum_eq_zero
              intro a0' _
              rw [if_neg ha']
              ring
            · intro hcon; simp at hcon
          have hB : (Uᴴ * T (Matrix.single b' b (1 : ℂ)) * U) x' x'' =
              ∑ j : Fin rΨ, ∑ j2 : Fin rΨ,
                (∑ a : k, star (U a x') * ψΨ j a) *
                  star (∑ a : k, star (U a x'') * ψΨ j2 a) *
                  (∑ a : k, ∑ a0 : k, ψΨ j2 a * star (ψΨ j a0) * T (Matrix.single b' b (1 : ℂ)) a0 a) := by
            have hexp : ∀ z : k', (fun a => U a z) =
                ∑ j : Fin rΨ, (star (ψΨ j) ⬝ᵥ (fun a => U a z)) • ψΨ j := by
              intro z
              funext a
              rw [hψcomplete (fun a => U a z) a]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hentry : (Uᴴ * T (Matrix.single b' b (1 : ℂ)) * U) x' x'' =
                star (fun a => U a x') ⬝ᵥ (T (Matrix.single b' b (1 : ℂ)) *ᵥ (fun a => U a x'')) := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
                Pi.star_apply]
              have esum : ∀ j : k, (∑ j_1 : k, star (U j_1 x') * T (Matrix.single b' b (1 : ℂ)) j_1 j) * U j x'' =
                  ∑ j_1 : k, (star (U j_1 x') * T (Matrix.single b' b (1 : ℂ)) j_1 j) * U j x'' := by
                intro j
                rw [Finset.sum_mul]
              rw [Finset.sum_congr rfl (fun j _ => esum j)]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a0 _ => by ring
            rw [hentry, hexp x', hexp x'']
            have hmv : T (Matrix.single b' b (1 : ℂ)) *ᵥ (∑ j2 : Fin rΨ, (star (ψΨ j2) ⬝ᵥ (fun a => U a x'')) • ψΨ j2) =
                ∑ j2 : Fin rΨ, (star (ψΨ j2) ⬝ᵥ (fun a => U a x'')) • (T (Matrix.single b' b (1 : ℂ)) *ᵥ ψΨ j2) := by
              rw [Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun j2 _ => ?_
              funext i
              simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ => by ring
            rw [hmv, star_dot_sum_smul]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j2 _ => ?_
            have hβ : star (star (ψΨ j) ⬝ᵥ (fun a => U a x')) =
                ∑ a : k, star (U a x') * ψΨ j a := by
              unfold dotProduct
              rw [star_sum]
              exact Finset.sum_congr rfl fun a _ => by simp only [Pi.star_apply, star_mul, star_star] <;> ring
            have hγ : (star (ψΨ j2) ⬝ᵥ (fun a => U a x'')) =
                star (∑ a : k, star (U a x'') * ψΨ j2 a) := by
              unfold dotProduct
              rw [star_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              simp only [Pi.star_apply, star_mul, star_star] <;> ring
            have hdot : star (ψΨ j) ⬝ᵥ (T (Matrix.single b' b (1 : ℂ)) *ᵥ ψΨ j2) =
                ∑ a : k, ∑ a0 : k, ψΨ j2 a * star (ψΨ j a0) * T (Matrix.single b' b (1 : ℂ)) a0 a := by
              simp only [Matrix.mulVec, dotProduct, Pi.star_apply]
              have e1 : ∀ a : k, star (ψΨ j a) * (∑ a0 : k, T (Matrix.single b' b (1 : ℂ)) a a0 * ψΨ j2 a0) =
                  ∑ a0 : k, star (ψΨ j a) * (T (Matrix.single b' b (1 : ℂ)) a a0 * ψΨ j2 a0) := by
                intro a
                rw [Finset.mul_sum]
              rw [Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_comm]
              refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a _ => by ring
            rw [hβ, hγ, hdot]
            ring
          rw [show (Uᴴ * T (Matrix.single b' b (1 : ℂ)) * U) x' x'' =
              ∑ j : Fin rΨ, ∑ j2 : Fin rΨ,
                (∑ a : k, star (U a x') * ψΨ j a) *
                  star (∑ a : k, star (U a x'') * ψΨ j2 a) *
                  (∑ a : k, ∑ a0 : k, ψΨ j2 a * star (ψΨ j a0) *
                    (T (Matrix.single b' b (1 : ℂ))) a0 a) from hB]
          exact hA.symm
        exact hsingle b b'
      exact congrFun (congrFun (hTrelfin A) a') a''
    exact ⟨U, hUhU, hUUh, hketbra, hTrel⟩


  exact ⟨hex1, hex2, huniq⟩

