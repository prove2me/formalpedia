-- Prove2me | solution 1 for DaviesMFHeis.observation_B_5
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T00:30:25.299147+00:00
-- url     : https://prove2.me/submissions/0a5e633f-26e8-4f99-99f1-bacf81d180ad

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]

theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl


end HeisenbergPort
end

section

/- The frequency-block expansion is adapted from the Apache-2.0 Formal Papers
DaviesSymmetry module for arXiv:2607.21798v1. -/

namespace DaviesPort.Covariance
open Matrix MFHeisGibbs DaviesMFHeis HeisenbergPort
variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
private abbrev Mat (d : Type) := Matrix d d ℂ

private theorem gain_expansion {H : Mat d} (hH : H.IsHermitian) (A : J → Mat d)
    (ω : ℝ) (X : Mat d) :
    let D := ((specFinset hH).product (specFinset hH)).filter (fun p ↦ p.1 - p.2 = ω)
    let P := specProj hH
    jumpTwirl (fun j ↦ bohrComp hH (A j) ω) X =
      ∑ q ∈ D, ∑ p ∈ D, (P p.2)ᴴ * jumpTwirl A ((P p.1)ᴴ * X * P q.1) * P q.2 := by
  classical
  intro D P
  have hc (j : J) : bohrComp hH (A j) ω = ∑ p ∈ D, P p.1 * A j * P p.2 := by
    simp only [D, P, Finset.sum_filter, bohrComp]
    exact (Finset.sum_product' _ _ _).symm
  simp only [jumpTwirl, hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

private theorem gain_covariant (φ : Mat d ≃⋆ₐ[ℂ] Mat d) {H : Mat d} (hH : H.IsHermitian)
    (A : J → Mat d) (hP : ∀ e, φ (specProj hH e) = specProj hH e)
    (hT : ∀ Y, φ (jumpTwirl A Y) = jumpTwirl A (φ Y)) (ω : ℝ) (X : Mat d) :
    φ (jumpTwirl (fun j ↦ bohrComp hH (A j) ω) X) =
      jumpTwirl (fun j ↦ bohrComp hH (A j) ω) (φ X) := by
  have hpstar (e : ℝ) : φ (specProj hH e)ᴴ = (specProj hH e)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [gain_expansion, gain_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]

private theorem dissipators_eq (A : J → Mat d) (X : Mat d) :
    (∑ j, dissipator (A j)) X = jumpTwirl A X -
      (1 / 2 : ℂ) • (jumpTwirl A 1 * X + X * jumpTwirl A 1) := by
  simp only [LinearMap.sum_apply, dissipator, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.add_apply,
    jumpTwirl, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_one, mul_assoc]

private theorem davies_covariant (φ : Mat d ≃⋆ₐ[ℂ] Mat d) {H : Mat d} (hH : H.IsHermitian)
    (γ : ℝ → ℝ) (A : J → Mat d) (hP : ∀ e, φ (specProj hH e) = specProj hH e)
    (hT : ∀ Y, φ (jumpTwirl A Y) = jumpTwirl A (φ Y)) (X : Mat d) :
    φ (daviesGen hH γ A X) = daviesGen hH γ A (φ X) := by
  have freq (ω : ℝ) :
      φ ((∑ j, dissipator (bohrComp hH (A j) ω)) X) =
        (∑ j, dissipator (bohrComp hH (A j) ω)) (φ X) := by
    let B := fun j ↦ bohrComp hH (A j) ω
    have hg := gain_covariant φ hH A hP hT ω X
    have hl := gain_covariant φ hH A hP hT ω 1
    rw [map_one] at hl
    change φ ((∑ j, dissipator (B j)) X) = (∑ j, dissipator (B j)) (φ X)
    change φ (jumpTwirl B X) = jumpTwirl B (φ X) at hg
    change φ (jumpTwirl B 1) = jumpTwirl B 1 at hl
    rw [dissipators_eq, dissipators_eq, map_sub, map_smul, map_add, map_mul, map_mul, hg, hl]
  unfold daviesGen
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [LinearMap.smul_apply, map_smul, freq]

/-- Covariance under a single unitary symmetry, without choosing a group representation. -/
theorem unitary_davies_covariance (U : Matrix.unitaryGroup d ℂ) {H : Mat d} (hH : H.IsHermitian)
    (γ : ℝ → ℝ) (A : J → Mat d) (hHR : Commute H U.val)
    (hT : ∀ Y, jumpTwirl A (U.val * Y * U.valᴴ) = U.val * jumpTwirl A Y * U.valᴴ) (X : Mat d) :
    daviesGen hH γ A (U.val * X * U.valᴴ) = U.val * daviesGen hH γ A X * U.valᴴ := by
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have hP (e : ℝ) : φ (specProj hH e) = specProj hH e := by
    change U.val * specProj hH e * U.valᴴ = _
    have h : Commute (specProj hH e) U.val := by
      rw [specProj_cfc]
      exact hHR.cfc_real _
    rw [← h.eq, mul_assoc, (show U.val * U.valᴴ = 1 from U.property.2), mul_one]
  exact (davies_covariant φ hH γ A hP (fun Y ↦ (hT Y).symm) X).symm


end DaviesPort.Covariance

end

section

/-! # Spin commutation relations on the mission's qubit space -/

namespace DaviesPort

open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)

private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]

theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

theorem siteOp_commute {i j : Fin n} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp j B) := by
  change _ * _ = _ * _
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all


end DaviesPort

end

section

/-! # Local half-Pauli algebra for the longitudinal trial observable -/

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

theorem spinAt_eq_half (i : Fin n) (a : Fin 3) :
    spinAt i a = (1 / 2 : ℂ) • pauliAt i a := by
  ext x y
  simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem localSpin_hermitian (i : Fin n) (a : Fin 3) : (spinAt i a).IsHermitian := by
  rw [spinAt_eq_half]
  exact (pauliAt_isHermitian i a).smul (by simp [IsSelfAdjoint])

private theorem siteOp_one (i : Fin n) : siteOp i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  · by_cases hn : ∀ j ≠ i, x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply he
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hn j hj
      simp [hi, he]
    · simp [hn, he]

theorem localSpin_sq (i : Fin n) (a : Fin 3) :
    spinAt i a ^ 2 = (1 / 4 : ℂ) • (1 : Op n) := by
  have hpauli : pauli a * pauli a = 1 := by
    fin_cases a <;> ext x y <;> cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Complex.I_mul_I]
  have hsite : pauliAt i a * pauliAt i a = 1 :=
    (DaviesPort.siteOp_mul i (pauli a) (pauli a)).trans (hpauli ▸ siteOp_one i)
  rw [spinAt_eq_half, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsite]
  norm_num


end DaviesMissionPort

end

section

/-! # Permutation and collective rotation symmetries of the physical Hamiltonian -/

namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}

private theorem disjoint_product {i j : Fin n} (hij : i ≠ j) (A B : Matrix Bool Bool ℂ)
    (x y : Fin n → Bool) :
    (siteOp i A * siteOp j B) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
  let z := Function.update x i (y i)
  have hx : ∀ k, k ≠ i → x k = z k := fun k hk ↦ (Function.update_of_ne hk _ _).symm
  have hz : (∀ k, k ≠ j → z k = y k) ↔ ∀ k, k ≠ i → k ≠ j → x k = y k := by
    constructor
    · intro h k hi hj
      rw [hx k hi, h k hj]
    · intro h k hj
      by_cases hi : k = i
      · simp [hi,z]
      · simpa [z,hi] using h k hi hj
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · simp only [siteOp, Matrix.of_apply, if_pos hx, hz]
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k <;> simp [h,z,hij.symm]
  · intro w _ hw
    simp only [siteOp, Matrix.of_apply]
    split_ifs with ha hb hb
    · exfalso
      apply hw
      funext k
      by_cases hi : k = i
      · simpa [hi,z] using hb i hij
      · simpa [z,hi] using (ha k hi).symm
    all_goals simp
  · simp

private theorem halfPauli_contraction (a b c d : Bool) :
    ∑ k : Fin 3, (((1 / 2 : ℂ) • pauli k) a b) * (((1 / 2 : ℂ) • pauli k) c d) =
      (if a = d ∧ c = b then 1/2 else 0 : ℂ) - (if a = b ∧ c = d then 1/4 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fin.sum_univ_three, pauli, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The swap is an affine combination of the two-site spin contraction and the identity. -/
theorem pair_spin {i j : Fin n} (hij : i ≠ j) :
    ∑ a, spinAt i a * spinAt j a = (1 / 2 : ℂ) • swapOp i j - (1 / 4 : ℂ) • (1 : Op n) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [spinAt, disjoint_product hij]
  have hs : (∀ k, x k = y ((Equiv.swap i j)⁻¹ k)) ↔
      (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y j ∧ x j = y i := by
    simp only [Equiv.swap_inv]
    constructor
    · intro h
      exact ⟨fun k hi hj ↦ by simpa [Equiv.swap_apply_of_ne_of_ne hi hj] using h k,
        by simpa using h i, by simpa using h j⟩
    · rintro ⟨h,hi,hj⟩ k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      simpa [Equiv.swap_apply_of_ne_of_ne h₁ h₂] using h k h₁ h₂
  have he : x = y ↔ (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y i ∧ x j = y j := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,hi,hj⟩
      funext k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      exact h k h₁ h₂
  conv_rhs => simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, swapOp, permU,
    Matrix.of_apply, Matrix.one_apply, hs, he]
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [if_pos h, halfPauli_contraction]
    have ho : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ True := iff_true_intro h
    simp only [ho, true_and]
    split_ifs <;> ring
  · simp [h]

private theorem permU_one : permU (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp [permU, Matrix.one_apply, funext_iff]

theorem permU_mul_left (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp

theorem permU_mul (π τ : Equiv.Perm (Fin n)) : permU π * permU τ = permU (π * τ) := by
  ext x y
  rw [permU_mul_left]
  simp only [permU, Matrix.of_apply, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · exact fun h k ↦ by simpa using h (π.symm k)
  · exact fun h k ↦ by simpa using h (π k)

theorem permU_adjoint (π : Equiv.Perm (Fin n)) : (permU π)ᴴ = permU π⁻¹ := by
  ext x y
  simp only [permU, Matrix.conjTranspose_apply, Matrix.of_apply, inv_inv]
  have q : (∀ k, y k = x (π⁻¹ k)) ↔ (∀ k, x k = y (π k)) := by
    constructor
    · exact fun h k ↦ by simpa using (h (π k)).symm
    · exact fun h k ↦ by simpa using (h (π⁻¹ k)).symm
  by_cases h : ∀ k, y k = x (π⁻¹ k)
  · rw [if_pos h, if_pos (q.mp h)]
    simp
  · rw [if_neg h, if_neg (mt q.mpr h)]
    simp

theorem permU_unitary (π : Equiv.Perm (Fin n)) :
    permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change permU π * (permU π)ᴴ = 1
  rw [permU_adjoint, permU_mul, mul_inv_cancel, permU_one]

theorem tensorPow_mul (g h : Matrix Bool Bool ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]

theorem tensorPow_adjoint (g : Matrix Bool Bool ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]

theorem tensorPow_one : tensorPow n (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem tensorPow_unitary (g : Matrix Bool Bool ℂ) (hg : g ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]

theorem tensorPow_commutes_permU (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (tensorPow n g) (permU π) := by
  change _ * _ = _ * _
  ext x y
  rw [permU_mul_left, Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def, tensorPow]
    simpa using (Equiv.prod_comp π (fun i ↦ g (x i) (y (π.symm i)))).symm
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp

theorem permU_mul_right (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (X * permU π) x y = X x (y ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp

theorem permU_local (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fin 3) :
    permU π * pauliAt i a = pauliAt (π i) a * permU π := by
  ext x y
  rw [permU_mul_left, permU_mul_right]
  simp only [pauliAt, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he ↦ hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hleft : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hleft, if_pos (h.mp hleft)]
  · rw [if_neg hleft, if_neg (mt h.mpr hleft)]

theorem permU_commutes_Stot (π : Equiv.Perm (Fin n)) (a : Fin 3) :
    Commute (permU π) (Stot n a) := by
  change _ * _ = _ * _
  simp only [Stot, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, permU_local]
  exact congrArg _ (Equiv.sum_comp π (fun i ↦ pauliAt i a * permU π))

private theorem sum_local_spins (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
  simp only [Stot, spinAt_eq_half, Finset.smul_sum]

private theorem casimir_pairs (n : ℕ) :
    S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
  simp only [S2tot, ← sum_local_spins, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem tensorPow_commutes_casimir (n : ℕ) (g : Matrix Bool Bool ℂ) :
    Commute (tensorPow n g) (S2tot n) := by
  rw [casimir_pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  by_cases h : i = j
  · subst j
    simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin h]
    exact ((tensorPow_commutes_permU g (Equiv.swap i j)).smul_right _).sub_right
      ((Commute.one_right _).smul_right _)

theorem permU_commutes_casimir (π : Equiv.Perm (Fin n)) :
    Commute (permU π) (S2tot n) := by
  unfold S2tot
  exact Commute.sum_right _ _ _ fun a _ ↦
    (permU_commutes_Stot π a).mul_right (permU_commutes_Stot π a)

theorem Hn_commutes (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (Hn n) (tensorPow n g * permU π) :=
  ((tensorPow_commutes_casimir n g).symm.mul_right (permU_commutes_casimir π).symm).smul_left _

theorem symmetry_unitary (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) :
    tensorPow n U.val * permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem (tensorPow_unitary _ U.property.1) (permU_unitary π)

/-- The actual collective rotation and site-permutation representation of the qubits. -/
noncomputable def symmetryRep (n : ℕ) :
    Matrix.specialUnitaryGroup Bool ℂ × Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n → Bool) ℂ where
  toFun p := ⟨tensorPow n p.1.val * permU p.2, symmetry_unitary p.1 p.2⟩
  map_one' := by
    apply Subtype.ext
    change tensorPow n 1 * permU 1 = 1
    rw [tensorPow_one, permU_one, one_mul]
  map_mul' p q := by
    apply Subtype.ext
    change tensorPow n (p.1.val * q.1.val) * permU (p.2 * q.2) =
      (tensorPow n p.1.val * permU p.2) * (tensorPow n q.1.val * permU q.2)
    rw [← tensorPow_mul, ← permU_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (tensorPow n q.1.val), (tensorPow_commutes_permU q.1.val p.2).eq,
      mul_assoc]

end DaviesPort.SpinSymmetry

end

section

/-! # Pauli twirl covariance on tensor products -/

namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

private def tensor (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)

private theorem tensor_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensor A * tensor B = tensor (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem tensor_adjoint (A : Fin n → Matrix Bool Bool ℂ) :
    (tensor A)ᴴ = tensor (fun i ↦ (A i)ᴴ) := by
  ext x y
  simp [tensor, Matrix.conjTranspose_apply]

private theorem siteOp_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensor (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensor, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]

private theorem tensor_update_apply (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (B : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    tensor (Function.update A i B) x y =
      (∏ j ∈ Finset.univ.erase i, A j (x j) (y j)) * B (x i) (y i) := by
  unfold tensor
  rw [Matrix.of_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private noncomputable def depolarize (B : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (B.trace / 2) • 1 - (1 / 4 : ℂ) • B

private theorem local_conjugations (B : Matrix Bool Bool ℂ) :
    ∑ a : Fin 3, ((1 / 2 : ℂ) • pauli a) * (B * ((1 / 2 : ℂ) • pauli a)) = depolarize B := by
  ext i j
  cases i <;> cases j <;>
    norm_num [Fin.sum_univ_three, depolarize, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_bool, pauli, Matrix.one_apply, Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem twirl_tensor (A : Fin n → Matrix Bool Bool ℂ) :
    pauliTwirl n (tensor A) = ∑ i, tensor (Function.update A i (depolarize (A i))) := by
  simp only [pauliTwirl, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply Finset.sum_congr rfl
  intro i _
  have conjugate (a : Fin 3) : spinAt i a * (tensor A * spinAt i a) =
      tensor (Function.update A i (((1/2 : ℂ) • pauli a) * (A i * ((1/2 : ℂ) • pauli a)))) := by
    rw [spinAt, siteOp_tensor, tensor_mul, tensor_mul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  simp_rw [conjugate]
  ext x y
  rw [Matrix.sum_apply]
  simp only [tensor_update_apply, ← Finset.mul_sum]
  congr 1
  simpa only [Matrix.sum_apply] using congrFun (congrFun (local_conjugations (A i)) (x i)) (y i)

private theorem depolarize_covariant (U : Matrix.specialUnitaryGroup Bool ℂ) (B : Matrix Bool Bool ℂ) :
    depolarize ((U : Matrix Bool Bool ℂ) * B * (U : Matrix Bool Bool ℂ)ᴴ) =
      (U : Matrix Bool Bool ℂ) * depolarize B * (U : Matrix Bool Bool ℂ)ᴴ := by
  let g : Matrix Bool Bool ℂ := U
  have h₁ : gᴴ * g = 1 := U.property.1.1
  have h₂ : g * gᴴ = 1 := U.property.1.2
  change depolarize (g * B * gᴴ) = g * depolarize B * gᴴ
  rw [depolarize, Matrix.trace_mul_cycle, h₁, one_mul, depolarize]
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    Matrix.smul_mul, h₂]

private theorem perm_conjugate_apply (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X * (permU π)ᴴ) x y = X (x ∘ π) (y ∘ π) := by
  have mul_left (x z : Fin n → Bool) : (permU π * X) x z = X (x ∘ π) z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
    · simp [permU, Function.comp_def]
    · intro w _ hw
      have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
      simp [permU, h]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π)]
  · rw [mul_left]
    simp [Matrix.conjTranspose_apply, permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, y k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [Matrix.conjTranspose_apply, permU, h]
  · simp

private theorem delta_tensor (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n))
    (A : Fin n → Matrix Bool Bool ℂ) :
    Delta g π (tensor A) = tensor (fun i ↦ g * A (π.symm i) * gᴴ) := by
  have hp : permU π * tensor A * (permU π)ᴴ = tensor (fun i ↦ A (π.symm i)) := by
    ext x y
    rw [perm_conjugate_apply]
    change (∏ i, A i (x (π i)) (y (π i))) = ∏ i, A (π.symm i) (x i) (y i)
    simpa using Equiv.prod_comp π (fun i ↦ A (π.symm i) (x i) (y i))
  change (tensor (fun _ ↦ g) * permU π) * tensor A * (tensor (fun _ ↦ g) * permU π)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = tensor (fun _ : Fin n ↦ g) * (permU π * tensor A * (permU π)ᴴ) *
          (tensor (fun _ : Fin n ↦ g))ᴴ := by simp only [mul_assoc]
    _ = _ := by rw [hp, tensor_adjoint, tensor_mul, tensor_mul]

private theorem commute_tensor (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n))
    (A : Fin n → Matrix Bool Bool ℂ) :
    pauliTwirl n (Delta U.val π (tensor A)) = Delta U.val π (pauliTwirl n (tensor A)) := by
  rw [delta_tensor, twirl_tensor, twirl_tensor, map_sum]
  rw [← Equiv.sum_comp π (fun i ↦ tensor (Function.update (fun k ↦ U.val * A (π.symm k) * U.valᴴ)
    i (depolarize (U.val * A (π.symm i) * U.valᴴ))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [delta_tensor, π.symm_apply_apply, depolarize_covariant]
  congr 1
  funext j
  by_cases h : j = π i
  · simp [h]
  · have hj : π.symm j ≠ i := fun he ↦ h (by rw [← he, π.apply_symm_apply])
    simp [h, hj]

private theorem tensor_single (x y : Fin n → Bool) :
    tensor (fun i ↦ Matrix.single (x i) (y i) (1 : ℂ)) = Matrix.single x y 1 := by
  ext a b
  classical
  by_cases h : x = a ∧ y = b
  · rcases h with ⟨rfl,rfl⟩
    simp [tensor, Matrix.single]
  · have hi : ∃ i, x i ≠ a i ∨ y i ≠ b i := by
      by_contra! hg
      exact h ⟨funext fun i ↦ (hg i).1, funext fun i ↦ (hg i).2⟩
    obtain ⟨i,hi⟩ := hi
    rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
    change (∏ j, Matrix.single (x j) (y j) (1 : ℂ) (a j) (b j)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hi with ha | hb <;> simp_all

theorem lemma_B_4 (n : ℕ) (U : Matrix.specialUnitaryGroup Bool ℂ) (σ : Equiv.Perm (Fin n))
    (X : Op n) :
    pauliTwirl n (Delta U.val σ X) = Delta U.val σ (pauliTwirl n X) := by
  have single (i j : Fin n → Bool) (z : ℂ) : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hentry (i j : Fin n → Bool) (z : ℂ) :
      pauliTwirl n (Delta U.val σ (Matrix.single i j z)) =
        Delta U.val σ (pauliTwirl n (Matrix.single i j z)) := by
    rw [single, ← tensor_single]
    simp only [map_smul, commute_tensor U σ]
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, hentry]

end DaviesPort.TwirlCovariance

namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

/-- The rotationally isotropic spin twirl at one specified site. -/
noncomputable def localPauliTwirl (i : Fin n) : Module.End ℂ (Op n) :=
  ∑ a : Fin 3, LinearMap.mulLeft ℂ (spinAt i a) ∘ₗ LinearMap.mulRight ℂ (spinAt i a)

private theorem site_tensor (i : Fin n) (A : Fin n → Matrix Bool Bool ℂ) :
    localPauliTwirl i (tensor A) = tensor (Function.update A i (depolarize (A i))) := by
  simp only [localPauliTwirl, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  have conjugate (a : Fin 3) : spinAt i a * (tensor A * spinAt i a) =
      tensor (Function.update A i (((1/2 : ℂ) • pauli a) * (A i * ((1/2 : ℂ) • pauli a)))) := by
    rw [spinAt, siteOp_tensor, tensor_mul, tensor_mul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  simp_rw [conjugate]
  ext x y
  rw [Matrix.sum_apply]
  simp only [tensor_update_apply, ← Finset.mul_sum]
  congr 1
  simpa only [Matrix.sum_apply] using congrFun (congrFun (local_conjugations (A i)) (x i)) (y i)

private theorem site_covariant_tensor (i : Fin n) (U : Matrix.specialUnitaryGroup Bool ℂ)
    (A : Fin n → Matrix Bool Bool ℂ) :
    localPauliTwirl i (Delta U.val 1 (tensor A)) = Delta U.val 1 (localPauliTwirl i (tensor A)) := by
  rw [delta_tensor, site_tensor, site_tensor, delta_tensor]
  congr 1
  funext j
  have hid (k : Fin n) : (1 : Equiv.Perm (Fin n)).symm k = k := rfl
  simp only [hid]
  by_cases h : j = i <;> simp [h, depolarize_covariant]

theorem localPauliTwirl_covariant (i : Fin n) (U : Matrix.specialUnitaryGroup Bool ℂ) (X : Op n) :
    localPauliTwirl i (Delta U.val 1 X) = Delta U.val 1 (localPauliTwirl i X) := by
  have single (j k : Fin n → Bool) (z : ℂ) : Matrix.single j k z = z • Matrix.single j k (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hentry (j k : Fin n → Bool) (z : ℂ) :
      localPauliTwirl i (Delta U.val 1 (Matrix.single j k z)) =
        Delta U.val 1 (localPauliTwirl i (Matrix.single j k z)) := by
    rw [single, ← tensor_single]
    simp only [map_smul, site_covariant_tensor]
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, hentry]

end DaviesPort.TwirlCovariance

end

section

/-! # Equivariance of the mission's full local Davies generator -/

namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis
open DaviesPort.Covariance DaviesPort.TwirlCovariance

theorem physical_jump_twirl (n : ℕ) (X : Op n) :
    jumpTwirl (fun p : Fin n × Fin 3 ↦ spinAt p.1 p.2) X = pauliTwirl n X := by
  simp [jumpTwirl, pauliTwirl, LinearMap.sum_apply, Fintype.sum_prod_type, mul_assoc,
    (DaviesMissionPort.localSpin_hermitian _ _).eq]


end DaviesPort.SpinSymmetry

end

section

/-! # Single-site Davies symmetries for arbitrary symmetric Hamiltonians -/

namespace DaviesPort.SiteCovariance
open Matrix MFHeisGibbs DaviesMFHeis
open DaviesPort.Covariance DaviesPort.TwirlCovariance DaviesPort.SpinSymmetry
variable {n : ℕ}

private theorem permU_siteOp (π : Equiv.Perm (Fin n)) (i : Fin n) (S : Matrix Bool Bool ℂ) :
    permU π * siteOp i S = siteOp (π i) S * permU π := by
  ext x y
  rw [permU_mul_left, permU_mul_right]
  simp only [siteOp, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he ↦ hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hl : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hl, if_pos (h.mp hl)]
  · rw [if_neg hl, if_neg (mt h.mpr hl)]

private theorem site_perm_gain (π : Equiv.Perm (Fin n)) (S : Matrix Bool Bool ℂ) (Y : Op n) :
    jumpTwirl (fun i ↦ siteOp i S) (permU π * Y * (permU π)ᴴ) =
      permU π * jumpTwirl (fun i ↦ siteOp i S) Y * (permU π)ᴴ := by
  let U : Matrix.unitaryGroup (Fin n → Bool) ℂ := ⟨permU π, permU_unitary π⟩
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have hsite (i : Fin n) : φ (siteOp i S) = siteOp (π i) S := by
    change permU π * siteOp i S * (permU π)ᴴ = _
    rw [permU_siteOp, mul_assoc, (show permU π * (permU π)ᴴ = 1 from (permU_unitary π).2), mul_one]
  change jumpTwirl (fun i ↦ siteOp i S) (φ Y) = φ (jumpTwirl (fun i ↦ siteOp i S) Y)
  simp only [jumpTwirl, map_sum, map_mul, show ∀ i : Fin n, φ (siteOp i S)ᴴ = (siteOp (π i) S)ᴴ
    from fun i ↦ (map_star φ _).trans (congrArg star (hsite i)), hsite]
  exact (Equiv.sum_comp π (fun i ↦ (siteOp i S)ᴴ * φ Y * siteOp i S)).symm

private theorem site_jump_eq (i : Fin n) (Y : Op n) :
    jumpTwirl (spinAt i) Y = localPauliTwirl i Y := by
  simp only [jumpTwirl, localPauliTwirl, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, (DaviesMissionPort.localSpin_hermitian _ _).eq,
    mul_assoc]


theorem observation_B_5 (n : ℕ) (Ht : Op n) (hHt : Ht.IsHermitian) (γ : ℝ → ℝ) :
    (∀ U : Matrix.specialUnitaryGroup Bool ℂ,
      Ht * tensorPow n (U : Matrix Bool Bool ℂ) = tensorPow n (U : Matrix Bool Bool ℂ) * Ht →
      ∀ i : Fin n, ∀ X : Op n,
        daviesGen hHt γ (fun α : Fin 3 => spinAt i α) (Delta (U : Matrix Bool Bool ℂ) 1 X) =
          Delta (U : Matrix Bool Bool ℂ) 1 (daviesGen hHt γ (fun α : Fin 3 => spinAt i α) X)) ∧
    (∀ σ : Equiv.Perm (Fin n), Ht * permU σ = permU σ * Ht →
      ∀ S : Matrix Bool Bool ℂ, ∀ X : Op n,
        daviesGen hHt γ (fun i : Fin n => siteOp i S) (Delta 1 σ X) =
          Delta 1 σ (daviesGen hHt γ (fun i : Fin n => siteOp i S) X)) ∧
    (∀ U : Matrix.specialUnitaryGroup Bool ℂ,
      Ht * tensorPow n (U : Matrix Bool Bool ℂ) = tensorPow n (U : Matrix Bool Bool ℂ) * Ht →
      ∀ X : Op n,
        daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2)
            (Delta (U : Matrix Bool Bool ℂ) 1 X) =
          Delta (U : Matrix Bool Bool ℂ) 1
            (daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2) X)) ∧
    (∀ σ : Equiv.Perm (Fin n), Ht * permU σ = permU σ * Ht →
      ∀ X : Op n,
        daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2) (Delta 1 σ X) =
          Delta 1 σ (daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2) X)) := by
  have rot (U : Matrix.specialUnitaryGroup Bool ℂ) {J : Type} [Fintype J] (A : J → Op n)
      (hHR : Commute Ht (tensorPow n U.val)) (hT : ∀ Y, jumpTwirl A (Delta U.val 1 Y) =
        Delta U.val 1 (jumpTwirl A Y)) (X : Op n) :
      daviesGen hHt γ A (Delta U.val 1 X) = Delta U.val 1 (daviesGen hHt γ A X) := by
    let Q : Matrix.unitaryGroup (Fin n → Bool) ℂ := ⟨tensorPow n U.val, tensorPow_unitary _ U.property.1⟩
    have hperm : permU (1 : Equiv.Perm (Fin n)) = 1 := by
      ext x y
      simp [permU, Matrix.one_apply, funext_iff]
    simpa only [Delta, conjMap, LinearMap.coe_mk, AddHom.coe_mk, hperm, mul_one] using
      unitary_davies_covariance Q hHt γ A hHR
        (fun Y ↦ by simpa only [Delta, conjMap, LinearMap.coe_mk, AddHom.coe_mk, hperm, mul_one] using hT Y) X
  have perm (π : Equiv.Perm (Fin n)) {J : Type} [Fintype J] (A : J → Op n)
      (hHR : Commute Ht (permU π)) (hT : ∀ Y, jumpTwirl A (Delta 1 π Y) =
        Delta 1 π (jumpTwirl A Y)) (X : Op n) :
      daviesGen hHt γ A (Delta 1 π X) = Delta 1 π (daviesGen hHt γ A X) := by
    let Q : Matrix.unitaryGroup (Fin n → Bool) ℂ := ⟨permU π, permU_unitary π⟩
    simpa only [Delta, conjMap, LinearMap.coe_mk, AddHom.coe_mk, tensorPow_one, one_mul] using
      unitary_davies_covariance Q hHt γ A hHR
        (fun Y ↦ by simpa only [Delta, conjMap, LinearMap.coe_mk, AddHom.coe_mk, tensorPow_one, one_mul] using hT Y) X
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hH i
    apply rot U _ hH
    intro Y
    simp only [site_jump_eq, localPauliTwirl_covariant]
  · intro π hH S
    apply perm π _ hH
    intro Y
    simpa only [Delta, conjMap, LinearMap.coe_mk, AddHom.coe_mk, tensorPow_one, one_mul] using
      site_perm_gain π S Y
  · intro U hH
    apply rot U _ hH
    intro Y
    simp only [physical_jump_twirl, lemma_B_4]
  · intro π hH
    apply perm π _ hH
    intro Y
    simpa only [physical_jump_twirl] using! lemma_B_4 n 1 π Y

end DaviesPort.SiteCovariance

end

open Matrix MFHeisGibbs DaviesMFHeis

theorem solution (n : ℕ) (Ht : Op n) (hHt : Ht.IsHermitian) (γ : ℝ → ℝ) :
    (∀ U : Matrix.specialUnitaryGroup Bool ℂ,
      Ht * tensorPow n (U : Matrix Bool Bool ℂ) = tensorPow n (U : Matrix Bool Bool ℂ) * Ht →
      ∀ i : Fin n, ∀ X : Op n,
        daviesGen hHt γ (fun α : Fin 3 => spinAt i α) (Delta (U : Matrix Bool Bool ℂ) 1 X) =
          Delta (U : Matrix Bool Bool ℂ) 1 (daviesGen hHt γ (fun α : Fin 3 => spinAt i α) X)) ∧
    (∀ σ : Equiv.Perm (Fin n), Ht * permU σ = permU σ * Ht →
      ∀ S : Matrix Bool Bool ℂ, ∀ X : Op n,
        daviesGen hHt γ (fun i : Fin n => siteOp i S) (Delta 1 σ X) =
          Delta 1 σ (daviesGen hHt γ (fun i : Fin n => siteOp i S) X)) ∧
    (∀ U : Matrix.specialUnitaryGroup Bool ℂ,
      Ht * tensorPow n (U : Matrix Bool Bool ℂ) = tensorPow n (U : Matrix Bool Bool ℂ) * Ht →
      ∀ X : Op n,
        daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2)
            (Delta (U : Matrix Bool Bool ℂ) 1 X) =
          Delta (U : Matrix Bool Bool ℂ) 1
            (daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2) X)) ∧
    (∀ σ : Equiv.Perm (Fin n), Ht * permU σ = permU σ * Ht →
      ∀ X : Op n,
        daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2) (Delta 1 σ X) =
          Delta 1 σ (daviesGen hHt γ (fun p : Fin n × Fin 3 => spinAt p.1 p.2) X)) := DaviesPort.SiteCovariance.observation_B_5 n Ht hHt γ
