-- Prove2me | solution 1 for MFHeisGibbs.eq_27
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:13:12.150702+00:00
-- url     : https://prove2.me/submissions/02be42ac-bab2-4351-8249-e649baf2680d

/- Physical spectral-gap proof of arXiv:2607.21798 (Formal Papers, PaperLib and Tau Ceti, Apache 2.0). The mission model supplies the physical definitions. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing

noncomputable section
set_option maxHeartbeats 3200000

/-! GeneratorCoordinates -/
section
/-! Coordinate changes between the mission's eigendecomposition and the
spectral-calculus, energy-subtype formula used by the Formal Papers proof. -/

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

theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm

theorem daviesGen_action {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ)
    (β : ℝ) (X : Matrix d d ℂ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A X =
      ∑ w ∈ MFHeisGibbs.bohrFreqs hH, (min 1 (Real.exp (-β * w)) : ℝ) •
        ∑ j, let B := MFHeisGibbs.bohrComp hH (A j) w
             Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)) := by
  classical
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.metropolis, DaviesMFHeis.dissipator,
    LinearMap.sum_apply, mul_assoc, neg_mul, Complex.coe_smul]

end HeisenbergPort
end

/-! phase.CovarianceBlocks -/
section
open Matrix MFHeisGibbs DaviesMFHeis HeisenbergPort
namespace PhaseDiagram
variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]

/-- The polarized gain between two frequency sectors. The diagonal is the ordinary Davies gain. -/
noncomputable def pairedGain (A B : J → Matrix d d ℂ) (X : Matrix d d ℂ) := ∑ j, (A j)ᴴ * X * B j

private theorem spectral_pair_gain {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : J → Matrix d d ℂ)
    (ν μ : ℝ) (X : Matrix d d ℂ) :
    let D := fun w => ((specFinset hH).product (specFinset hH)).filter (fun p ↦ p.1 - p.2 = w)
    let P := specProj hH
    pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) X =
      ∑ q ∈ D μ, ∑ p ∈ D ν, (P p.2)ᴴ * jumpTwirl A ((P p.1)ᴴ * X * P q.1) * P q.2 := by
  classical
  intro D P
  have hc (j : J) (w : ℝ) : bohrComp hH (A j) w = ∑ p ∈ D w, P p.1 * A j * P p.2 := by
    simp only [D, P, Finset.sum_filter, bohrComp]
    exact (Finset.sum_product' _ _ _).symm
  simp only [pairedGain, jumpTwirl, hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

theorem frequency_pair_covariant (U : Matrix.unitaryGroup d ℂ) {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (A : J → Matrix d d ℂ) (hHU : Commute H U.val)
    (hT : ∀ Y, (Unitary.conjStarAlgAut ℂ _ U) (jumpTwirl A Y) = jumpTwirl A ((Unitary.conjStarAlgAut ℂ _ U) Y))
    (ν μ : ℝ) (X : Matrix d d ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ U
    φ (pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) X) =
      pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) (φ X) := by
  intro φ
  change ∀ Y, φ (jumpTwirl A Y) = jumpTwirl A (φ Y) at hT
  have hP (e : ℝ) : φ (specProj hH e) = specProj hH e := by
    change U.val * specProj hH e * U.valᴴ = _
    have h : Commute (specProj hH e) U.val := by rw [specProj_cfc]; exact hHU.cfc_real _
    rw [← h.eq, mul_assoc, (show U.val * U.valᴴ = 1 from U.property.2), mul_one]
  have hpstar (e : ℝ) : φ (specProj hH e)ᴴ = (specProj hH e)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [spectral_pair_gain, spectral_pair_gain, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]

end PhaseDiagram
end

/-! chain.TwirlCovariance -/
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

/-! variance.Collective -/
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

private theorem total_commutator (a b c : Fin 3)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) :
    Stot n a * Stot n b - Stot n b * Stot n a = Complex.I • Stot n c := by
  have localRel (i j : Fin n) :
      pauliAt i a * pauliAt j b - pauliAt j b * pauliAt i a =
      if i = j then (2 * Complex.I) • pauliAt i c else 0 := by
    change siteOp i _ * siteOp j _ - siteOp j _ * siteOp i _ = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, siteOp_mul, siteOp_mul]
      ext x y
      have hxy := congrFun (congrFun h (x i)) (y i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
      simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · rw [if_neg he, sub_eq_zero]
      exact (siteOp_commute he _ _).eq
  have hsum : (∑ i, pauliAt i a) * (∑ j, pauliAt j b) -
      (∑ j, pauliAt j b) * (∑ i, pauliAt i a) = (2 * Complex.I) • ∑ i : Fin n, pauliAt i c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ pauliAt i a * pauliAt j b)]
    simp only [← Finset.sum_sub_distrib, localRel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hsum, smul_smul]
  congr 1
  ring

/-- The three commutators of the physical half-Pauli total spins. -/
theorem Stot_commutators (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    X * Y - Y * X = Complex.I • Z ∧ Y * Z - Z * Y = Complex.I • X ∧
      Z * X - X * Z = Complex.I • Y := by
  dsimp only
  refine ⟨total_commutator _ _ _ ?_, total_commutator _ _ _ ?_, total_commutator _ _ _ ?_⟩
  all_goals ext x y; cases x <;> cases y <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring

end DaviesPort
end

/-! variational.LocalMagnetization -/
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

private theorem local_commutator (i : Fin n) (a b : Fin 3) (z : ℂ)
    (h : pauli a * pauli 2 - pauli 2 * pauli a = (2 * z) • pauli b) :
    spinAt i a * Stot n 2 - Stot n 2 * spinAt i a = z • spinAt i b := by
  have hsame : pauliAt i a * pauliAt i 2 - pauliAt i 2 * pauliAt i a =
      (2 * z) • pauliAt i b := by
    change siteOp i _ * siteOp i _ - siteOp i _ * siteOp i _ = _
    rw [DaviesPort.siteOp_mul, DaviesPort.siteOp_mul]
    ext x y
    have hxy := congrFun (congrFun h (x i)) (y i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
    simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp_all
  have hsum : ∑ j, (pauliAt i a * pauliAt j 2 - pauliAt j 2 * pauliAt i a) =
      (2 * z) • pauliAt i b := by
    rw [Finset.sum_eq_single i]
    · exact hsame
    · intro j _ hji
      exact sub_eq_zero.mpr (DaviesPort.siteOp_commute hji.symm _ _).eq
    · simp
  simp only [spinAt_eq_half, Stot, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← smul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hsum, smul_smul]
  congr 1
  ring

/-- At a single site the two transverse spins rotate into each other and the
longitudinal spin commutes with the total magnetization. -/
theorem local_magnetization_commutators (i : Fin n) :
    spinAt i 0 * Stot n 2 - Stot n 2 * spinAt i 0 = (-Complex.I) • spinAt i 1 ∧
    spinAt i 1 * Stot n 2 - Stot n 2 * spinAt i 1 = Complex.I • spinAt i 0 ∧
    spinAt i 2 * Stot n 2 - Stot n 2 * spinAt i 2 = 0 := by
  refine ⟨local_commutator i 0 1 (-Complex.I) ?_, local_commutator i 1 0 Complex.I ?_, ?_⟩
  · ext x y; cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc]
  · ext x y; cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring
  · simpa using local_commutator i 2 2 0 (by simp)

end DaviesMissionPort
end

/-! chain.SpinSymmetry -/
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

/-! phase.WeightedCovariance -/
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.SpinSymmetry DaviesPort.TwirlCovariance
namespace PhaseDiagram
variable {n : ℕ}

abbrev PhaseCovariant (T : Module.End ℂ (Op n)) : Prop := ∀ (g : Matrix.specialUnitaryGroup Bool ℂ)
    (π : Equiv.Perm (Fin n)) (X : Op n), T (Delta g.val π X) = Delta g.val π (T X)

private abbrev atom (n : ℕ) (j : Fin n × Fin 3) : Op n := pauliAt j.1 j.2

private theorem raw_gain (X : Op n) : jumpTwirl (atom n) X = (4:ℂ) • pauliTwirl n X := by
  simp only [atom, jumpTwirl, Fintype.sum_prod_type, pauliTwirl, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Finset.smul_sum,
    DaviesMissionPort.spinAt_eq_half, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (pauliAt_isHermitian _ _).eq, mul_assoc]
  norm_num

theorem pauli_gain_covariant (g : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) (X : Op n) :
    jumpTwirl (atom n) (Delta g.val π X) = Delta g.val π (jumpTwirl (atom n) X) := by
  rw [raw_gain, raw_gain, map_smul, lemma_B_4]

/-- Frequency-pair coefficients can be complex and need no symmetry for covariance. -/
noncomputable def frequencyTransition (k : ℝ → ℝ → ℂ) (n : ℕ) : Module.End ℂ (Op n) :=
  ∑ j : Fin n × Fin 3, ∑ ν ∈ bohr n, ∑ μ ∈ bohr n,
    k ν μ • conjMap (sig j.1 j.2 ν)ᴴ (sig j.1 j.2 μ)

private theorem frequency_apply (k : ℝ → ℝ → ℂ) (X : Op n) : frequencyTransition k n X =
    ∑ ν ∈ bohr n, ∑ μ ∈ bohr n, k ν μ • pairedGain
      (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) X := by
  simp only [frequencyTransition, LinearMap.sum_apply, LinearMap.smul_apply, pairedGain, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm

theorem fixed_pair_gain_covariant (g : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n))
    (ν μ : ℝ) (X : Op n) :
    pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) (Delta g.val π X) =
      Delta g.val π (pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) X) := by
  let U := symmetryRep n (g,π)
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have base (Y : Op n) : φ (jumpTwirl (atom n) Y) = jumpTwirl (atom n) (φ Y) :=
    (pauli_gain_covariant g π Y).symm
  exact (frequency_pair_covariant U (Hn_isHermitian n) (atom n) (Hn_commutes _ _) base ν μ X).symm

theorem frequency_transition_covariant (k : ℝ → ℝ → ℂ) (n : ℕ) : PhaseCovariant (frequencyTransition k n) := by
  intro g π X
  simp only [frequency_apply, map_sum, map_smul, fixed_pair_gain_covariant]

theorem coherent_transition (h : ℝ → ℂ) : transC h n = frequencyTransition (fun ν μ => star (h ν) * h μ) n := by
  classical
  ext1 X
  simp only [transC, frequencyTransition, Fintype.sum_prod_type, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro a _
  change (sigFilter h i a)ᴴ * X * sigFilter h i a = _
  simp only [sigFilter, bohrFilter, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sig, bohr, conjMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  simp only [mul_comm (h _) (star (h _))]

theorem davies_transition (h : ℝ → ℝ) : transD h n = frequencyTransition (fun ν μ => if μ = ν then (h ν : ℂ) else 0) n := by
  classical
  simp only [transD, frequencyTransition, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro ν hν
  rw [Finset.sum_eq_single ν]
  · simp [sandwich]
  · intro μ _ hμ; simp [hμ]
  · exact fun h => (h hν).elim

theorem oft_transition (β s : ℝ) (f : ℝ → ℂ) :
    transF β s f n = frequencyTransition (fun ν μ => (oftKernel β s f ν μ : ℂ)) n := by
  simp only [transF, frequencyTransition, Fintype.sum_prod_type]

theorem lindblad_covariant (T : Module.End ℂ (Op n)) (h : PhaseCovariant T) : PhaseCovariant (lindbladOf T) := by
  intro g π X
  let U := symmetryRep n (g,π)
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have hs (Y : Op n) : T (φ Y) = φ (T Y) := h _ _ _
  have ho := hs 1
  rw [map_one] at ho
  change T (φ X) - (1/2 : ℂ) • (T 1 * φ X + φ X * T 1) = φ (T X - (1/2 : ℂ) • (T 1 * X + X * T 1))
  rw [map_sub, map_smul, map_add, map_mul, map_mul, ← ho, hs]

end PhaseDiagram
end

/-! phase.InvariantSectors -/
section
namespace MFHeisGibbs

open Matrix DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry DaviesMissionPort

theorem rotation_sector_commutes {n : ℕ} : Rn n ⊆ commH n := by
  intro X hX
  change Commute X ((-(n : ℂ)⁻¹) • ∑ a : Fin 3, Stot n a * Stot n a)
  apply Commute.smul_right
  apply Commute.sum_right
  intro a _
  exact (show Commute X (Stot n a) from hX a).mul_right (hX a)

theorem permutation_sector_commutes {n : ℕ} : Pn n ⊆ commH n := by
  intro X hX
  change Commute X ((-(n : ℂ)⁻¹) • S2tot n)
  apply Commute.smul_right
  have spinsum (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
    simp only [Stot, spinAt_eq_half, Finset.smul_sum]
  have pairs : S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
    simp only [S2tot, ← spinsum, Fintype.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [pair_spin hij.ne]
    exact ((show Commute X (swapOp i j) from hX i j hij).smul_right _).sub_right ((Commute.one_right _).smul_right _)
  · simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin hji.ne', show swapOp i j = swapOp j i by rw [swapOp, swapOp, Equiv.swap_comm]]
    exact ((show Commute X (swapOp j i) from hX j i hji).smul_right _).sub_right ((Commute.one_right _).smul_right _)

end MFHeisGibbs
end

/-! phase.CovariantRates -/
section
open Matrix MFHeisGibbs DaviesPort.SpinSymmetry
namespace PhaseDiagram
variable {n : ℕ}

/-- A permutation-covariant map sends the identity to an operator commuting with the mean-field Hamiltonian. -/
theorem covariant_rate_commutes (T : Op n → Op n)
    (h : ∀ (π : Equiv.Perm (Fin n)) X, T (Delta 1 π X) = Delta 1 π (T X)) : Commute (Hn n) (T 1) := by
  apply Commute.symm
  apply permutation_sector_commutes
  intro i j _
  let P := permU (Equiv.swap i j)
  have hu := permU_unitary (Equiv.swap i j)
  have h1 : P * Pᴴ = 1 := hu.2
  have h2 : Pᴴ * P = 1 := hu.1
  have e := h (Equiv.swap i j) 1
  change T ((tensorPow n 1 * P) * 1 * (tensorPow n 1 * P)ᴴ) = (tensorPow n 1 * P) * T 1 * (tensorPow n 1 * P)ᴴ at e
  rw [tensorPow_one, one_mul, mul_one, h1] at e
  change T 1 * P = P * T 1
  simpa [mul_assoc, h2] using congrArg (· * P) e

/-- A fixed off-diagonal pair is already permutation invariant before weighting. -/
theorem fixed_pair_rate_commutes (n : ℕ) (u v : ℝ) :
    Commute (Hn n) (∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v) := by
  let T := pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 u) (fun j : Fin n × Fin 3 => sig j.1 j.2 v)
  have h := covariant_rate_commutes T fun π X => fixed_pair_gain_covariant (1 : Matrix.specialUnitaryGroup Bool ℂ) π u v X
  simpa [T, pairedGain, Fintype.sum_prod_type] using h

end PhaseDiagram
end

/-! variational.KMS -/
section
/-! # Faithfulness of the mission's KMS inner product

At every finite inverse temperature the weight in the KMS inner product is
strictly positive. Its square root embeds the inner product into the
Hilbert–Schmidt inner product by sandwiching observables on both sides. -/

namespace DaviesMissionPort

open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

/-- Positive partition function of the mission's concrete Hamiltonian. -/
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1

/-- Every real power of the Gibbs density is positive definite. -/
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)

/-- Core for the KMS inner product using precisely the platform's trace formula. -/
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }

end DaviesMissionPort
end

/-! Papers.arxiv_2607_21798.EnergyNormalization -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Energy conventions in the mean-field Heisenberg model

The energies in Appendix A.3.3 refer to the Hamiltonian in Eq. (1.1). Section 2
uses a shifted and rescaled energy. The following identities compare their Gibbs
weights and the Metropolis factors in Definition 2.5 on common spin sectors.
-/

namespace Papers.arxiv_2607_21798

section

/-- Energy in a spin-`s` sector from the last display of Appendix A.3.3. -/
noncomputable def pairEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  3 / 8 - s * (s + 1) / (2 * (n : ℕ))

/-- Shifted and rescaled energy in Proposition 2.3 and Remark 2.4. -/
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)

/-- Formula for the working sector energy. -/
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl

/-- Working energy gap between adjacent spin sectors. -/
theorem workingEnergy_sub_succ (n : ℕ+) (s : ℝ) :
    workingEnergy n s - workingEnergy n (s + 1) = 2 * (s + 1) / (n : ℕ) := by
  simp only [workingEnergy]
  ring

/-- Exact relation between the sector energy conventions. -/
theorem pairEnergy_eq (n : ℕ+) (s : ℝ) :
    pairEnergy n s = 3 / 8 + workingEnergy n s / 2 := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  unfold pairEnergy workingEnergy
  field_simp
  ring

/-- The additive shift disappears from a Bohr frequency. -/
theorem pairEnergy_sub (n : ℕ+) (s t : ℝ) :
    pairEnergy n s - pairEnergy n t = (workingEnergy n s - workingEnergy n t) / 2 := by
  rw [pairEnergy_eq, pairEnergy_eq]
  ring

/-- The unnormalized Gibbs weights differ by a sector-independent factor at matched temperatures. -/
theorem pairEnergy_boltzmann (n : ℕ+) (β s : ℝ) :
    Real.exp (-β * pairEnergy n s) =
      Real.exp (-β * (3 / 8)) * Real.exp (-(β / 2) * workingEnergy n s) := by
  rw [← Real.exp_add, pairEnergy_eq]
  congr 1
  ring

/-- Equality of each Metropolis coefficient after matching the inverse temperatures. -/
theorem pairEnergy_metropolis (n : ℕ+) (β s t : ℝ) :
    min 1 (Real.exp (-β * (pairEnergy n s - pairEnergy n t))) =
      min 1 (Real.exp (-(β / 2) * (workingEnergy n s - workingEnergy n t))) := by
  rw [pairEnergy_sub]
  ring_nf

/-- For two qubits the spin-zero to spin-one level spacing distinguishes the conventions. -/
theorem two_qubit_level_spacings :
    pairEnergy 2 0 - pairEnergy 2 1 = 1 / 2 ∧ workingEnergy 2 0 - workingEnergy 2 1 = 1 := by
  norm_num [pairEnergy, workingEnergy]

end

end Papers.arxiv_2607_21798
end

/-! Papers.arxiv_2607_21798.SpinBohr -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Bohr components under the two Hamiltonian conventions

The calculations use the same spin-space projectors on both sides, as in Proposition 2.3
and Appendix A.3.3. They apply to any family of matrices assigned to those sectors. In
particular, the regrouping of degenerate Bohr frequencies does not require a simple spectrum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

/-- Distinct differences of sector energies. An ordered pair indexes target then source. -/
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)

/-- The component of a jump at a given Bohr frequency in a spin-sector decomposition. -/
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0

/-- Definition 2.5 evaluated using sector energies and projectors, including the loss term. -/
noncomputable def sectorDavies (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ ω ∈ sectorFrequencies energy, (min 1 (Real.exp (-β * ω)) : ℝ) •
    ∑ k, let B := sectorComponent energy P (J k) ω
         Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))

/-- Passing to Eq. (1.1) halves the set of distinct working frequencies bijectively. -/
theorem sectorFrequencies_pair (n : ℕ+) (s : ι → ℝ) :
    sectorFrequencies (pairEnergy n ∘ s) =
      (sectorFrequencies (workingEnergy n ∘ s)).image (· / 2) := by
  unfold sectorFrequencies
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p _
  exact pairEnergy_sub n _ _

/-- The jumps have identical components at corresponding frequencies. -/
theorem sectorComponent_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) :
    sectorComponent (pairEnergy n ∘ s) P J (ω / 2) =
      sectorComponent (workingEnergy n ∘ s) P J ω := by
  have half_eq (x y : ℝ) : x / 2 = y / 2 ↔ x = y := by constructor <;> intro h <;> linarith
  simp only [sectorComponent, Function.comp_apply, pairEnergy_sub, half_eq]

/-- With the common spectral projectors, Eq. (1.1) at `β` and the working Hamiltonian at
`β/2` give exactly the same Heisenberg-picture Davies map on each observable. -/
theorem sectorDavies_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    sectorDavies (pairEnergy n ∘ s) P J β X =
      sectorDavies (workingEnergy n ∘ s) P J (β / 2) X := by
  unfold sectorDavies
  rw [sectorFrequencies_pair, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro ω _
    simp only [sectorComponent_pair, show -β * (ω / 2) = -(β / 2) * ω by ring]
  · intro x _ y _ h
    linarith [show x / 2 = y / 2 from h]

/-- Frequency filtering is complex-linear in the jump operator. -/
theorem sectorComponent_sum_smul (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (z : a → ℂ) (J : a → Matrix d d ℂ) (ω : ℝ) :
    sectorComponent energy P (∑ k, z k • J k) ω =
      ∑ k, z k • sectorComponent energy P (J k) ω := by
  classical
  simp only [sectorComponent, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : energy p.1 - energy p.2 = ω
  · simp [hp, Finset.mul_sum, Finset.sum_mul]
  · simp [hp]

private theorem sandwich_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (J : a → Matrix d d ℂ) (X : Matrix d d ℂ) :
    ∑ k, (∑ b, U k b • J b)ᴴ * X * (∑ b, U k b • J b) = ∑ b, (J b)ᴴ * X * J b := by
  classical
  have hU (b c : a) : ∑ k, U k b * (starRingEnd ℂ) (U k c) = if c = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose, mul_comm] using
      congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) c) b
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  calc
    _ = ∑ c, (if c = b then (1 : ℂ) else 0) • ((J c)ᴴ * X * J b) := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z : ℂ ↦ z • ((J c)ᴴ * X * J b)) (hU b c)
    _ = _ := by simp [ite_smul]

/-- Lemma E.1. A unitary rotation of the jump labels preserves the full Davies generator. -/
theorem sectorDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (energy : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    sectorDavies energy P (fun k ↦ ∑ b, U k b • J b) β X = sectorDavies energy P J β X := by
  classical
  unfold sectorDavies
  apply Finset.sum_congr rfl
  intro ω _
  apply congrArg (fun M : Matrix d d ℂ ↦ (min 1 (Real.exp (-β * ω)) : ℝ) • M)
  simp only [sectorComponent_sum_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  let T := fun b ↦ sectorComponent energy P (J b) ω
  have h := sandwich_unitary U T (1 : Matrix d d ℂ)
  simp only [mul_one] at h
  have hx := sandwich_unitary U T X
  exact congrArg₂ (· - ·) hx
    (congrArg (fun M : Matrix d d ℂ ↦ (1 / 2 : ℂ) • (M * X + X * M)) h)

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesSymmetry -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Covariance of the frequency-resolved Davies generator

Appendix B, Proposition B.2, expands the gain term through the unfiltered jump twirl.
This argument keeps all ordered pairs at a given frequency, including resonances.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

private abbrev Papers_arxiv_2607_21798_DaviesSymmetry_Mat (d : Type*) := Matrix d d ℂ

private theorem gain_expansion (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    let D := (Finset.univ : Finset (ι × ι)).filter (fun p ↦ E p.1 - E p.2 = ω)
    ∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω =
      ∑ q ∈ D, ∑ p ∈ D, (P p.2)ᴴ * (∑ k, (J k)ᴴ * ((P p.1)ᴴ * X * P q.1) * J k) * P q.2 := by
  classical
  intro D
  have hc (k : a) : sectorComponent E P (J k) ω = ∑ p ∈ D, P p.1 * J k * P p.2 := by
    simp only [D, Finset.sum_filter, sectorComponent]
  simp only [hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

private theorem gain_covariant (φ : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d ≃⋆ₐ[ℂ] Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    φ (∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω) =
      ∑ k, (sectorComponent E P (J k) ω)ᴴ * φ X * sectorComponent E P (J k) ω := by
  have hpstar (i : ι) : φ (P i)ᴴ = (P i)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [gain_expansion, gain_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]

/-- Proposition B.2 in a common spectral resolution. If conjugation fixes each sector projector
and commutes with the jump twirl, it commutes with every term of the Davies generator. -/
theorem sectorDavies_covariant (φ : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix d d ℂ)
    (E : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ)
    (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Matrix d d ℂ, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (β : ℝ) (X : Matrix d d ℂ) :
    φ (sectorDavies E P J β X) = sectorDavies E P J β (φ X) := by
  classical
  unfold sectorDavies
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hgain := gain_covariant φ E P J hP hT ω X
  have hloss := gain_covariant φ E P J hP hT ω 1
  simp only [map_one, mul_one] at hloss
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [← algebraMap_smul ℂ (min 1 (Real.exp (-β * ω))), map_smul]
  simp only [map_sub, map_smul, map_add, map_mul, hgain, hloss, algebraMap_smul]

end Papers.arxiv_2607_21798
end
end

/-! variational.SpectralCalculus -/
section
/-
Includes results of the Tau Ceti contributors, Copyright (c) 2026, and PaperLib.
Released under the Apache 2.0 license.
-/
/-! # Spectral projector facts needed by the finite Davies generator

The trace and functional-calculus multiplication formulas are from TauCeti's
`Analysis.Matrix.FunctionalCalculus`. Projector absorption and resolution of
the identity are from PaperLib's `Analysis.Matrix.MatrixPinching.Pinching`.
-/

section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

/-- Multiplying the functional calculus by its Hermitian matrix on the right multiplies the
scalar function by the identity. -/
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

end Matrix

namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Spectral projector $P_A(\mu) = \mathbf{1}_{\{\mu\}}(A)$ of a square matrix $A$ onto its
$\mu$-eigenspace, defined via the real continuous functional calculus. When $A$ is not Hermitian or
$\mu \notin \mathrm{spec}_{\mathbb{R}}(A)$, this evaluates to $0$. -/
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A

/-- Definitional unfolding of `PaperLib.Matrix.eigenspaceProj` via `cfc`. -/
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl

/-- Spectral projections are Hermitian. -/
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian

/-- Conjugate-transpose invariance $(P_A(\mu))^* = P_A(\mu)$ of the spectral projector. -/
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq

/-- If $X$ commutes with $A$, then $X$ commutes with every spectral projector $P_A(\mu)$. -/
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _

/-- Left eigenvalue absorption $A P_A(\mu) = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Right eigenvalue absorption $P_A(\mu) A = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Every Hermitian matrix $A$ commutes with its spectral projectors $P_A(\mu)$. -/
theorem IsHermitian.commute_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    Commute A (eigenspaceProj A μ) := by
  rw [commute_iff_eq, IsHermitian.mul_eigenspaceProj hA, IsHermitian.eigenspaceProj_mul hA]

/-- Resolution of the identity over any finite superset $s \supseteq \mathrm{spec}_{\mathbb{R}}(A)$
for a Hermitian matrix $A$. -/
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))

end PaperLib.Matrix
end
end

/-! Papers.arxiv_2607_21798.DaviesGenerator -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The Davies generator of a Hermitian matrix

The finite set of distinct energies and the canonical spectral projections implement
Definition 2.5 without any choice of basis within a degenerate eigenspace.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- The set of distinct energies of a Hamiltonian. -/
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues

/-- The energy labels used in the frequency sum are precisely the real spectrum. -/
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]

/-- The spectral projections in Definition 2.5 resolve the identity. -/
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge

/-- The Heisenberg-picture Davies generator with the Metropolis rates specified in Section 2. -/
noncomputable def hamiltonianDavies (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorDavies (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H (μ : ℝ)) J β X

/-- The Davies generator as a complex-linear operator on observables. -/
noncomputable def daviesLinearMap (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun := hamiltonianDavies H hH J β
  map_add' X Y := by
    unfold hamiltonianDavies sectorDavies
    simp only [mul_add, add_mul, smul_add, add_add_add_comm, add_sub_add_comm,
      Finset.sum_add_distrib]
  map_smul' c X := by
    unfold hamiltonianDavies sectorDavies
    simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm _ c,
      ← smul_sub, Finset.smul_sum]

/-- Evaluation of the linear operator reproduces the frequency sum in Definition 2.5. -/
theorem daviesLinearMap_apply (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    daviesLinearMap H hH J β X = hamiltonianDavies H hH J β X := by
  unfold daviesLinearMap
  rfl

/-- The identity observable is fixed under the time evolution generated by Definition 2.5. -/
theorem hamiltonianDavies_one (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : hamiltonianDavies H hH J β 1 = 0 := by
  have h (B : Matrix d d ℂ) :
      Bᴴ * 1 * B - (1 / 2 : ℂ) • (Bᴴ * B * 1 + 1 * (Bᴴ * B)) = 0 := by
    rw [mul_one, mul_one, one_mul, ← two_smul ℂ, smul_smul]
    norm_num
  simp only [hamiltonianDavies, sectorDavies, h, Finset.sum_const_zero, smul_zero]

/-- At a zero Hamiltonian all jumps have the single frequency zero. -/
theorem hamiltonianDavies_zero_hamiltonian [Nonempty d] (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies 0 Matrix.isHermitian_zero J β X =
      ∑ k, ((J k)ᴴ * X * J k - (1 / 2 : ℂ) • ((J k)ᴴ * J k * X + X * ((J k)ᴴ * J k))) := by
  classical
  have hE : energyLevels (0 : Matrix d d ℂ) Matrix.isHermitian_zero = {0} := by
    rw [energyLevels, (Matrix.isHermitian_zero (n := d) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl]
    exact Finset.image_const Finset.univ_nonempty 0
  have hP : PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) 0 = 1 := by
    simpa [hE] using sum_energyLevel_projectors (0 : Matrix d d ℂ) Matrix.isHermitian_zero
  unfold hamiltonianDavies sectorDavies
  rw [hE]
  have hz (x : ({0} : Finset ℝ)) : (x : ℝ) = 0 := Finset.mem_singleton.mp x.property
  let _ : Unique ({0} : Finset ℝ) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩, uniq := fun x ↦ Subtype.ext (hz x) }
  have hf : sectorFrequencies (fun x : ({0} : Finset ℝ) ↦ (x : ℝ)) = {0} := by
    simp only [sectorFrequencies, hz, sub_self, Finset.image_const Finset.univ_nonempty]
  have hc (B : Matrix d d ℂ) : sectorComponent (fun x : ({0} : Finset ℝ) ↦ (x : ℝ))
      (fun x ↦ PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) x.val) B 0 = B := by
    simp [sectorComponent, hz, hP]
  rw [hf, Finset.sum_singleton]
  simp only [hc, mul_zero, Real.exp_zero, min_self, one_smul]

/-- Lemma E.1 for the actual spectral resolution of an arbitrary Hermitian Hamiltonian. -/
theorem hamiltonianDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies H hH (fun k ↦ ∑ b, U k b • J b) β X = hamiltonianDavies H hH J β X :=
  sectorDavies_unitary U _ _ _ _ _

/-- Proposition B.2. Each unitary symmetry of the Hamiltonian and the jump twirl intertwines
its Davies map. Applying the statement to each representative gives the group version. -/
theorem hamiltonianDavies_covariant (U : Matrix.unitaryGroup d ℂ) (H : Matrix d d ℂ)
    (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ) (hU : Commute H U.val)
    (hT : ∀ Y : Matrix d d ℂ,
      U.val * (∑ k, (J k)ᴴ * Y * J k) * U.valᴴ = ∑ k, (J k)ᴴ * (U.val * Y * U.valᴴ) * J k)
    (X : Matrix d d ℂ) :
    U.val * hamiltonianDavies H hH J β X * U.valᴴ =
      hamiltonianDavies H hH J β (U.val * X * U.valᴴ) := by
  unfold hamiltonianDavies
  apply sectorDavies_covariant (Unitary.conjStarAlgAut ℂ _ U) _ _ _ _ hT
  intro μ
  change U.val * PaperLib.Matrix.eigenspaceProj H (μ : ℝ) * U.valᴴ = _
  rw [← (PaperLib.Matrix.commute_eigenspaceProj_of_commute hU (μ : ℝ)).eq, mul_assoc]
  have hu : U.val * U.valᴴ = 1 := U.property.2
  rw [hu, mul_one]

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.ThermalBohr -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Gibbs weights and Bohr components

The positive exponential of the Hamiltonian weights the KMS pairing. Frequency filtering
preserves the modular commutation law even if several pairs of energies have the same gap.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- The unnormalized positive Gibbs weight obtained by real functional calculus. -/
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H

/-- The trace partition function, counting energy multiplicities. -/
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re

/-- The normalized Gibbs density at inverse temperature β. -/
noncomputable def thermalDensity (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  (thermalPartition H β)⁻¹ • thermalWeight H β

/-- The KMS pairing with the Gibbs state. The two half weights together supply one
partition function in the denominator. -/
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β

/-- A positive-size Hilbert space has strictly positive partition function. -/
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Hermiticity of the Gibbs weight. -/
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)

/-- Thermal weights add their inverse temperatures under multiplication. -/
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private theorem thermalWeight_mul_projector (H : Matrix d d ℂ) (β μ : ℝ) :
    thermalWeight H β * PaperLib.Matrix.eigenspaceProj H μ =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  rw [thermalWeight, PaperLib.Matrix.eigenspaceProj_def, ← cfc_mul _ _ H
    (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _),
    ← cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = μ <;> simp [hx]

private theorem projector_mul_thermalWeight (H : Matrix d d ℂ) (β μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj H μ * thermalWeight H β =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  have h := congrArg Matrix.conjTranspose (thermalWeight_mul_projector H β μ)
  simpa only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H β).eq,
    PaperLib.Matrix.eigenspaceProj_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial] using h

/-- In a Bohr component the left and right energy differ by exactly ω. -/
theorem thermalWeight_mul_component (H : Matrix d d ℂ) (hH : H.IsHermitian) (β ω : ℝ)
    (J : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    thermalWeight H β * sectorComponent E P J ω =
      Real.exp (-β * ω) • (sectorComponent E P J ω * thermalWeight H β) := by
  intro E P
  unfold sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · change (p.1 : ℝ) - (p.2 : ℝ) = ω at h
    simp only [P, ← mul_assoc, thermalWeight_mul_projector, Matrix.smul_mul]
    rw [mul_assoc _ _ (thermalWeight H β), projector_mul_thermalWeight, Matrix.mul_smul, smul_smul]
    rw [← Real.exp_add, ← h]
    congr 2
    ring
  · simp

/-- Negation preserves the finite set of Bohr frequencies. -/
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith

omit [DecidableEq d] in
/-- Taking an adjoint reverses the energy difference in a filtered jump. -/
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.BohrOrthogonality -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Orthogonal frequency decomposition

Frequency components add back to the original observable and are mutually orthogonal in
the thermal KMS pairing. These facts refer to the whole component at each distinct frequency.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Frequency projection for an arbitrary observable, using the full Hamiltonian eigenspaces. -/
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω

/-- All distinct differences between energy levels of a Hermitian Hamiltonian. -/
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))

/-- The sum of all Bohr components is the original operator. -/
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]

/-- Filtering an observable at frequency ω produces an eigenoperator of the commutator
with H, with eigenvalue ω. -/
theorem hamiltonian_commutator_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (X : Matrix d d ℂ) :
    H * bohrComponent H hH ω X - bohrComponent H hH ω X * H = ω • bohrComponent H hH ω X := by
  unfold bohrComponent sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rw [← mul_assoc, ← mul_assoc, PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hH,
      mul_assoc _ _ H, PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    exact congrArg (· • _) (by exact_mod_cast h : ((p.1 : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) = (ω : ℂ))
  · simp

private theorem kms_commutator_symm (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    gibbsKMS H β (H * X - X * H) Y = gibbsKMS H β X (H * Y - Y * H) := by
  let R := thermalWeight H (β / 2)
  have hc : Commute R H := by
    unfold R thermalWeight
    exact (Commute.refl H).cfc_real _
  unfold gibbsKMS
  congr 1
  change (R * (H * X - X * H)ᴴ * R * Y).trace = (R * Xᴴ * R * (H * Y - Y * H)).trace
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq, mul_sub, sub_mul,
    Matrix.trace_sub, mul_assoc]
  congr 1
  · rw [← mul_assoc H R, ← hc.eq, mul_assoc]
  · calc
      _ = (H * (R * (Xᴴ * (R * Y)))).trace := by
        rw [← mul_assoc R H, hc.eq, mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm H]; simp only [mul_assoc]

/-- Eigenspaces of the Hamiltonian commutator at distinct frequencies are KMS orthogonal. -/
theorem gibbsKMS_orthogonal_of_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ)
    (hX : H * X - X * H = ω • X) (hY : H * Y - Y * H = ν • Y) :
    gibbsKMS H β X Y = 0 := by
  have h := kms_commutator_symm H hH β X Y
  rw [hX, hY] at h
  let g := gibbsKMS H β X Y
  have hh : (ω : ℂ) * g = (ν : ℂ) * g := by
    simpa only [g, gibbsKMS, Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_div_assoc] using h
  exact (mul_eq_zero.mp (show ((ω : ℂ) - ν) * g = 0 by rw [sub_mul, hh, sub_self])).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

/-- Different Bohr frequencies are perpendicular in the physical KMS inner product. -/
theorem gibbsKMS_bohrComponent_orthogonal (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ) :
    gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ν Y) = 0 :=
  gibbsKMS_orthogonal_of_commutator H hH β hne _ _
    (hamiltonian_commutator_bohrComponent ..) (hamiltonian_commutator_bohrComponent ..)

/-- The weighted sum of square norms with unit weights is the original KMS square norm. -/
theorem gibbsKMS_bohrComponent_sum (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ω Y) =
      gibbsKMS H β X Y := by
  classical
  conv_rhs => rw [← sum_bohrComponent H hH X, ← sum_bohrComponent H hH Y]
  simp only [gibbsKMS, Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  symm
  apply Finset.sum_eq_single ω
  · intro ν _ hne
    exact gibbsKMS_bohrComponent_orthogonal H hH β hne.symm X Y
  · exact fun h ↦ (h hω).elim

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesDivergence -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The adjoint-pairing condition in Lemma 2.6

Left and right multiplication have different KMS adjoints on a frequency component.
Relabeling the second contribution pairs the jump with its adjoint at the opposite
frequency. This is the step that requires symmetry of the jump data.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d]

private abbrev Papers_arxiv_2607_21798_DaviesDivergence_Mat (d : Type*) := Matrix d d ℂ

private def Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (R * Xᴴ * R * Y).trace

private theorem Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_sub_left (R X Y Z : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R (X - Y) Z = Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X Z - Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R Y Z := by
  simp only [Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]

private theorem Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_left (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R (B * X) Y = (r : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Bᴴ * Y) := by
  unfold Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]

private theorem Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_right (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R (X * B) Y = (t : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Y * Bᴴ) := by
  unfold Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]

private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
private noncomputable def evenRate (β ω : ℝ) : ℝ := Real.exp (-β * |ω| / 2)

private theorem rate_factor {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (-β * ω / 2) = rate β ω := by
  unfold evenRate rate
  rcases le_total 0 ω with hω | hω
  · rw [abs_of_nonneg hω, ← Real.exp_add,
      min_eq_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hω))]
    congr 1
    ring
  · rw [abs_of_nonpos hω, ← Real.exp_add,
      min_eq_left (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) hω))]
    convert Real.exp_zero using 2; ring

private theorem rate_factor_reverse {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (β * ω / 2) = rate β (-ω) := by
  simpa [evenRate] using rate_factor hβ (-ω)

private def Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (Y * B - B * Y) * Bᴴ

private theorem Papers_arxiv_2607_21798_DaviesDivergence_trace_adjoint_pair (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenRate β ω : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (rate β ω : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm B Y) +
      (rate β (-ω) : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm B Y) := by
  rw [Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_sub_left, Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_left _ _ _ _ _ hl,
    Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, rate_factor hβ, rate_factor_reverse hβ]
  unfold Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl

private theorem Papers_arxiv_2607_21798_DaviesDivergence_trace_forward_add_reverse (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm B Y) + Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm Bᴴ Y) =
      -2 * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm B Y + Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [Papers_arxiv_2607_21798_DaviesDivergence_forwardTerm, Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

variable {ι a : Type*} [Fintype ι] [Fintype a]

private theorem Papers_arxiv_2607_21798_DaviesDivergence_sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (Papers_arxiv_2607_21798_DaviesDivergence_reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]

private theorem Papers_arxiv_2607_21798_DaviesDivergence_weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenRate β ω : ℂ) *
      Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (∑ ω ∈ sectorFrequencies E, rate β ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [Papers_arxiv_2607_21798_DaviesDivergence_trace_adjoint_pair R _ X Y hβ (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [Papers_arxiv_2607_21798_DaviesDivergence_sum_reversed_terms E B q hq R X Y β, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, Papers_arxiv_2607_21798_DaviesDivergence_trace_forward_add_reverse]
  simp only [Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [DecidableEq d]

/-- Lemma 2.6 with adjoint pairing of the jump labels. The bilinear identity specializes
to the Dirichlet form by taking the same observable twice. -/
theorem gibbsKMS_davies_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (Real.exp (-β * |ω| / 2) : ℂ) *
          gibbsKMS H β (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) := by
  intro E P B
  let R := thermalWeight H (β / 2)
  have hq (ω : ℝ) (k : a) : B (-ω) (q k) = (B ω k)ᴴ := by
    change sectorComponent E P (J (q k)) (-ω) = _
    rw [hJ]
    exact (sectorComponent_adjoint E P
      (fun μ ↦ PaperLib.Matrix.isHermitian_eigenspaceProj H μ.val) (J k) ω).symm
  have hl (ω : ℝ) (k : a) :
      (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ) := by
    have he := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β / 2) ω (J k))
    rw [show -(β / 2) * ω = -β * ω / 2 by ring] at he
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using he
  have hr (ω : ℝ) (k : a) :
      R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add]
    rw [show β * ω / 2 + -β * ω / 2 = 0 by ring, Real.exp_zero, one_smul]
  have h := Papers_arxiv_2607_21798_DaviesDivergence_weighted_commutator_sum E B q hq R X Y hβ hl hr
  change (∑ ω ∈ sectorFrequencies E, ∑ k, _ * _) =
    -2 * Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R X (hamiltonianDavies H hH J β Y) at h
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenRate β ω : ℂ) * (Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold Papers_arxiv_2607_21798_DaviesDivergence_sandwichTrace
  ring

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.GibbsGeometry -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The geometry of the physical KMS inner product

The half-density trace formula, faithfulness and invariance under Hamiltonian symmetries
are used throughout the paper. All matrix exponentials here are finite-dimensional.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The real functional calculus gives a positive Gibbs weight at every inverse temperature. -/
theorem thermalWeight_nonneg (H : Matrix d d ℂ) (β : ℝ) : 0 ≤ thermalWeight H β :=
  cfc_nonneg fun _ _ ↦ Real.exp_nonneg _

/-- The Hermitian Gibbs weight has a real trace equal to the partition function. -/
theorem trace_thermalWeight {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalWeight H β).trace = (thermalPartition H β : ℂ) := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) =
    (((∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re : ℝ) : ℂ)
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Normalization of the Gibbs state on a nonempty Hilbert space. -/
theorem trace_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalDensity H β).trace = 1 := by
  rw [thermalDensity, Matrix.trace_smul, Complex.real_smul, trace_thermalWeight hH,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (thermalPartition_pos hH β).ne', Complex.ofReal_one]

/-- The positive square root of the Gibbs density includes the square root of the partition
function in the denominator. -/
theorem sqrt_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    CFC.sqrt (thermalDensity H β) =
      (Real.sqrt (thermalPartition H β))⁻¹ • thermalWeight H (β / 2) := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, thermalWeight_mul, add_halves,
      ← mul_inv, Real.mul_self_sqrt (thermalPartition_pos hH β).le]
    rfl
  · exact smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (thermalWeight_nonneg _ _)

/-- The KMS pairing is exactly the original trace formula with two positive square roots. -/
theorem gibbsKMS_eq_trace_sqrt [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X Y =
      (CFC.sqrt (thermalDensity H β) * Xᴴ * CFC.sqrt (thermalDensity H β) * Y).trace := by
  simp only [sqrt_thermalDensity hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (thermalPartition_pos hH β).le]
  simp only [gibbsKMS, Complex.ofReal_inv, div_eq_inv_mul]

/-- The KMS matrix weight is invertible for every finite inverse temperature. -/
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint

/-- The square norm for the KMS form is the squared Hilbert–Schmidt norm after
sandwiching by quarter weights, divided by the partition function. -/
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]

/-- Nonnegativity of the square KMS norm. -/
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

/-- Faithfulness of the KMS inner product at finite temperature. -/
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp

/-- Observation A.5. A unitary commuting with the density preserves its KMS pairing. -/
theorem kmsTrace_unitary_of_commute (ρ : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ)
    (h : Commute ρ U.val) (X Y : Matrix d d ℂ) :
    let R := CFC.sqrt ρ
    (R * (U.val * X * U.valᴴ)ᴴ * R * (U.val * Y * U.valᴴ)).trace =
      (R * Xᴴ * R * Y).trace := by
  intro R
  have hR : Commute R U.val := by
    unfold R CFC.sqrt
    exact h.cfcₙ_nnreal _
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hconj : U.valᴴ * (R * U.val) = R := by rw [hR.eq, ← mul_assoc, hU, one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc R U.val, hR.eq, mul_assoc, Matrix.trace_mul_comm U.val]
  have hh (A : Matrix d d ℂ) : U.valᴴ * (R * (U.val * A)) = R * A := by
    rw [← mul_assoc R U.val, ← mul_assoc, hconj]
  simp only [mul_assoc, hU, mul_one, hh]

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesEnergy -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Energy estimates for a thermal Davies map

Adjoint pairing proves detailed balance and nonnegativity of the Dirichlet form.
For an observable conserved by the Hamiltonian, dropping the bounded Metropolis factor
and using orthogonality removes the frequency sum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix ComplexConjugate

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- Swapping the two arguments of the Gibbs KMS inner product conjugates its value. -/
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']

/-- The real Dirichlet energy is a sum of nonnegative, frequency-resolved KMS norms. -/
theorem daviesEnergy_eq (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re =
      (1 / 2 : ℝ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k,
        let B := bohrComponent H hH ω (J k)
        Real.exp (-β * |ω| / 2) * (gibbsKMS H β (B * X - X * B) (B * X - X * B)).re := by
  have h := congrArg Complex.re (gibbsKMS_davies_divergence H hH J q hJ hβ X X)
  change _ = ((1 / 2 : ℂ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k, _).re at h
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, bohrComponent] using h

/-- Nonnegativity of the Dirichlet energy for an adjoint-paired family. -/
theorem daviesEnergy_nonneg [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    0 ≤ (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _))

/-- Corrected Lemma 2.6 implies KMS detailed balance for the same finite jump family. -/
theorem daviesKMS_symmetric (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      gibbsKMS H β (-hamiltonianDavies H hH J β X) Y := by
  rw [← gibbsKMS_conj H β Y, gibbsKMS_davies_divergence H hH J q hJ hβ,
    gibbsKMS_davies_divergence H hH J q hJ hβ]
  simp only [map_mul, map_div₀, map_one, map_ofNat, map_sum, Complex.conj_ofReal, gibbsKMS_conj]

/-- If an observable commutes with the Hamiltonian, its commutator commutes with filtering. -/
theorem bohrComponent_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) {X : Matrix d d ℂ}
    (hX : Commute H X) (J : Matrix d d ℂ) (ω : ℝ) :
    bohrComponent H hH ω J * X - X * bohrComponent H hH ω J =
      bohrComponent H hH ω (J * X - X * J) := by
  have hc := PaperLib.Matrix.commute_eigenspaceProj_of_commute hX
  unfold bohrComponent sectorComponent
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · simp only [mul_sub, sub_mul, mul_assoc]
    rw [(hc (p.2 : ℝ)).eq, ← mul_assoc X, ← (hc (p.1 : ℝ)).eq, mul_assoc]
  · simp

/-- An upper bound for the Dirichlet energy of a conserved observable. This removes the
frequency sum without assuming any absence of resonances. -/
theorem daviesEnergy_le_of_commute [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) {X : Matrix d d ℂ} (hX : Commute H X) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re ≤
      (1 / 2 : ℝ) * ∑ k, (gibbsKMS H β (J k * X - X * J k) (J k * X - X * J k)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro k _
  let A := J k * X - X * J k
  have hp := congrArg Complex.re (gibbsKMS_bohrComponent_sum H hH β A A)
  rw [Complex.re_sum] at hp
  refine le_trans (Finset.sum_le_sum fun ω _ ↦ ?_) hp.le
  dsimp only
  rw [bohrComponent_commutator H hH hX]
  apply mul_le_of_le_one_left (gibbsKMS_self_nonneg hH _ _)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (abs_nonneg _)) (by norm_num)

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesKernel -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Fixed observables and local jumps

Every filtered contribution to zero Dirichlet energy vanishes separately. Summing
the filters then recovers commutation with the original jumps.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]

/-- A zero squared KMS norm forces the original matrix to vanish. -/
theorem gibbsKMS_self_re_eq_zero_iff {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : (gibbsKMS H β X X).re = 0 ↔ X = 0 := by
  rw [← gibbsKMS_self_eq_zero_iff hH β X, ← Complex.ofReal_eq_zero,
    Complex.conj_eq_iff_re.mp (gibbsKMS_conj H β X X)]

/-- In an adjoint-paired Davies dynamics, zero energy forces commutation with every
frequency component, including degenerate and zero frequencies. -/
theorem commute_bohrComponent_of_zero_energy (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0)
    {ω : ℝ} (hω : ω ∈ bohrFrequencies H hH) (k : a) : Commute (bohrComponent H hH ω (J k)) X := by
  let C (ν : ℝ) (u : a) := bohrComponent H hH ν (J u) * X - X * bohrComponent H hH ν (J u)
  let w (ν : ℝ) (u : a) := Real.exp (-β * |ν| / 2) * (gibbsKMS H β (C ν u) (C ν u)).re
  have hw (ν : ℝ) (u : a) : 0 ≤ w ν u :=
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _)
  rw [daviesEnergy_eq H hH J q hJ hβ] at hX
  change 1 / 2 * ∑ ν ∈ bohrFrequencies H hH, ∑ u, w ν u = 0 at hX
  have hsum := (mul_eq_zero.mp hX).resolve_left (by norm_num)
  have hν := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ν _ ↦ Finset.sum_nonneg (fun u _ ↦ hw ν u))).mp hsum ω hω
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ hw ω u)).mp hν k (Finset.mem_univ _)
  have hC := (mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp ((gibbsKMS_self_re_eq_zero_iff hH β (C ω k)).mp hC)

/-- Every observable fixed by an adjoint-paired thermal generator commutes with the
unfiltered jump operators. -/
theorem commute_jump_of_davies_eq_zero (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : hamiltonianDavies H hH J β X = 0) (k : a) : Commute (J k) X := by
  have hz : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0 := by
    simp [hX, gibbsKMS]
  rw [← sum_bohrComponent H hH (J k)]
  exact Commute.sum_left _ _ _ (fun ω hω ↦ commute_bohrComponent_of_zero_energy
    H hH J q hJ hβ X hz hω k)

end Papers.arxiv_2607_21798
end
end

/-! variational.PhysicalEnergy -/
section
/-! # The mission's generator, detailed balance and energy comparison

The formal-papers results apply after identifying the mission's energy
projectors and writing its two normalized half densities as one partition
factor multiplying the two unnormalized Gibbs weights.
-/

namespace DaviesMissionPort

open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

private theorem exp_eq_thermalWeight (n : ℕ) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ)) • Hn n) = thermalWeight (Hn n) t := by
  unfold thermalWeight
  rw [cfc_comp_const_mul (-t) Real.exp (Hn n) Real.continuous_exp.continuousOn
    (Hn_isHermitian n).isSelfAdjoint]
  rw [CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (-t))).smul
    (Hn_isHermitian n).isSelfAdjoint)]
  congr 1
  rw [← Complex.ofReal_neg, Complex.coe_smul]

/-- The two KMS inner products of the physical Hamiltonian agree exactly. -/
theorem kmsInner_eq_gibbsKMS {n : ℕ} (β : ℝ) (X Y : Op n) :
    kmsInner β X Y = gibbsKMS (Hn n) β X Y := by
  have hZ : partition β n = thermalPartition (Hn n) β := by
    rw [partition, exp_eq_thermalWeight, thermalPartition]
  have he : NormedSpace.exp ((-(((1 / 2 : ℝ) * β : ℝ) : ℂ)) • Hn n) =
      thermalWeight (Hn n) (β / 2) := by rw [exp_eq_thermalWeight, one_div_mul_eq_div]
  simp only [kmsInner, rhoPow, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, ← Real.rpow_add (partition_pos n β)]
  rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, hZ, gibbsKMS,
    Complex.ofReal_inv]
  simp only [div_eq_inv_mul]

/-- The mission's Bohr generator is the formal-papers Davies linear map for every jump family. -/
theorem missionDavies_eq {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (J : k → Matrix d d ℂ) (β : ℝ) :
    daviesGen hH (metropolis β) J = daviesLinearMap H hH J β := by
  apply LinearMap.ext
  intro X
  rw [HeisenbergPort.daviesGen_action, HeisenbergPort.bohrFrequencies_subtype, daviesLinearMap_apply]
  have levels : energyLevels H hH = specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  unfold hamiltonianDavies
  rw [levels]
  simp only [sectorDavies, sectorFrequencies, sectorComponent,
    PaperLib.Matrix.eigenspaceProj_def, HeisenbergPort.bohrComponent_subtype]

private theorem spinAt_adjoint (n : ℕ) (i : Fin n × Fin 3) :
    spinAt i.1 i.2 = (spinAt i.1 i.2)ᴴ := by
  have h := (pauliAt_isHermitian i.1 i.2).smul
    (show IsSelfAdjoint (1 / 2 : ℂ) by simp [IsSelfAdjoint])
  have hspin : spinAt i.1 i.2 = (1 / 2 : ℂ) • pauliAt i.1 i.2 := by
    ext x y
    simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hspin]
  exact h.eq.symm

/-- Detailed balance of the actual mission generator at every nonnegative inverse temperature. -/
theorem Lloc_kms_symmetric (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (X Y : Op n) :
    kmsInner β (-(Lloc β n X)) Y = kmsInner β X (-(Lloc β n Y)) := by
  let J := fun i : Fin n × Fin 3 ↦ spinAt i.1 i.2
  simp only [kmsInner_eq_gibbsKMS, Lloc, missionDavies_eq, daviesLinearMap_apply]
  exact (daviesKMS_symmetric (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ X Y).symm

/-- A stationary observable commutes with every physical jump, since its
Dirichlet energy is zero. -/
theorem spinAt_commutes_stationary {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (A : Op n) (hA : Lloc β n A = 0) (i : Fin n) (a : Fin 3) :
    Commute (spinAt i a) A := by
  let J := fun k : Fin n × Fin 3 ↦ spinAt k.1 k.2
  simp only [Lloc, missionDavies_eq, daviesLinearMap_apply] at hA
  exact commute_jump_of_davies_eq_zero (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ A hA (i, a)

/-- Energy comparison for any observable commuting with the concrete Hamiltonian. -/
theorem physical_energy_le_local {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (X : Op n)
    (hX : Commute (Hn n) X) :
    dirichlet β (Lloc β n) X ≤
      (1 / 2 : ℝ) * ∑ i : Fin n × Fin 3, let C := spinAt i.1 i.2 * X - X * spinAt i.1 i.2
        (kmsInner β C C).re := by
  let J := fun i : Fin n × Fin 3 ↦ spinAt i.1 i.2
  simp only [dirichlet, kmsInner_eq_gibbsKMS, Lloc, missionDavies_eq, daviesLinearMap_apply]
  exact daviesEnergy_le_of_commute (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ hX

end DaviesMissionPort
end

/-! phase.FrequencySector -/
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 DaviesMissionPort
namespace PhaseDiagram

private def AtFrequency {n : ℕ} (w : ℝ) (A : Op n) : Prop :=
  Hn n * A - A * Hn n = w • A

/-- The two projects use the same Bohr components for arbitrary matrices. -/
theorem mission_bohr_component {n : ℕ} (w : ℝ) (A : Op n) :
    MFHeisGibbs.bohrComp (Hn_isHermitian n) A w =
      bohrComponent (Hn n) (Hn_isHermitian n) w A := by
  have hH := Hn_isHermitian n
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  rw [HeisenbergPort.bohrComponent_subtype, bohrComponent, sectorComponent, levels]
  rfl

theorem pauli_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (w : ℝ) :
    Hn n * sig i a w - sig i a w * Hn n = w • sig i a w := by
  rw [sig, mission_bohr_component]
  exact hamiltonian_commutator_bohrComponent .. 

private theorem AtFrequency.mul {n : ℕ} {w v : ℝ} {A B : Op n}
    (ha : AtFrequency w A) (hb : AtFrequency v B) : AtFrequency (w + v) (A * B) := by
  calc
    _ = (Hn n * A - A * Hn n) * B + A * (Hn n * B - B * Hn n) := by noncomm_ring
    _ = _ := by rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, add_smul]

private theorem AtFrequency.adj {n : ℕ} {w : ℝ} {A : Op n} (ha : AtFrequency w A) :
    AtFrequency (-w) Aᴴ := by
  have h := congrArg Matrix.conjTranspose (show Hn n * A - A * Hn n = w • A from ha)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, (Hn_isHermitian n).eq,
    Matrix.conjTranspose_smul, star_trivial] at h
  change _ - _ = (-w) • Aᴴ
  rw [neg_smul, ← h, neg_sub]

/-- A rate from a pair of Bohr components has the difference frequency. -/
theorem pair_rate_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (u v : ℝ) :
    let R := (sig i a u)ᴴ * sig i a v
    Hn n * R - R * Hn n = (-u+v) • R :=
  AtFrequency.mul (AtFrequency.adj (show AtFrequency u (sig i a u) from pauli_frequency i a u))
    (show AtFrequency v (sig i a v) from pauli_frequency i a v)

private theorem zero_sector_orthogonal {n : ℕ} (β : ℝ) {w : ℝ} (hw : w ≠ 0)
    {X Y : Op n} (hx : X ∈ commH n) (hy : AtFrequency w Y) : kmsInner β X Y = 0 := by
  have hz : AtFrequency 0 X := by
    change _ - _ = (0 : ℝ) • X
    rw [zero_smul, sub_eq_zero]
    exact (show X * Hn n = Hn n * X from hx).symm
  rw [kmsInner_eq_gibbsKMS]
  exact gibbsKMS_orthogonal_of_commutator _ (Hn_isHermitian n) _ hw.symm _ _ hz hy

/-- Off-diagonal terms in a coherent jump's gain and loss pair to zero
against an observable commuting with the Hamiltonian. -/
theorem offdiagonal_gain_loss {n : ℕ} {w v : ℝ} (β : ℝ) {A B X : Op n}
    (ha : Hn n * A - A * Hn n = w • A)
    (hb : Hn n * B - B * Hn n = v • B)
    (hx : X ∈ commH n) (hne : w ≠ v) :
    kmsInner β X (Aᴴ * X * B) = 0 ∧
    kmsInner β X (Aᴴ * B * X) = 0 ∧ kmsInner β X (X * (Aᴴ * B)) = 0 := by
  have hA := AtFrequency.adj (show AtFrequency w A from ha)
  have hB : AtFrequency v B := hb
  have hz : AtFrequency 0 X := by
    change _ - _ = (0 : ℝ) • X
    rw [zero_smul, sub_eq_zero]
    exact (show X * Hn n = Hn n * X from hx).symm
  refine ⟨zero_sector_orthogonal β (show -w + 0 + v ≠ 0 by intro e; apply hne; linarith) hx ((hA.mul hz).mul hB), ?_, ?_⟩
  · exact zero_sector_orthogonal β (show -w + v + 0 ≠ 0 by intro e; apply hne; linarith) hx ((hA.mul hB).mul hz)
  · exact zero_sector_orthogonal β (show 0 + (-w + v) ≠ 0 by intro e; apply hne; linarith) hx (hz.mul (hA.mul hB))

end PhaseDiagram
end

/-! phase.CoherentRateCancellation -/
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram

/-- Permutation invariance puts the summed rate at frequency zero. Its Bohr
decomposition puts it at frequency `v-u`, so distinct frequencies cancel. -/
theorem offdiagonal_rate_zero {n : ℕ} {u v : ℝ} (huv : u ≠ v) :
    ∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v = 0 := by
  let R := ∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v
  have freq : Hn n * R - R * Hn n = (-u+v) • R := by
    simp only [R, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp_rw [pair_rate_frequency]
  have e := (fixed_pair_rate_commutes n u v).eq
  change Hn n * R = R * Hn n at e
  rw [e, sub_self] at freq
  exact (smul_eq_zero.mp freq.symm).resolve_left (by intro h; apply huv; linarith)

theorem sig_reflect {n : ℕ} (i : Fin n) (a : Fin 3) (u : ℝ) :
    sig i a (-u) = (sig i a u)ᴴ := by
  simp only [sig, mission_bohr_component, bohrComponent]
  have h := sectorComponent_adjoint (fun μ : energyLevels (Hn n) (Hn_isHermitian n) => (μ : ℝ))
    (fun μ => PaperLib.Matrix.eigenspaceProj (Hn n) μ.val)
    (fun μ => PaperLib.Matrix.isHermitian_eigenspaceProj (Hn n) μ.val) (pauliAt i a) u
  rw [(pauliAt_isHermitian i a).eq] at h
  exact h.symm

theorem bohr_closed_neg (n : ℕ) (u : ℝ) : -u ∈ bohr n ↔ u ∈ bohr n := by
  rw [bohr, HeisenbergPort.bohrFrequencies_subtype]
  exact neg_mem_sectorFrequencies _ _

end PhaseDiagram
end

/-! phase.CoherentDiagonal -/
section
open Matrix MFHeisGibbs
open scoped ComplexConjugate
namespace PhaseDiagram

/-- KMS pairing with a fixed observable, linear in the tested matrix. -/
noncomputable def coherentTest {n : ℕ} (β : ℝ) (X : Op n) : Op n →ₗ[ℂ] ℂ where
  toFun := kmsInner β X
  map_add' A B := by simp [kmsInner, mul_add]
  map_smul' c A := by simp [kmsInner, Matrix.mul_smul]

noncomputable def pairTerm {n : ℕ} (β : ℝ) (X A B : Op n) : ℂ :=
  coherentTest β X (Aᴴ * X * B) - (1/2 : ℂ) * (coherentTest β X (Aᴴ * B * X) + coherentTest β X (X * (Aᴴ * B)))

theorem pairTerm_sum (β : ℝ) {n : ℕ} (X : Op n) (S : Finset ℝ)
    (h : ℝ → ℂ) (F : ℝ → Op n) :
      pairTerm β X (∑ w ∈ S, h w • F w) (∑ w ∈ S, h w • F w) =
      ∑ w ∈ S, ∑ v ∈ S, (conj (h w) * h v) * pairTerm β X (F w) (F v) := by
    simp only [pairTerm, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
      Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, map_sum, map_smul,
      smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro v _
    simp only [← Complex.star_def]
    ring

private theorem pair_diag {n : ℕ} (h : ℝ → ℂ) (β : ℝ) (X : Op n) (hx : X ∈ commH n)
    (i : Fin n) (a : Fin 3) :
    pairTerm β X (sigFilter h i a) (sigFilter h i a) =
      ∑ w ∈ bohr n, ((‖h w‖ ^ 2 : ℝ) : ℂ) * pairTerm β X (sig i a w) (sig i a w) := by
  classical
  let S := bohr n
  let F (w : ℝ) := sig i a w
  change pairTerm β X (∑ w ∈ S, h w • F w) (∑ w ∈ S, h w • F w) = _
  rw [pairTerm_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.sum_eq_single w]
  · congr 1
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  · intro v hv hne
    obtain ⟨hg,hl,hr⟩ := offdiagonal_gain_loss β (pauli_frequency i a w) (pauli_frequency i a v) hx hne.symm
    change _ * (kmsInner β X _ - _ * (kmsInner β X _ + kmsInner β X _)) = _
    simp only [F] at *
    rw [hg, hl, hr]
    ring
  · exact fun hn => (hn hw).elim


/-- The pairing depends linearly on a transition map, including its two loss terms. -/
noncomputable def transitionTest {n : ℕ} (β : ℝ) (X : Op n) :
    Module.End ℂ (Op n) →ₗ[ℂ] ℂ where
  toFun T := coherentTest β X (T X - (1/2 : ℂ) • (T 1 * X + X * T 1))
  map_add' T U := by
    rw [← map_add]
    congr 1
    simp only [LinearMap.add_apply, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    rw [← map_smul]
    congr 1
    simp only [LinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add,
      RingHom.id_apply, smul_comm c]

theorem transition_single {n : ℕ} (β : ℝ) (X A : Op n) :
    transitionTest β X (sandwich A) = pairTerm β X A A := by
  change coherentTest β X (_ - _ • (_ + _)) = _
  simp [sandwich, conjMap, pairTerm, mul_assoc, mul_add]

/-- Coherent and Davies dissipation agree exactly on the commuting observables. -/
theorem coherent_eq_davies_commuting {n : ℕ} (β : ℝ) (f : ℝ → ℂ)
    (X : Op n) (hx : X ∈ commH n) :
    dirichlet β (LC β f n) X = dirichlet β (LD β f n) X := by
  let h (w : ℝ) := f (β*w)
  have equal : transitionTest β X (transC h n) =
      transitionTest β X (transD (fun w => ‖h w‖^2) n) := by
    simp only [transC, transD, map_sum, map_smul, smul_eq_mul, transition_single,
      pair_diag h β X hx]
  change ((coherentTest β X) (-((LC β f n) X))).re = ((coherentTest β X) (-((LD β f n) X))).re
  rw [map_neg, map_neg]
  exact congrArg (fun z : ℂ => (-z).re) equal

end PhaseDiagram
end

/-! phase.WeightedDivergence -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Weighted Dirichlet identity for KMS filters

Adapted from the Apache-2.0 Formal Papers proof of Lemma 2.6.

Left and right multiplication have different KMS adjoints on a frequency component.
Relabeling the second contribution pairs the jump with its adjoint at the opposite
frequency. This is the step that requires symmetry of the jump data.
-/

section

namespace PhaseDiagram.Weighted

open Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d]

private abbrev phase_WeightedDivergence_Mat (d : Type*) := Matrix d d ℂ

private def phase_WeightedDivergence_sandwichTrace (R X Y : phase_WeightedDivergence_Mat d) := (R * Xᴴ * R * Y).trace

private theorem phase_WeightedDivergence_sandwichTrace_sub_left (R X Y Z : phase_WeightedDivergence_Mat d) :
    phase_WeightedDivergence_sandwichTrace R (X - Y) Z = phase_WeightedDivergence_sandwichTrace R X Z - phase_WeightedDivergence_sandwichTrace R Y Z := by
  simp only [phase_WeightedDivergence_sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]

private theorem phase_WeightedDivergence_sandwichTrace_left (R B X Y : phase_WeightedDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    phase_WeightedDivergence_sandwichTrace R (B * X) Y = (r : ℂ) * phase_WeightedDivergence_sandwichTrace R X (Bᴴ * Y) := by
  unfold phase_WeightedDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]

private theorem phase_WeightedDivergence_sandwichTrace_right (R B X Y : phase_WeightedDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    phase_WeightedDivergence_sandwichTrace R (X * B) Y = (t : ℂ) * phase_WeightedDivergence_sandwichTrace R X (Y * Bᴴ) := by
  unfold phase_WeightedDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]

/-- The KMS adjoint of a commutator with one Bohr component, tested on an
arbitrary matrix. Left and right multiplication acquire opposite thermal factors. -/
theorem kms_bohr_commutator_left [DecidableEq d] (H : Matrix d d ℂ) (hH : H.IsHermitian) (β u : ℝ)
    (A X Z : Matrix d d ℂ) :
    let B := sectorComponent (fun μ : energyLevels H hH => (μ : ℝ))
      (fun μ => PaperLib.Matrix.eigenspaceProj H μ.val) A u
    gibbsKMS H β (B * X - X * B) Z =
      (Real.exp (-β*u/2) : ℂ) * gibbsKMS H β X (Bᴴ * Z) -
      (Real.exp (β*u/2) : ℂ) * gibbsKMS H β X (Z * Bᴴ) := by
  intro B
  let R := thermalWeight H (β/2)
  have hl : Bᴴ * R = Real.exp (-β*u/2) • (R * Bᴴ) := by
    have e := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β/2) u A)
    rw [show -(β/2)*u = -β*u/2 by ring] at e
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using e
  have hr : R * Bᴴ = Real.exp (β*u/2) • (Bᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add, show β*u/2 + -β*u/2 = 0 by ring, Real.exp_zero, one_smul]
  change phase_WeightedDivergence_sandwichTrace R (B*X-X*B) Z / _ = _ * (phase_WeightedDivergence_sandwichTrace R X (Bᴴ*Z) / _) -
    _ * (phase_WeightedDivergence_sandwichTrace R X (Z*Bᴴ) / _)
  rw [phase_WeightedDivergence_sandwichTrace_sub_left, phase_WeightedDivergence_sandwichTrace_left _ _ _ _ _ hl, phase_WeightedDivergence_sandwichTrace_right _ _ _ _ _ hr]
  ring

private def phase_WeightedDivergence_forwardTerm (B Y : phase_WeightedDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def phase_WeightedDivergence_reverseTerm (B Y : phase_WeightedDivergence_Mat d) := (Y * B - B * Y) * Bᴴ

private theorem phase_WeightedDivergence_trace_adjoint_pair (R B X Y : phase_WeightedDivergence_Mat d) {β ω : ℝ} (w evenW : ℝ → ℝ)
    (hf : evenW ω * Real.exp (-β * ω / 2) = w ω)
    (hb : evenW ω * Real.exp (β * ω / 2) = w (-ω))
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenW ω : ℂ) * phase_WeightedDivergence_sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (w ω : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_forwardTerm B Y) +
      (w (-ω) : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm B Y) := by
  rw [phase_WeightedDivergence_sandwichTrace_sub_left, phase_WeightedDivergence_sandwichTrace_left _ _ _ _ _ hl,
    phase_WeightedDivergence_sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hf, hb]
  unfold phase_WeightedDivergence_forwardTerm phase_WeightedDivergence_reverseTerm phase_WeightedDivergence_sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl

private theorem phase_WeightedDivergence_trace_forward_add_reverse (R B X Y : phase_WeightedDivergence_Mat d) :
    phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_forwardTerm B Y) + phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm Bᴴ Y) =
      -2 * phase_WeightedDivergence_sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : phase_WeightedDivergence_forwardTerm B Y + phase_WeightedDivergence_reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [phase_WeightedDivergence_forwardTerm, phase_WeightedDivergence_reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold phase_WeightedDivergence_sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

variable {ι a : Type*} [Fintype ι] [Fintype a]

private theorem phase_WeightedDivergence_sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → phase_WeightedDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : phase_WeightedDivergence_Mat d) (w : ℝ → ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (w (-ω) : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (w ω : ℂ) * phase_WeightedDivergence_sandwichTrace R X (phase_WeightedDivergence_reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]

private theorem phase_WeightedDivergence_weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → phase_WeightedDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : phase_WeightedDivergence_Mat d) {β : ℝ} (w evenW : ℝ → ℝ)
    (hf : ∀ ω, evenW ω * Real.exp (-β * ω / 2) = w ω)
    (hb : ∀ ω, evenW ω * Real.exp (β * ω / 2) = w (-ω))
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenW ω : ℂ) *
      phase_WeightedDivergence_sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * phase_WeightedDivergence_sandwichTrace R X (∑ ω ∈ sectorFrequencies E, w ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [phase_WeightedDivergence_trace_adjoint_pair R _ X Y w evenW (hf _) (hb _) (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [phase_WeightedDivergence_sum_reversed_terms E B q hq R X Y w, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, phase_WeightedDivergence_trace_forward_add_reverse]
  simp only [phase_WeightedDivergence_sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [DecidableEq d]

/-- The Bohr-resolved bilinear Dirichlet identity for any rates with the Gibbs
adjoint pairing. The even weight multiplies the squared KMS commutators. -/
theorem gibbsKMS_weighted_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (w evenW : ℝ → ℝ)
    (hf : ∀ ω, evenW ω * Real.exp (-β * ω / 2) = w ω)
    (hb : ∀ ω, evenW ω * Real.exp (β * ω / 2) = w (-ω)) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-(∑ ω ∈ sectorFrequencies E, w ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k - (1 / 2 : ℂ) •
          ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k))))) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (evenW ω : ℂ) *
          gibbsKMS H β (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) := by
  intro E P B
  let R := thermalWeight H (β / 2)
  have hq (ω : ℝ) (k : a) : B (-ω) (q k) = (B ω k)ᴴ := by
    change sectorComponent E P (J (q k)) (-ω) = _
    rw [hJ]
    exact (sectorComponent_adjoint E P
      (fun μ ↦ PaperLib.Matrix.isHermitian_eigenspaceProj H μ.val) (J k) ω).symm
  have hl (ω : ℝ) (k : a) :
      (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ) := by
    have he := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β / 2) ω (J k))
    rw [show -(β / 2) * ω = -β * ω / 2 by ring] at he
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using he
  have hr (ω : ℝ) (k : a) :
      R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add]
    rw [show β * ω / 2 + -β * ω / 2 = 0 by ring, Real.exp_zero, one_smul]
  have h := phase_WeightedDivergence_weighted_commutator_sum E B q hq R X Y w evenW hf hb hl hr
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenW ω : ℂ) * (phase_WeightedDivergence_sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold phase_WeightedDivergence_sandwichTrace
  ring

end PhaseDiagram.Weighted
end
end

/-! phase.PairedBalance -/
section
open Matrix MFHeisGibbs DaviesMissionPort Papers.arxiv_2607_21798
namespace PhaseDiagram

private theorem trace_pair_shift {n : ℕ} (R J K X Y : Op n) (c d : ℝ)
    (hJ : J * R = c • (R*J)) (hK : R * Kᴴ = d • (Kᴴ*R)) :
    (R * (Jᴴ * X * K)ᴴ * R * Y).trace = ((d*c : ℝ):ℂ) * (R * Xᴴ * R * (J * Y * Kᴴ)).trace := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc R Kᴴ, hK]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [← mul_assoc J R, hJ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Kᴴ]
  simp only [Complex.ofReal_mul, mul_assoc]

theorem adjoint_gain_term {n : ℕ} (β : ℝ) (i : Fin n) (a : Fin 3) (u v : ℝ) (X Y : Op n) :
    kmsInner β ((sig i a u)ᴴ * X * sig i a v) Y = (Real.exp (β*(u+v)/2):ℂ) *
      kmsInner β X ((sig i a (-u))ᴴ * Y * sig i a (-v)) := by
  let H := Hn n
  let R := thermalWeight H (β/2)
  have hR : Rᴴ = R := (thermalWeight_isHermitian H _).eq
  have left (w : ℝ) : R * sig i a w = Real.exp (-(β/2)*w) • (sig i a w * R) := by
    simp only [R, H, sig, mission_bohr_component, bohrComponent]
    exact thermalWeight_mul_component (Hn n) (Hn_isHermitian n) (β/2) w (pauliAt i a)
  have right (w : ℝ) : sig i a w * R = Real.exp (β*w/2) • (R * sig i a w) := by
    have h := congrArg Matrix.conjTranspose (left (-w))
    simpa only [sig_reflect, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
      star_trivial, hR, neg_mul_neg, show β/2*w=β*w/2 by ring] using h
  have rev : R * (sig i a v)ᴴ = Real.exp (β*v/2) • ((sig i a v)ᴴ * R) := by
    simpa only [sig_reflect, neg_mul_neg, show β/2*v=β*v/2 by ring] using left (-v)
  have h := trace_pair_shift R (sig i a u) (sig i a v) X Y _ _ (right u) rev
  rw [← Real.exp_add, show β*v/2 + β*u/2 = β*(u+v)/2 by ring] at h
  simp only [kmsInner_eq_gibbsKMS, gibbsKMS, sig_reflect, conjTranspose_conjTranspose, ← mul_div_assoc]
  exact congrArg (fun z : ℂ => z / (thermalPartition (Hn n) β : ℂ)) h

private theorem gain_kms_sum {n : ℕ} (β : ℝ) (k : ℝ → ℝ → ℂ) (X Y : Op n) :
    kmsInner β (frequencyTransition k n X) Y =
      ∑ j : Fin n × Fin 3, ∑ u ∈ bohr n, ∑ v ∈ bohr n,
        (star (k u v) * (Real.exp (β*(u+v)/2):ℂ)) *
          kmsInner β X ((sig j.1 j.2 (-u))ᴴ * Y * sig j.1 j.2 (-v)) := by
  simp only [frequencyTransition, kmsInner, LinearMap.sum_apply, LinearMap.smul_apply, conjMap,
    LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_sum, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  change star (k u v) * kmsInner β ((sig j.1 j.2 u)ᴴ * X * sig j.1 j.2 v) Y = _
  rw [adjoint_gain_term]
  simp only [mul_assoc, kmsInner]

/-- Reflected frequency pairs are the KMS-adjoint terms of the gain. -/
theorem frequency_gain_balance {n : ℕ} (β : ℝ) (k : ℝ → ℝ → ℂ)
    (hk : ∀ u v, k (-u) (-v) = star (k u v) * (Real.exp (β*(u+v)/2):ℂ)) (X Y : Op n) :
    kmsInner β X (frequencyTransition k n Y) = kmsInner β (frequencyTransition k n X) Y := by
  rw [gain_kms_sum]
  simp_rw [← hk]
  simp only [frequencyTransition, LinearMap.sum_apply, LinearMap.smul_apply]
  change (coherentTest β X) (∑ j : Fin n × Fin 3, ∑ u ∈ bohr n, ∑ v ∈ bohr n,
    k u v • ((sig j.1 j.2 u)ᴴ * Y * sig j.1 j.2 v)) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_equiv (Equiv.neg ℝ) (bohr_closed_neg n · |>.symm)
  intro u _
  apply Finset.sum_equiv (Equiv.neg ℝ) (bohr_closed_neg n · |>.symm)
  intro v _
  simp [coherentTest]

end PhaseDiagram
end

/-! phase.DaviesNormalization -/
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram

theorem squared_filter (x : ℝ) : ‖fM x‖ ^ 2 = min 1 (Real.exp (-x)) := by
  unfold fM
  split_ifs with hx
  · rw [min_eq_left (Real.one_le_exp_iff.mpr (by linarith))]
    simp
  · rw [min_eq_right (Real.exp_le_one_iff.mpr (by linarith)), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
    congr 1
    ring

private theorem pauli_eq_twice {n : ℕ} (i : Fin n) (a : Fin 3) :
    pauliAt i a = (2 : ℂ) • spinAt i a := by
  ext x y
  simp only [pauliAt, spinAt, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp <;> ring

private theorem sig_twice {n : ℕ} (i : Fin n) (a : Fin 3) (ν : ℝ) :
    sig i a ν = (2 : ℂ) • bohrComp (Hn_isHermitian n) (spinAt i a) ν := by
  rw [sig, pauli_eq_twice]
  simp only [bohrComp, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro E' _
  apply Finset.sum_congr rfl
  intro E hE
  split_ifs <;> simp

noncomputable def lindbladLinear (n : ℕ) :
    Module.End ℂ (Op n) →ₗ[ℂ] Module.End ℂ (Op n) where
  toFun := lindbladOf
  map_add' T U := by
    ext1 X
    simp [lindbladOf, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    ext1 X
    simp [lindbladOf, smul_sub, smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_comm c]

theorem lindbladLinear_sandwich {n : ℕ} (A : Op n) :
    lindbladLinear n (sandwich A) = dissipator A := by
  ext1 X
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, dissipator, mul_assoc]

private theorem lindblad_twice_sandwich {n : ℕ} (A : Op n) :
    lindbladLinear n (sandwich ((2 : ℂ) • A)) = (4 : ℂ) • dissipator A := by
  ext1 X
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, dissipator, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, mul_assoc]
  <;> module

/-- Replacing every half-Pauli jump by its Pauli doubles the jump and
quadruples the generator, at identical inverse temperature and Hamiltonian. -/
theorem LDM_eq_four_smul (β : ℝ) (n : ℕ) : LDM β n = (4 : ℂ) • Lloc β n := by
  classical
  change lindbladLinear n _ = _
  simp only [LD, transD, map_sum, map_smul, sig_twice, lindblad_twice_sandwich,
    squared_filter, Lloc, daviesGen, metropolis, Fintype.sum_prod_type, Finset.smul_sum, bohr]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro a ha
  exact smul_comm _ _ _

end PhaseDiagram
end

/-! phase.FilterComparison -/
section
open Set
namespace MFHeisGibbs

/-- Reflection converts the KMS relation into an even norm for the symmetric filter. -/
theorem fTilde_norm_reflect {f : ℝ → ℂ} (hf : KMSRel f) (x : ℝ) :
    ‖fTilde f x‖ = ‖fTilde f (-x)‖ := by
  simp only [fTilde, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  conv_lhs => rw [hf.2 x]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_conj, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- A KMS filter with a positive negative-frequency floor stays bounded away from
zero after symmetrization on the entire band. -/
theorem mf_ge_filter_floor {f : ℝ → ℂ} (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β / 4) * Real.sqrt (cStar f) ≤ mf β f := by
  apply le_csInf
  · exact ⟨_, ⟨0, ⟨by linarith, hβ⟩, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  have negHalf (y : ℝ) (hy : -β ≤ y) (hy0 : y ≤ 0) :
      Real.exp (-β / 4) * Real.sqrt (cStar f) ≤ ‖fTilde f y‖ := by
    have hfloor : cStar f ≤ ‖f y‖ ^ 2 :=
      csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩ ⟨y, hy0, rfl⟩
    simp only [fTilde, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      ((Real.sqrt_le_iff).mpr ⟨norm_nonneg _, hfloor⟩) (Real.sqrt_nonneg _) (Real.exp_pos _).le
  by_cases hx0 : x ≤ 0
  · exact negHalf x hx.1 hx0
  · change _ ≤ ‖fTilde f x‖
    rw [fTilde_norm_reflect hf.1 x]
    exact negHalf (-x) (neg_le_neg hx.2) (by linarith)

theorem mf_pos_of_filter {f : ℝ → ℂ} (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 ≤ β) :
    0 < mf β f :=
  (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hf.2.2)).trans_le (mf_ge_filter_floor hf hβ)

theorem Nf_le_one_of_filter {f : ℝ → ℂ} (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 ≤ β) :
    Nf β f ≤ 1 := by
  apply csSup_le
  · exact ⟨_, ⟨0, ⟨by linarith, hβ⟩, rfl⟩⟩
  rintro _ ⟨x, _, rfl⟩
  exact hf.2.1 x

/-- The Davies jump rates of a normalized KMS filter lie between the
Metropolis rates and the same rates multiplied by the negative-frequency floor. -/
theorem rate_comparison {f : ℝ → ℂ} (hf : IsKMSFilter f) (x : ℝ) :
    cStar f * ‖fM x‖ ^ 2 ≤ ‖f x‖ ^ 2 ∧ ‖f x‖ ^ 2 ≤ ‖fM x‖ ^ 2 := by
  have negHalf (y : ℝ) (hy : y ≤ 0) : cStar f ≤ ‖f y‖ ^ 2 ∧ ‖f y‖ ^ 2 ≤ 1 := by
    refine ⟨csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩ ⟨y, hy, rfl⟩, ?_⟩
    nlinarith [hf.2.1 y, norm_nonneg (f y), sq_nonneg (1 - ‖f y‖),
      mul_nonneg (sub_nonneg.mpr (hf.2.1 y)) (add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (norm_nonneg (f y)))]
  by_cases hx : x ≤ 0
  · simpa [fM, hx] using negHalf x hx
  · have h := negHalf (-x) (by linarith)
    have he : ‖f x‖ = Real.exp (-x / 2) * ‖f (-x)‖ := by
      conv_lhs => rw [hf.1.2 x]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_conj]
    rw [he, mul_pow]
    simp only [fM, if_neg hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    constructor
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left h.1 (sq_nonneg (Real.exp (-x/2)))
    · simpa using mul_le_mul_of_nonneg_left h.2 (sq_nonneg (Real.exp (-x/2)))

theorem metropolis_KMS : IsKMSFilter fM := by
  have cont : Continuous fM := by
    apply continuous_if_le continuous_id continuous_const continuousOn_const
    · fun_prop
    · intro x hx
      change x = 0 at hx
      simp [hx]
  refine ⟨⟨cont, ?_⟩, ?_, ?_⟩
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [fM, if_pos hx.le, fM, if_neg (by linarith : ¬ -x ≤ 0)]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [show -x / 2 + - -x / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
    · simp [fM]
    · simp only [fM, if_neg hx.not_ge, if_pos (neg_nonpos.mpr hx.le), map_one, mul_one]
  · intro x
    by_cases h : x ≤ 0
    · simp [fM,h]
    · rw [fM, if_neg h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
  · have h : ((fun x => ‖fM x‖ ^ 2) '' Iic 0) = ({1} : Set ℝ) := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp [fM, show x ≤ 0 from hx]
      · rintro (rfl : r = 1)
        exact ⟨0, show (0 : ℝ) ≤ 0 by rfl, by simp [fM]⟩
    simp [cStar, h]

/-- Unsymmetrizing the squared filter recovers the forward jump rate. -/
theorem fTilde_rate (f : ℝ → ℂ) (β w : ℝ) :
    ‖fTilde f (β*w)‖ ^ 2 * Real.exp (-β*w/2) = ‖f (β*w)‖ ^ 2 := by
  simp only [fTilde, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow]
  rw [mul_right_comm, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  rw [show β*w/4 + β*w/4 + -β*w/2 = 0 by ring, Real.exp_zero, one_mul]

/-- The same even coefficient produces the reversed rate at the adjoint jump. -/
theorem fTilde_rate_reverse {f : ℝ → ℂ} (hf : KMSRel f) (β w : ℝ) :
    ‖fTilde f (β*w)‖ ^ 2 * Real.exp (β*w/2) = ‖f (β*(-w))‖ ^ 2 := by
  rw [fTilde_norm_reflect hf (β*w), ← mul_neg]
  simpa only [mul_neg, neg_mul, neg_neg] using fTilde_rate f β (-w)

end MFHeisGibbs
end

/-! phase.FilteredDavies -/
section
open Matrix MFHeisGibbs DaviesMissionPort Papers.arxiv_2607_21798
open scoped Matrix
namespace PhaseDiagram

private theorem weighted_as_davies (r : ℝ → ℝ) (n : ℕ) :
    lindbladOf (transD r n) = DaviesMFHeis.daviesGen (Hn_isHermitian n) r
      (fun k : Fin n × Fin 3 => pauliAt k.1 k.2) := by
  change lindbladLinear n _ = _
  simp only [transD, map_sum, map_smul, lindbladLinear_sandwich, DaviesMFHeis.daviesGen, Fintype.sum_prod_type,
    bohr, sig, Finset.smul_sum]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem weighted_action (r : ℝ → ℝ) (n : ℕ) (Y : Op n) :
    lindbladOf (transD r n) Y = ∑ w ∈ bohr n, r w •
      ∑ k : Fin n × Fin 3, let B := sig k.1 k.2 w
        Bᴴ * Y * B - (1/2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B)) := by
  rw [weighted_as_davies]
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.dissipator, LinearMap.sum_apply, bohr,
    mul_assoc, sig]

/-- Bilinear Dirichlet identity for balanced rates on the mission's Pauli jumps. -/
theorem balanced_bilinear (r q : ℝ → ℝ) (β : ℝ)
    (hf : ∀ w, q w * Real.exp (-β*w/2) = r w)
    (hb : ∀ w, q w * Real.exp (β*w/2) = r (-w)) (n : ℕ) (X Y : Op n) :
    kmsInner β X (-(lindbladOf (transD r n) Y)) =
      (1/2 : ℂ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3, (q w : ℂ) *
      kmsInner β (sig k.1 k.2 w * X - X * sig k.1 k.2 w)
        (sig k.1 k.2 w * Y - Y * sig k.1 k.2 w) := by
  classical
  let hH := Hn_isHermitian n
  let J (k : Fin n × Fin 3) := pauliAt k.1 k.2
  have hJ (k : Fin n × Fin 3) : J ((Equiv.refl _) k) = (J k)ᴴ :=
    (pauliAt_isHermitian k.1 k.2).eq.symm
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  have freqs : sectorFrequencies (fun μ : energyLevels (Hn n) hH => (μ : ℝ)) = bohr n := by
    rw [levels, bohr, HeisenbergPort.bohrFrequencies_subtype]
    rfl
  rw [weighted_action, ← freqs]
  simp only [sig, mission_bohr_component, kmsInner_eq_gibbsKMS]
  exact Weighted.gibbsKMS_weighted_divergence (Hn n) hH J (Equiv.refl _) hJ
    r q hf hb X Y

/-- The full bilinear identity permits reuse for both symmetry and energy comparisons. -/
theorem filter_bilinear (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (n : ℕ) (X Y : Op n) :
    kmsInner β X (-LD β f n Y) = (1/2 : ℂ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3,
      ((‖fTilde f (β*w)‖^2 : ℝ) : ℂ) * kmsInner β
        (sig k.1 k.2 w * X - X * sig k.1 k.2 w)
        (sig k.1 k.2 w * Y - Y * sig k.1 k.2 w) := by
  exact balanced_bilinear _ _ β (fTilde_rate f β) (fTilde_rate_reverse hf β) n X Y

theorem filter_energy (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (n : ℕ) (X : Op n) :
    dirichlet β (LD β f n) X = (1/2 : ℝ) * ∑ w ∈ bohr n, ∑ k : Fin n × Fin 3,
      ‖fTilde f (β*w)‖^2 * kmsNormSq β (sig k.1 k.2 w * X - X * sig k.1 k.2 w) := by
  have h := congrArg Complex.re (filter_bilinear f hf β n X X)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [dirichlet, kmsNormSq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum] using h

theorem filter_dirichlet_comparison (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ)
    (n : ℕ) (X : Op n) :
    cStar f * dirichlet β (LDM β n) X ≤ dirichlet β (LD β f n) X ∧
      dirichlet β (LD β f n) X ≤ dirichlet β (LDM β n) X := by
  let N (w : ℝ) (k : Fin n × Fin 3) :=
    kmsNormSq β (sig k.1 k.2 w * X - X * sig k.1 k.2 w)
  have hN (w k) : 0 ≤ N w k := (missionKMSCore n β).re_inner_nonneg _
  have rate (w : ℝ) :
      cStar f * ‖fTilde fM (β*w)‖^2 ≤ ‖fTilde f (β*w)‖^2 ∧
      ‖fTilde f (β*w)‖^2 ≤ ‖fTilde fM (β*w)‖^2 := by
    obtain ⟨hl, hu⟩ := rate_comparison hf (β*w)
    simp only [fTilde, norm_mul, mul_pow]
    rw [mul_left_comm]
    exact ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _),
      mul_le_mul_of_nonneg_left hu (sq_nonneg _)⟩
  rw [LDM, filter_energy fM metropolis_KMS.1, filter_energy f hf.1, mul_left_comm (cStar f)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp_rw [Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (rate w).1 (hN w k)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (rate w).2 (hN w k)

end PhaseDiagram
end

/-! PaperLib.LinearAlgebra.QuantumInformation.Defs -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
/-- The real quantum expectation value
$\langle A \rangle_\psi = \mathrm{Re}\langle \psi, A\psi \rangle_{\mathbb{C}} \in \mathbb{R}$
of a $\mathbb{C}$-linear operator $A : H \to_{\mathbb{C}} H$ in a state $\psi \in H$. -/
def expectationValue (A : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (⟪ψ, A ψ⟫_ℂ).re
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
/-- Let $R$ be a ring and $V$ an $R$-module. The commutator $[A, B] = A \circ B - B \circ A$ of
two $R$-linear endomorphisms $A, B : V \to_R V$. -/
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
/-- Definitional expansion of `commutatorOp` in terms of linear map composition:
$[A, B] = A \circ B - B \circ A$. -/
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
/-- Evaluating `commutatorOp A B` on a vector $v \in V$ gives $A(B(v)) - B(A(v))$. -/
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
/-- Let $R$ be a semiring and $V$ an $R$-module. The anticommutator
$\{A, B\} = A \circ B + B \circ A$ of two $R$-linear endomorphisms $A, B : V \to_R V$. -/
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- The symmetrized quantum observable covariance
$\mathrm{Cov}_\psi(A, B) = \frac{1}{2}\langle \{A, B\} \rangle_\psi -
\langle A \rangle_\psi \langle B \rangle_\psi$ of two linear operators $A, B : H \to_{\mathbb{C}} H$
in a state $\psi \in H$. -/
noncomputable def covariance (A B : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
    expectationValue A ψ * expectationValue B ψ
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
/-- The single-qubit Pauli-$Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
/-- The single-qubit Pauli-$X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
/-- The single-qubit Pauli-$Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ in
$\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
/-- The $(0, 0)$ entry of the single-qubit Pauli-$Z$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$Z$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$Z$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$Z$ matrix equals $-1$. -/
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
/-- The $(0, 0)$ entry of the single-qubit Pauli-$X$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$X$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$X$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$X$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
/-- The $(0, 0)$ entry of the single-qubit Pauli-$Y$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$Y$ matrix equals $-i$. -/
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$Y$ matrix equals $i$. -/
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$Y$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
/-- The $n$-qubit Hilbert space $\ell^2(\mathrm{Fin}\,n \to \mathrm{Bool}, \mathbb{C})$. -/
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
/-- The spin eigenvalue $\pm 1 \in \mathbb{R}$ associated with a Boolean bit $b \in \mathrm{Bool}$,
sending $\mathrm{false} \mapsto 1$ and $\mathrm{true} \mapsto -1$. -/
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
/-- The spin eigenvalue of `false` equals $+1$. -/
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
/-- The spin eigenvalue of `true` equals $-1$. -/
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
/-- The diagonal computational-basis linear operator on $\mathrm{QubitSpace}(n)$ associated with a
real function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$, acting on $\psi$ by
pointwise multiplication $(\mathrm{diagBasisOp}(f)\psi)(x) = f(x)\psi(x)$. -/
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
/-- Coordinate evaluation of `diagBasisOp f`. -/
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
/-- The multi-qubit Pauli-$Z_i$ linear operator on $\mathrm{QubitSpace}(n)$ acting diagonally in
the computational basis by $(\mathrm{pauliZOp}(i)\psi)(x) = \mathrm{bitSpin}(x_i)\psi(x)$. -/
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
/-- Coordinate evaluation of `pauliZOp i`. -/
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
/-- Coordinate bit-flip map $\tau_i(x)$ flipping the $i$-th Boolean coordinate of an $n$-bit
string. -/
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
/-- Evaluating `bitFlip i x` unfolds to `Function.update x i (!x i)`. -/
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
/-- Flipping bit $i$ negates the $i$-th coordinate. -/
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
/-- Flipping bit $i$ leaves coordinate $j \ne i$ unchanged. -/
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
/-- Applying `bitFlip i` twice returns the original bitstring. -/
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
/-- The coordinate bit-flip map `bitFlip i` is an involution on `Fin n → Bool`. -/
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
/-- The coordinate bit-flip involution `bitFlip i` bundled as a permutation
`Equiv.Perm (Fin n → Bool)`. -/
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
/-- Evaluating `bitFlipEquiv i` on $x$ yields `bitFlip i x`. -/
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
/-- The multi-qubit Pauli-$X_i$ linear operator on $\mathrm{QubitSpace}(n)$ flipping the $i$-th bit
of the computational basis coordinate. -/
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Coordinate evaluation of `pauliXOp i`. -/
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
/-- The multi-qubit Pauli-$Y_i$ linear operator on $\mathrm{QubitSpace}(n)$, acting in the
computational basis by $(Y_i\psi)(x) = -i\,\mathrm{bitSpin}(x_i)\,\psi(\tau_i(x))$. -/
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
/-- Coordinate evaluation of `pauliYOp i`. -/
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.Basic -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
/-- Every linear operator commutes with itself: $[A, A] = 0$. -/
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.PauliGroup -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
/-- The single-qubit Pauli-$Y$ matrix is Hermitian ($Y^{\dagger} = Y$). -/
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Every spin eigenvalue is an involution: $\mathrm{bitSpin}(b) \cdot \mathrm{bitSpin}(b) = 1$. -/
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
/-- Logical negation of a Boolean bit negates its spin eigenvalue. -/
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
/-- Every diagonal Ising operator `diagBasisOp f` with real potential $f$ is symmetric. -/
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Composition of diagonal operators corresponds to pointwise multiplication of potentials. -/
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
/-- Any two diagonal computational-basis operators commute: $[H_f, H_g] = 0$. -/
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
/-- Every multi-qubit Pauli-$Z_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
/-- Every multi-qubit Pauli-$Z_i$ operator is an involution: $Z_i \circ Z_i = \mathrm{id}$. -/
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
/-- All multi-qubit Pauli-$Z$ operators pairwise commute: $[Z_i, Z_j] = 0$. -/
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
/-- Coordinate bit-flips commute across all sites: $\tau_j(\tau_i(x)) = \tau_i(\tau_j(x))$. -/
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
/-- Flipping the $i$-th bit of $x$ produces a bitstring distinct from $x$: $\tau_i(x) \ne x$. -/
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
/-- Every multi-qubit Pauli-$X_i$ operator is an involution: $X_i \circ X_i = \mathrm{id}$. -/
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
/-- Every multi-qubit Pauli-$X_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
/-- All multi-qubit Pauli-$X$ operators pairwise commute: $[X_i, X_j] = 0$. -/
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
/-- Every multi-qubit Pauli-$Y_i$ operator is an involution: $Y_i \circ Y_i = \mathrm{id}$. -/
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
/-- Every multi-qubit Pauli-$Y_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
/-- All multi-qubit Pauli-$Y$ operators pairwise commute: $[Y_i, Y_j] = 0$. -/
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
/-- Phase factor $i^{k.\mathrm{val}} \in \{\pm 1, \pm i\}$ indexed by $k \in \mathrm{ZMod}\,4$. -/
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
/-- Definitional equation for `pauliPhase`. -/
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
/-- Additivity of `pauliPhase`: $i^{k+m} = i^k i^m$ for $k, m \in \mathrm{ZMod}\,4$. -/
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
/-- Product of `pauliPhase` over a finite index set equals `pauliPhase` of the sum in `ZMod 4`. -/
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
/-- Conjugating `pauliPhase k` negates the exponent in `ZMod 4`. -/
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
/-- The complexified single-qubit Pauli-$Z$ matrix `diag(1, -1)`. -/
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
/-- Entry evaluation of `pauliZMatC`. -/
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
/-- The complexified single-qubit Pauli-$X$ matrix `[[0, 1], [1, 0]]`. -/
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
/-- Entry evaluation of `pauliXMatC`. -/
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- The four unphased Pauli matrices indexed by $(x, z) \in \mathrm{Bool} \times \mathrm{Bool}$:
$(0,0) \mapsto I$, $(1,0) \mapsto X$, $(0,1) \mapsto Z$, $(1,1) \mapsto Y$. -/
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
/-- Every unphased Pauli matrix `pauliBitMat x z` is Hermitian. -/
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
/-- Phase cocycle `pauliMulPhase x₁ z₁ x₂ z₂ : ZMod 4` governing multiplication of two unphased
single-qubit Pauli matrices: $P_{x_1, z_1} P_{x_2, z_2} = i^{\mathrm{pauliMulPhase}}
P_{x_1 \oplus x_2, z_1 \oplus z_2}$. -/
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
/-- Product formula for unphased single-qubit Pauli matrices. -/
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
/-- Tensor-product $n$-qubit Pauli matrix $i^k \bigotimes_{i=0}^{n-1} P_{x_i, z_i}$ indexed by
computational-basis bitstrings `Fin n → Bool`. -/
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
/-- Definitional entry formula for `pauliNMat`. -/
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
/-- Product law for $n$-qubit Pauli matrices. -/
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
/-- Every `pauliNMat k x z` lies in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
/-- $n$-qubit Pauli matrix packaged in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
/-- Site-$i$ Pauli-$X$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
/-- Site-$i$ Pauli-$Y$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
/-- Site-$i$ Pauli-$Z$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]
/-- Bridge identifying `pauliSiteZ i` via `Matrix.toEuclideanLin` with `pauliZOp i`. -/
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
/-- Bridge identifying `pauliSiteX i` via `Matrix.toEuclideanLin` with `pauliXOp i`. -/
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
/-- Bridge identifying `pauliSiteY i` via `Matrix.toEuclideanLin` with `pauliYOp i`. -/
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]
end MultiQubitPauliGroup
end QuantumInformation
end
end

/-! Papers.arxiv_2607_21798.TensorHamiltonian -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The complete-graph spin Hamiltonian

The site matrices act on the computational basis of all bit strings. Cartesian axes are
numbered X, Y, Z, in that order. We distinguish the pair Hamiltonian of (1.1) from the
rescaled operator of (2.8).
-/

section

namespace Papers.arxiv_2607_21798

open QuantumInformation Matrix

/-- The usual Pauli matrix at site `i`, with eigenvalues ±1. -/
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis

/-- The axis indexed by 0 is the Pauli X matrix. -/
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl

/-- The axis indexed by 1 is the Pauli Y matrix. -/
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl

/-- The axis indexed by 2 is the Pauli Z matrix. -/
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl

/-- Spin one half along a Cartesian axis at one site. -/
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i

/-- The sum of local spins along a single axis. -/
noncomputable def collectiveSpin (n : ℕ) (axis : Fin 3) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i, siteSpin axis i

/-- The sum of the three squared collective Cartesian spin operators. -/
noncomputable def totalSpinSquared (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis, (collectiveSpin n axis) ^ 2

/-- Isotropic spin coupling summed over the unordered pairs of distinct sites. -/
noncomputable def pairInteraction (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
    if i < j then siteSpin axis i * siteSpin axis j else 0

/-- The unordered pair interaction in computational coordinates. -/
theorem pairInteraction_def (n : ℕ) :
    pairInteraction n = ∑ a : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
      if i < j then siteSpin a i * siteSpin a j else 0 := by simp [pairInteraction]

/-- The ferromagnetic pair Hamiltonian in (1.1). -/
noncomputable def pairHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • pairInteraction n

/-- The shifted and doubled Casimir normalization used in (2.8). -/
noncomputable def workingHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n

/-- The working Hamiltonian acts as minus the total-spin Casimir divided by the number of sites. -/
theorem workingHamiltonian_def (n : ℕ+) :
    workingHamiltonian n = (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n := by
  simp [workingHamiltonian]

private theorem sitePauli_mul_self {n : ℕ} (a : Fin 3) (i : Fin n) :
    sitePauli a i * sitePauli a i = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using pauliXOp_comp_self i
  · rw [sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using pauliYOp_comp_self i
  · rw [sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using pauliZOp_comp_self i

private theorem sitePauli_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (sitePauli a i) (sitePauli a j) := by
  change sitePauli a i * sitePauli a j = sitePauli a j * sitePauli a i
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using sub_eq_zero.mp (commutatorOp_pauliXOp i j)
  · rw [sitePauli_y, sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using sub_eq_zero.mp (commutatorOp_pauliYOp i j)
  · rw [sitePauli_z, sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using sub_eq_zero.mp (commutatorOp_pauliZOp i j)

/-- The three Pauli jumps, with the spin normalization, are Hermitian. -/
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by norm_num [IsSelfAdjoint] : IsSelfAdjoint (1 / 2 : ℂ))
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, toEuclideanLin_pauliSiteX]
    exact isSymmetric_pauliXOp i
  · rw [sitePauli_y, toEuclideanLin_pauliSiteY]
    exact isSymmetric_pauliYOp i
  · rw [sitePauli_z, toEuclideanLin_pauliSiteZ]
    exact isSymmetric_pauliZOp i

/-- The collective spin along a fixed Cartesian axis is an observable. -/
theorem collectiveSpin_isHermitian (n : ℕ) (a : Fin 3) : (collectiveSpin n a).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun i _ ↦ siteSpin_isHermitian a i

/-- The squared total spin is Hermitian. -/
theorem totalSpinSquared_isHermitian (n : ℕ) : (totalSpinSquared n).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun a _ ↦ (collectiveSpin_isHermitian n a).pow 2

/-- The local spin components along a fixed axis commute. -/
theorem siteSpin_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (siteSpin a i) (siteSpin a j) := by
  change siteSpin a i * siteSpin a j = siteSpin a j * siteSpin a i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, (sitePauli_commute a i j).eq]

/-- Each local Cartesian spin squares to one quarter times the identity. -/
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    (siteSpin a i)^2 = (1 / 4 : ℂ) • 1 := by
  rw [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, sitePauli_mul_self, smul_smul]
  norm_num

/-- The one-site Casimir in Appendix A.3.1, embedded in an arbitrary number of sites. -/
theorem site_casimir {n : ℕ} (i : Fin n) :
    (∑ a, (siteSpin a i)^2) = (3 / 4 : ℂ) • 1 := by
  simp only [siteSpin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

private theorem sum_sq_expand {n : ℕ} {R : Type*} [Ring R]
    (f : Fin n → R) (hc : ∀ i j, Commute (f i) (f j)) :
    (∑ i, f i)^2 = (∑ i, f i ^ 2) +
      ((∑ i, ∑ j, if i < j then f i * f j else 0) +
       (∑ i, ∑ j, if i < j then f i * f j else 0)) := by
  classical
  let g (i j : Fin n) := if i < j then f i * f j else 0
  have h (i j : Fin n) :
      f i * f j = (if i = j then f i ^ 2 else 0) + (g i j + g j i) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [g, hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp [g, pow_two]
    · simp [g, hji, ne_of_gt hji, not_lt_of_gt hji, (hc i j).eq]
  rw [pow_two, Fintype.sum_mul_sum]
  have hsum :
      (∑ i, ∑ j, f i * f j) =
        ∑ i, ∑ j, ((if i = j then f i ^ 2 else 0) + (g i j + g j i)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g j i)]
  simp [g]

/-- Expansion of total spin into the on-site Casimirs and unordered pair interactions. -/
theorem totalSpinSquared_eq (n : ℕ) :
    totalSpinSquared n = (3 * n / 4 : ℂ) • 1 + (2 : ℂ) • pairInteraction n := by
  unfold totalSpinSquared collectiveSpin pairInteraction
  have hex (a : Fin 3) := sum_sq_expand (siteSpin (n := n) a) (siteSpin_commute a)
  simp_rw [hex, siteSpin_sq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- The two-site total spin consists of the two on-site Casimirs and twice the spin coupling. -/
theorem two_site_casimir :
    totalSpinSquared 2 = (3 / 2 : ℂ) • 1 +
      (2 : ℂ) • (∑ a : Fin 3, siteSpin a (0 : Fin 2) * siteSpin a (1 : Fin 2)) := by
  rw [totalSpinSquared_eq]
  norm_num [pairInteraction, Fin.sum_univ_two]

/-- Appendix A.3.3 as an equality of the matrices in the computational basis. -/
theorem pairHamiltonian_eq_casimir (n : ℕ+) :
    pairHamiltonian n =
      (3 / 8 : ℂ) • 1 - (1 / (2 * (n : ℕ)) : ℂ) • totalSpinSquared n := by
  rw [pairHamiltonian, totalSpinSquared_eq]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp
  ring

/-- Exact affine relation between the two Hamiltonians at the operator level. -/
theorem pairHamiltonian_eq_working (n : ℕ+) :
    pairHamiltonian n = (3 / 8 : ℂ) • 1 + (1 / 2 : ℂ) • workingHamiltonian n := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp

/-- Both normalizations in (1.1) and (2.8) define Hermitian Hamiltonians. -/
theorem hamiltonians_isHermitian (n : ℕ+) :
    (pairHamiltonian n).IsHermitian ∧ (workingHamiltonian n).IsHermitian := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have h := totalSpinSquared_isHermitian (n : ℕ)
  exact ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (h.smul (by simp [IsSelfAdjoint])), h.smul (by simp [IsSelfAdjoint])⟩

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.Main -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The spectral-gap statements

The proof target is `WorkingGapStatement`, with Hamiltonian `−S_tot²/n` and inverse temperature
β in the Gibbs weight `exp(−β H)`. The pair Hamiltonian of Eq. (1.1) uses inverse temperature
`2 * β` for the same dynamics, as proved in `HamiltonianRescaling`.
The minimal positive eigenvalue is characterized by attainment and minimality. The inverse
system size is only evaluated at positive system sizes, and every asymptotic bound is taken
at fixed inverse temperature along the full positive-integer sequence.
-/

section

namespace Papers.arxiv_2607_21798

open Filter Asymptotics

/-- The Heisenberg-picture generator of Eq. (1.1) with all `3n` local spin jumps. -/
noncomputable def pairDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (pairHamiltonian n) (hamiltonians_isHermitian n).1
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β

/-- The generator for the rescaled Hamiltonian in Section 2, with identical local jumps. -/
noncomputable def workingDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (workingHamiltonian n) (hamiltonians_isHermitian n).2
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β

/-- The spectral gap is the least strictly positive eigenvalue of the dissipative operator `−L`. -/
def IsDaviesGap {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g

/-- Characterization of the spectral gap as the least positive eigenvalue of the dissipation. -/
theorem isDaviesGap_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) :
    IsDaviesGap L g ↔ IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g := Iff.rfl

/-- A gap satisfying the definition is positive and is an actual eigenvalue. -/
theorem IsDaviesGap.eigenvalue {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g : ℝ} (h : IsDaviesGap L g) :
    0 < g ∧ Module.End.HasEigenvalue (-L) (g : ℂ) := h.1

/-- The minimum characterization determines at most one gap. -/
theorem IsDaviesGap.unique {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g h : ℝ} (hg : IsDaviesGap L g) (hh : IsDaviesGap L h) : g = h :=
  IsLeast.unique hg hh

/-- The three size-asymptotic clauses of Theorem 1.1 for the specified sequence of gaps. -/
def GapRegimes (β : ℝ) (gap : ℕ+ → ℝ) : Prop :=
  (β < 2 → gap =Θ[atTop] (fun _ ↦ (1 : ℝ))) ∧
  (2 < β → gap =Θ[atTop] (fun n ↦ (((n : ℕ) : ℝ))⁻¹)) ∧
  (β = 2 → (fun n : ℕ+ ↦ (((n : ℕ) : ℝ))⁻¹) =O[atTop] gap ∧
    gap =O[atTop] (fun n ↦ (Real.sqrt (n : ℕ))⁻¹))

/-- Literal reading of Theorem 1.1 in Eq. (1.1) units, recorded for the source audit. -/
def PrintedGapStatement : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∃ gap : ℕ+ → ℝ, (∀ n, IsDaviesGap (pairDavies n β) (gap n)) ∧
    GapRegimes β gap

/-- The main proof target. Here β is measured in the units of the Hamiltonian `−S_tot²/n`. -/
def WorkingGapStatement : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∃ gap : ℕ+ → ℝ, (∀ n, IsDaviesGap (workingDavies n β) (gap n)) ∧
    GapRegimes β gap

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.KMSVariational -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The finite-dimensional KMS Rayleigh principle

The least nonzero eigenvalue is attained on the orthogonal complement of the kernel.
We equip matrices with their physical KMS inner product only locally in the proof,
so their usual operator norm remains available to other results.
-/

section

namespace Papers.arxiv_2607_21798

open Matrix ComplexConjugate
open scoped InnerProductSpace

private theorem rayleigh_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} {r : ℝ} {x : E} (hx : x ≠ 0) (he : T x = (r : ℂ) • x) :
    (inner ℂ (T x) x).re / ‖x‖ ^ 2 = r := by
  rw [he, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, show (inner ℂ x x).re = ‖x‖ ^ 2
    from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  simp [hx]

private theorem rayleigh_on_complement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re) {x : E} (hx : x ≠ 0)
    (hxK : x ∈ (LinearMap.ker T)ᗮ) :
    ∃ g : ℝ, IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue T (r : ℂ)} g ∧
      IsLeast {r : ℝ | ∃ y : E, y ≠ 0 ∧ y ∈ (LinearMap.ker T)ᗮ ∧
        r = (inner ℂ (T y) y).re / ‖y‖ ^ 2} g := by
  let K := (LinearMap.ker T)ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → T y ∈ K := by
    intro y _ v hv
    rw [← hT, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := T.restrict hinv
  have hs : S.IsSymmetric := hT.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hxK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  have : Nonempty {y : K // y ≠ 0} := ⟨⟨⟨x, hxK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let g := ⨅ y, q y
  have hq : ∀ y, 0 ≤ q y := fun y ↦ div_nonneg (hp (y : K)) (sq_nonneg _)
  have hle (y : K) (hy : y ≠ 0) : g ≤ (inner ℂ (S y) y).re / ‖y‖ ^ 2 :=
    ciInf_le (f := q) ⟨(0 : ℝ), by rintro _ ⟨z, rfl⟩; exact hq z⟩ ⟨y, hy⟩
  have hEig : Module.End.HasEigenvalue S (g : ℂ) := hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := hEig.exists_hasEigenvector
  have hev : S v = (g : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have hev' : T v = (g : ℂ) • (v : E) := congrArg Subtype.val hev
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hg₀ : g ≠ 0 := by
    intro heq
    have hvK : (v : E) ∈ LinearMap.ker T := by simpa [heq, LinearMap.mem_ker] using hev'
    exact hvne (inner_self_eq_zero.mp (v.property v hvK))
  have hpos : 0 < g := lt_of_le_of_ne (le_ciInf hq) hg₀.symm
  have hval : Module.End.HasEigenvalue T (g : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hev', hvne⟩
  refine ⟨g, ⟨⟨hpos, hval⟩, ?_⟩, ⟨⟨v, hvne, v.property,
    (rayleigh_of_eigen hvne hev').symm⟩, ?_⟩⟩
  · rintro r ⟨hr, he⟩
    obtain ⟨y, hy, hy₀⟩ := he.exists_hasEigenvector
    have hyK : y ∈ K := by
      intro z hz
      apply hT.orthogonalFamily_eigenspaces (show (0 : ℂ) ≠ r from
        Ne.symm (Complex.ofReal_ne_zero.mpr hr.ne')) ⟨z, ?_⟩ ⟨y, hy⟩
      simpa only [Module.End.eigenspace_zero] using hz
    calc g ≤ (inner ℂ (T y) y).re / ‖y‖ ^ 2 :=
            hle ⟨y, hyK⟩ (fun h ↦ hy₀ (congrArg Subtype.val h))
         _ = r := rayleigh_of_eigen hy₀ (Module.End.mem_eigenspace_iff.mp hy)
  · rintro _ ⟨y, hy, hyK, rfl⟩
    exact hle ⟨y, hyK⟩ (fun h ↦ hy (congrArg Subtype.val h))

/-- The inner product on the full space of physical observables for a faithful Gibbs state. -/
@[expose, instance_reducible] noncomputable def kmsCore {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    InnerProductSpace.Core ℂ (Matrix d d ℂ) where
  inner := gibbsKMS H β
  conj_inner_symm x y := gibbsKMS_conj H β y x
  re_inner_nonneg := gibbsKMS_self_nonneg hH β
  add_left x y z := by
    simp [gibbsKMS, Matrix.mul_add, Matrix.add_mul, add_div]
  smul_left x y r := by
    simp [gibbsKMS, mul_div_assoc]
  definite x h := (gibbsKMS_self_eq_zero_iff hH β x).mp h

/-- Fact 2.1. For a KMS-symmetric dissipative generator the smallest positive
eigenvalue exists and is the attained minimum over nonzero kernel-orthogonal observables,
provided that at least one such observable exists. -/
theorem exists_isDaviesGap_kms_rayleigh {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : Module.End ℂ (Matrix d d ℂ))
    (hs : ∀ X Y, gibbsKMS H β ((-L) X) Y = gibbsKMS H β X ((-L) Y))
    (hp : ∀ X, 0 ≤ (gibbsKMS H β X ((-L) X)).re)
    {X : Matrix d d ℂ} (hx : X ≠ 0)
    (horth : ∀ Y, L Y = 0 → gibbsKMS H β Y X = 0) :
    ∃ g, IsDaviesGap L g ∧ IsLeast {r : ℝ | ∃ Y : Matrix d d ℂ, Y ≠ 0 ∧
      (∀ A, L A = 0 → gibbsKMS H β A Y = 0) ∧
      r = (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re} g := by
  let C : InnerProductSpace.Core ℂ (Matrix d d ℂ) := kmsCore hH β
  let : NormedAddCommGroup (Matrix d d ℂ) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Matrix d d ℂ) := InnerProductSpace.ofCore (inferInstance :
    PreInnerProductSpace.Core ℂ (Matrix d d ℂ))
  have hs' : (-L).IsSymmetric := hs
  have hp' : ∀ Y, 0 ≤ (inner ℂ ((-L) Y) Y).re :=
    fun Y ↦ by change 0 ≤ (gibbsKMS H β ((-L) Y) Y).re; rw [hs]; exact hp _
  have hmem (Y : Matrix d d ℂ) : Y ∈ (LinearMap.ker (-L))ᗮ ↔
      ∀ A, L A = 0 → gibbsKMS H β A Y = 0 := by
    simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    rfl
  obtain ⟨g, hg, hmin⟩ := rayleigh_on_complement hs' hp' hx ((hmem X).mpr horth)
  refine ⟨g, (isDaviesGap_iff L g).mpr hg, ?_⟩
  have hquot (Y : Matrix d d ℂ) : (inner ℂ ((-L) Y) Y).re / ‖Y‖ ^ 2 =
      (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (gibbsKMS H β ((-L) Y) Y).re / _ = _
    rw [hs]
    rfl
  simpa only [hmem, hquot] using hmin

/-- A nonzero KMS-orthogonal test observable bounds the actual positive spectral gap. -/
theorem exists_isDaviesGap_le_rayleigh {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) (L : Module.End ℂ (Matrix d d ℂ))
    (hs : ∀ X Y, gibbsKMS H β ((-L) X) Y = gibbsKMS H β X ((-L) Y))
    (hp : ∀ X, 0 ≤ (gibbsKMS H β X ((-L) X)).re) {X : Matrix d d ℂ} (hx : X ≠ 0)
    (horth : ∀ Y, L Y = 0 → gibbsKMS H β Y X = 0) :
    ∃ g, IsDaviesGap L g ∧ g ≤ (gibbsKMS H β X ((-L) X)).re / (gibbsKMS H β X X).re := by
  obtain ⟨g, hg, hmin⟩ := exists_isDaviesGap_kms_rayleigh hH β L hs hp hx horth
  exact ⟨g, hg, hmin.2 ⟨X, hx, horth, rfl⟩⟩

end Papers.arxiv_2607_21798
end
end

/-! phase.FilterRayleigh -/
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMissionPort Papers.arxiv_2607_21798

private theorem kms_conj {n : ℕ} (β : ℝ) (X Y : Op n) :
    (starRingEnd ℂ) (kmsInner β X Y) = kmsInner β Y X := by
  simpa only [kmsInner_eq_gibbsKMS] using gibbsKMS_conj (Hn n) β X Y

/-- Symmetry and positivity hold for every KMS-related filter, even when its rate vanishes. -/
theorem filter_symmetric_positive {n : ℕ} (β : ℝ) {f : ℝ → ℂ} (hf : KMSRel f) :
    (∀ X Y : Op n, kmsInner β (-LD β f n X) Y = kmsInner β X (-LD β f n Y)) ∧
    (∀ X : Op n, 0 ≤ dirichlet β (LD β f n) X) := by
  constructor
  · intro X Y
    have h := congrArg (starRingEnd ℂ) (filter_bilinear f hf β n Y X)
    rw [filter_bilinear f hf β n X Y]
    simpa only [map_div₀, map_one, map_ofNat, map_mul, map_sum, Complex.conj_ofReal, kms_conj] using h
  · intro X
    rw [filter_energy f hf]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun w _ => Finset.sum_nonneg
      fun k _ => mul_nonneg (sq_nonneg _) ((missionKMSCore n β).re_inner_nonneg _))

/-- For a positive KMS-symmetric dissipation, the real spectral gap used by the
phase mission agrees with the earlier paper's least positive eigenvalue. -/
private theorem specGap_of_attained {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n)) {g : ℝ}
    (hs : ∀ X Y, kmsInner β (-L X) Y = kmsInner β X (-L Y))
    (hp : ∀ X, 0 ≤ dirichlet β L X) (hg : IsDaviesGap L g) : specGap L = g := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  have sym : (-L).IsSymmetric := hs
  have pos : (-L).IsPositive := ⟨sym, fun X => by
    change 0 ≤ (kmsInner β (-L X) X).re
    rw [hs]
    exact hp X⟩
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨-(g : ℂ), neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hg.eigenvalue.1.ne'),
      Module.End.hasEigenvalue_neg_iff.mp hg.eigenvalue.2, by simp⟩
  · rintro _ ⟨z, hz, he, rfl⟩
    have e : (-L).HasEigenvalue (-z) := Module.End.hasEigenvalue_neg_iff.mpr (by simpa)
    have realSpectrum {μ : ℂ} (hμ : (-L).HasEigenvalue μ) :
        ∃ r : ℝ, 0 ≤ r ∧ (r : ℂ) = μ := by
      obtain ⟨i, hi⟩ := sym.exists_eigenvalues_eq rfl hμ
      exact ⟨_, pos.nonneg_eigenvalues rfl i, hi⟩
    obtain ⟨r, hr, hrμ⟩ := realSpectrum e
    have hne : r ≠ 0 := by
      rintro rfl
      exact hz (by simpa using hrμ.symm)
    have bound := hg.2 (show 0 < r ∧ (-L).HasEigenvalue (r : ℂ) from
      ⟨lt_of_le_of_ne hr hne.symm, hrμ.symm ▸ e⟩)
    have hreal : r = -z.re := by simpa using congrArg Complex.re hrμ
    exact hreal ▸ bound

/-- The public spectral gap is attained by a KMS Rayleigh quotient on the
orthogonal complement of the kernel. The witness ensures this complement is nonzero. -/
theorem specGap_least_quotient {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (hs : ∀ X Y, kmsInner β (-L X) Y = kmsInner β X (-L Y))
    (hp : ∀ X, 0 ≤ dirichlet β L X) {X : Op n} (hx : X ≠ 0)
    (ho : ∀ Y, L Y = 0 → kmsInner β Y X = 0) :
    IsLeast {r : ℝ | ∃ Y : Op n, Y ≠ 0 ∧
      (∀ A, L A = 0 → kmsInner β A Y = 0) ∧ r = dirichlet β L Y / kmsNormSq β Y}
      (specGap L) := by
  obtain ⟨g,hg,hmin⟩ := exists_isDaviesGap_kms_rayleigh (Hn_isHermitian n) β L
    (fun A B => by simpa only [← kmsInner_eq_gibbsKMS, LinearMap.neg_apply] using hs A B)
    (fun A => by simpa only [dirichlet, kmsInner_eq_gibbsKMS, LinearMap.neg_apply] using hp A)
    hx (fun A h => by simpa only [kmsInner_eq_gibbsKMS] using ho A h)
  rw [specGap_of_attained β L hs hp hg]
  simpa only [dirichlet, kmsNormSq, kmsInner_eq_gibbsKMS, LinearMap.neg_apply] using hmin

end PhaseDiagram
end

/-! phase.GaussianKernelOverlap -/
section
open Real Matrix MFHeisGibbs MeasureTheory ProbabilityTheory
namespace PhaseDiagram

/-- Completing the square separates suppression between different Bohr frequencies
from an expectation over the fixed Gaussian used in `bSigma`. -/
theorem gaussian_kernel_overlap (f : ℝ → ℂ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (ν μ : ℝ) :
    oftKernel β s f ν μ =
      Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2)) *
        ∫ u : ℝ, ‖f (u + β * ((ν + μ)/2))‖ ^ 2 ∂(gaussianReal (s^2/2) (s^2).toNNReal) := by
  let m := (ν + μ)/2
  let c := s^2/2 - β*m
  let E := Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2))
  let G := fun u : ℝ => gaussianPDFReal (s^2/2) (s^2).toNNReal u * ‖f (u + β*m)‖^2
  have hv : (s^2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hs)).ne'
  have hco : ((s^2).toNNReal : ℝ) = s^2 := by simp [sq_nonneg]
  have hsqrt : Real.sqrt (2 * Real.pi * s^2) = Real.sqrt (2 * Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have product (ω : ℝ) : gHat β s (ω-ν) * gHat β s (ω-μ) =
      β * E * gaussianPDFReal (s^2/2) (s^2).toNNReal (β*ω+c) := by
    simp only [gHat, gaussianPDFReal, hco, hsqrt]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity), ← Real.exp_add]
    dsimp only [E, c, m]
    have hpow : - (β^2 * (ω-ν)^2) / (4*s^2) + - (β^2 * (ω-μ)^2) / (4*s^2) =
        - (β*(ν-μ))^2 / (8*s^2) + - (β*ω+(s^2/2 - β*((ν+μ)/2))-s^2/2)^2 / (2*s^2) := by
      field_simp
      ring
    rw [hpow, Real.exp_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hshift : (∫ ω : ℝ, G (β*ω+c)) = β⁻¹ * ∫ u, G u := by
    change (∫ ω : ℝ, (fun y => G (y+c)) (β*ω)) = _
    have eq := Measure.integral_comp_mul_left (fun y => G (y+c)) β
    simpa only [integral_add_right_eq_self G c, abs_of_pos (inv_pos.mpr hβ), smul_eq_mul] using eq
  rw [integral_gaussianReal_eq_integral_smul hv]
  change oftKernel β s f ν μ = E * ∫ u, G u
  calc
    _ = ∫ ω : ℝ, (β*E) * G (β*ω+c) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [mul_assoc, product]
      simp only [G, show β*ω+c+β*m=β*ω+s^2/2 by dsimp [c]; ring]
      ring
    _ = _ := by rw [integral_const_mul, hshift]; field_simp

end PhaseDiagram
end

/-! phase.GaussianBalance -/
section
open MeasureTheory ProbabilityTheory MFHeisGibbs
namespace PhaseDiagram

private theorem squared_filter_reverse {f : ℝ → ℂ} (hf : KMSRel f) (x : ℝ) :
    ‖f (-x)‖^2 = Real.exp x * ‖f x‖^2 := by
  conv_lhs => rw [hf.2 (-x), neg_neg]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_conj, mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]

/-- Reflecting the integration variable about the shifted Gaussian gives the
modular balance law for every frequency pair, including unequal frequencies. -/
theorem oft_kernel_reflect {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : KMSRel f) (u v : ℝ) :
    oftKernel β s f (-u) (-v) = Real.exp (β*(u+v)/2) * oftKernel β s f u v := by
  let c := -(s^2/β)
  let G (a b t : ℝ) := ‖f (β*t+s^2/2)‖^2 * gHat β s (t-a) * gHat β s (t-b)
  have reflect (t : ℝ) : G (-u) (-v) (-t+c) = Real.exp (β*(u+v)/2) * G u v t := by
    have arg : β*(-t+c)+s^2/2 = -(β*t+s^2/2) := by dsimp [c]; field_simp; ring
    dsimp only [G]
    rw [arg, squared_filter_reverse hf]
    simp only [gHat]
    let M := Real.sqrt (β/(s*Real.sqrt (2*Real.pi)))
    let p (t : ℝ) := -(β^2*t^2)/(4*s^2)
    change Real.exp _ * _ * (M * Real.exp (p _)) * (M * Real.exp (p _)) =
      Real.exp _ * (_ * (M * Real.exp (p _)) * (M * Real.exp (p _)))
    have exponent : β*t+s^2/2 + p (-t+c- -u) + p (-t+c- -v) =
        β*(u+v)/2 + p (t-u) + p (t-v) := by
      dsimp [c,p]
      field_simp
      ring
    have coeff := congrArg Real.exp exponent
    simp only [Real.exp_add] at coeff ⊢
    linear_combination (‖f (β*t+s^2/2)‖^2 * M^2) * coeff
  change (∫ t, G (-u) (-v) t) = _ * ∫ t, G u v t
  calc
    _ = ∫ t : ℝ, G (-u) (-v) (-t+c) := by
      exact ((integral_neg_eq_self (fun z : ℝ => G (-u) (-v) (z+c)) volume).trans
        (integral_add_right_eq_self (G (-u) (-v)) c)).symm
    _ = _ := by simp_rw [reflect]; rw [integral_const_mul]

theorem oft_diagonal_bounds {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) (u : ℝ) :
    0 ≤ oftKernel β s f u u ∧ oftKernel β s f u u ≤ 1 := by
  rw [gaussian_kernel_overlap f hβ hs]
  simp only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero,
    one_mul]
  constructor
  · exact integral_nonneg fun _ => sq_nonneg _
  · have bound (x : ℝ) : ‖f x‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf.2.1 x) 2
    exact le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun _ => bound _)) (by simp)

/-- Finite-temperature normalized KMS filters are nonzero everywhere.
Consequently every diagonal entry of the integrated kernel is strictly positive. -/
theorem oft_diagonal_pos {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) (u : ℝ) : 0 < oftKernel β s f u u := by
  let μ := gaussianReal (s^2/2) (s^2).toNNReal
  let g (x : ℝ) := ‖f (x+β*((u+u)/2))‖^2
  have positive (x : ℝ) : 0 < g x := by
    let y := x+β*((u+u)/2)
    have hM : 0 < ‖fM y‖^2 := by unfold fM; split_ifs <;> simp [Real.exp_ne_zero]
    exact (mul_pos hf.2.2 hM).trans_le (rate_comparison hf y).1
  have hint : Integrable g μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    · exact ((hf.1.1.comp (continuous_id.add continuous_const)).norm.pow 2).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (positive x)]
      simpa [g] using pow_le_pow_left₀ (norm_nonneg _) (hf.2.1 (x+β*((u+u)/2))) 2
  rw [gaussian_kernel_overlap f hβ hs]
  simp only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, one_mul]
  apply (integral_pos_iff_support_of_nonneg (fun x => (positive x).le) hint).2
  have hsupp : Function.support g = Set.univ := Set.eq_univ_of_forall fun x => (positive x).ne'
  simp [hsupp, μ]

end PhaseDiagram
end

/-! phase.SamplerBalance -/
section
open Matrix MFHeisGibbs DaviesMissionPort
open scoped InnerProductSpace ComplexConjugate
namespace PhaseDiagram

private theorem kms_left_mul {n : ℕ} (β : ℝ) (A X Y : Op n) (ha : Aᴴ=A) (hc : Commute (rhoPow β (1/2) n) A) :
    kmsInner β (A*X) Y = kmsInner β X (A*Y) := by
  simp only [kmsInner, conjTranspose_mul, ha, mul_assoc]
  rw [hc.symm.left_comm]

private theorem kms_right_mul {n : ℕ} (β : ℝ) (A X Y : Op n) (ha : Aᴴ=A) (hc : Commute (rhoPow β (1/2) n) A) :
    kmsInner β (X*A) Y = kmsInner β X (Y*A) := by
  simp only [kmsInner, conjTranspose_mul, ha, mul_assoc]
  rw [hc.left_comm, Matrix.trace_mul_comm A]
  simp only [mul_assoc]

private theorem hermitian_rate {n : ℕ} (k : ℝ → ℝ → ℂ) (hk : ∀ u v, star (k u v) = k v u) :
    (frequencyTransition k n 1)ᴴ = frequencyTransition k n 1 := by
  simp only [frequencyTransition, LinearMap.sum_apply, LinearMap.smul_apply, conjTranspose_sum,
    conjTranspose_smul, conjMap, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_mul,
    conjTranspose_conjTranspose, mul_one, hk]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]

private theorem weighted_lindblad_balance {n : ℕ} (β : ℝ) (k : ℝ → ℝ → ℂ)
    (hr : ∀ u v, k (-u) (-v) = star (k u v) * (Real.exp (β*(u+v)/2):ℂ))
    (ha : ∀ u v, star (k u v) = k v u) (X Y : Op n) :
    kmsInner β X (lindbladOf (frequencyTransition k n) Y) = kmsInner β (lindbladOf (frequencyTransition k n) X) Y := by
  let T := frequencyTransition k n
  let D := T 1
  have ha' : Dᴴ=D := hermitian_rate k ha
  have hc : Commute (rhoPow β (1/2) n) D := by
    open scoped Matrix.Norms.L2Operator in
    have h := covariant_rate_commutes T ((frequency_transition_covariant k n) 1)
    exact ((h.smul_left _).exp_left).smul_left _
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  change inner ℂ X (T Y - (1/2:ℂ) • (D*Y + Y*D)) = inner ℂ (T X - (1/2:ℂ) • (D*X + X*D)) Y
  simp only [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, inner_add_right, inner_add_left, map_div₀, map_one, map_ofNat]
  change kmsInner β X (T Y) - (1/2:ℂ) * (kmsInner β X (D*Y) + kmsInner β X (Y*D)) = _
  rw [frequency_gain_balance β k hr, ← kms_left_mul β D X Y ha' hc, ← kms_right_mul β D X Y ha' hc]
  rfl

private theorem coherent_reflect {f : ℝ → ℂ} (hf : KMSRel f) (β u v : ℝ) :
    star (f (β * -u)) * f (β * -v) = star (star (f (β*u))*f (β*v)) * (Real.exp (β*(u+v)/2):ℂ) := by
  have e (x : ℝ) : f (β * -x) = (Real.exp (β*x/2) : ℂ) * star (f (β*x)) := by
    simpa only [mul_neg, neg_neg, Complex.star_def] using hf.2 (-(β*x))
  rw [e, e, show β*(u+v)/2 = β*u/2 + β*v/2 by ring, Real.exp_add]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem coherent_KMS_symmetric {f : ℝ → ℂ} (hf : KMSRel f) (β : ℝ) (n : ℕ) (X Y : Op n) :
    kmsInner β X (LC β f n Y) = kmsInner β (LC β f n X) Y := by
  unfold LC
  rw [coherent_transition]
  exact weighted_lindblad_balance β _ (coherent_reflect hf β) (fun u v => by simp [mul_comm]) X Y

theorem oft_KMS_symmetric {f : ℝ → ℂ} (hf : KMSRel f) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (n : ℕ) (X Y : Op n) : kmsInner β X (LF β s f n Y) = kmsInner β (LF β s f n X) Y := by
  unfold LF
  rw [oft_transition]
  apply weighted_lindblad_balance
  · intro u v
    simp [oft_kernel_reflect hβ hs hf, mul_comm]
  · intro u v
    simp only [Complex.star_def, Complex.conj_ofReal]
    congr 1
    unfold oftKernel
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with t
    ring

theorem hot_KMS_symmetric {n : ℕ} (f : ℝ → ℂ) (s : ℝ) (X Y : Op n) :
    kmsInner 0 X (LF0 s f n Y) = kmsInner 0 (LF0 s f n X) Y := by
  have hc (A : Op n) : Commute (rhoPow 0 (1/2) n) A := by simp [rhoPow, Commute, SemiconjBy]
  have localEq (i : Fin n) (a : Fin 3) :
      kmsInner 0 X (pauliAt i a * Y * pauliAt i a) = kmsInner 0 (pauliAt i a * X * pauliAt i a) Y := by
    rw [← kms_right_mul 0 _ _ _ (pauliAt_isHermitian i a).eq (hc _), ← kms_left_mul 0 _ _ _ (pauliAt_isHermitian i a).eq (hc _), mul_assoc]
  let C := missionKMSCore n 0
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  change inner ℂ X (LF0 s f n Y) = inner ℂ (LF0 s f n X) Y
  simp only [LF0, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, conjMap, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.id_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_sum, sum_inner, inner_sub_left, inner_sub_right]
  simp only [show ∀ i a, inner ℂ X (pauliAt i a * Y * pauliAt i a) = inner ℂ (pauliAt i a * X * pauliAt i a) Y from localEq]

end PhaseDiagram
end

/-! phase.HilbertSchmidtCovariance -/
section
open Matrix MFHeisGibbs
namespace PhaseDiagram

/-- The mission defines the adjoint by matrix units. This is its trace duality formula. -/
theorem hsAdjoint_trace {n : ℕ} (L : Module.End ℂ (Op n)) (A B : Op n) :
    (Aᴴ * hsAdjoint L B).trace = ((L A)ᴴ * B).trace := by
  have single (i j : Fin n → Bool) (z : ℂ) : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have entry (i j : Fin n → Bool) (z : ℂ) :
      ((Matrix.single i j z)ᴴ * hsAdjoint L B).trace = ((L (Matrix.single i j z))ᴴ * B).trace := by
    simp only [single i j z, map_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]
    simp [Matrix.trace_single_mul, hsAdjoint]
  rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, entry]

/-- Hilbert–Schmidt duality transports covariance through a unitary conjugation. -/
theorem hsAdjoint_unitary_covariant {n : ℕ} (L : Module.End ℂ (Op n))
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (h : ∀ X, L (Unitary.conjStarAlgAut ℂ _ U X) = Unitary.conjStarAlgAut ℂ _ U (L X)) (X : Op n) :
    let φ := Unitary.conjStarAlgAut ℂ _ U
    hsAdjoint L (φ X) = φ (hsAdjoint L X) := by
  intro φ
  have tr (W : Op n) : (φ W).trace = W.trace := by
    change (U.val * W * U.valᴴ).trace = _
    rw [Matrix.trace_mul_cycle, (show U.valᴴ * U.val = 1 from U.property.1), one_mul]
  have tr_pair (A B : Op n) : ((φ A)ᴴ * φ B).trace = (Aᴴ * B).trace := by
    have hstar : (φ A)ᴴ = φ Aᴴ := (map_star φ A).symm
    rw [hstar, ← map_mul, tr]
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro Y
  obtain ⟨Z,hZ⟩ := φ.surjective Yᴴ
  change φ Z = Yᴴ at hZ
  have hy : Y = (φ Z)ᴴ := by rw [hZ, conjTranspose_conjTranspose]
  change ∀ A, L (φ A) = φ (L A) at h
  rw [hy, hsAdjoint_trace, h, tr_pair, tr_pair, hsAdjoint_trace]

end PhaseDiagram
end

/-! variational.Rayleigh -/
section
/-! # A Rayleigh upper bound for the mission's eigenvalue gap

Restrict the dissipation to the orthogonal complement of its kernel.
A centered nonzero test observable gives an upper bound for the lowest
eigenvalue of this restriction. That eigenvalue is nonzero and hence occurs
in the set defining the mission's extended-real gap.
-/

namespace DaviesMissionPort

open scoped InnerProductSpace

/-- A nonzero trial vector orthogonal to the stationary space bounds the mission
gap by its Rayleigh quotient, for any finite-dimensional symmetric dissipation. -/
theorem gap_le_rayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : Module.End ℂ E) (hs : (-L).IsSymmetric)
    {x : E} (hx : x ≠ 0)
    (hK : x ∈ (LinearMap.ker (-L))ᗮ) :
    DaviesMFHeis.gap L ≤ (((inner ℂ ((-L) x) x).re / ‖x‖ ^ 2 : ℝ) : EReal) := by
  let K := (LinearMap.ker (-L))ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → (-L) y ∈ K := by
    intro y _ v hv
    rw [← hs, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := (-L).restrict hinv
  have hS : S.IsSymmetric := hs.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  let r := ⨅ y, q y
  let T := hS.toSelfAdjoint.val
  have hq (y : {y : K // y ≠ 0}) : -‖T‖ ≤ q y :=
    (abs_le.mp (T.rayleighQuotient_le_norm y)).1
  have hle : r ≤ (inner ℂ ((-L) x) x).re / ‖x‖ ^ 2 :=
    ciInf_le (f := q) ⟨-‖T‖, by rintro _ ⟨z, rfl⟩; exact hq z⟩
      ⟨⟨x, hK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩
  have heig : Module.End.HasEigenvalue S (r : ℂ) := hS.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := heig.exists_hasEigenvector
  have hev : (-L) v = (r : ℂ) • (v : E) :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hr₀ : r ≠ 0 := by
    intro hr
    have hker : (v : E) ∈ LinearMap.ker (-L) := by simpa [hr, LinearMap.mem_ker] using hev
    exact hvne (inner_self_eq_zero.mp (v.property v hker))
  have hmem : -(r : ℂ) ∈ DaviesMFHeis.eigsOn L ⊤ \ {0} := by
    refine ⟨⟨v, by simp, hvne, ?_⟩, neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr₀)⟩
    simpa using congrArg Neg.neg hev
  calc
    DaviesMFHeis.gap L ≤ ((-(-(r : ℂ)).re : ℝ) : EReal) := sInf_le ⟨_, hmem, rfl⟩
    _ = (r : EReal) := by simp
    _ ≤ _ := by exact_mod_cast hle

end DaviesMissionPort
end

/-! variational.Magnetization -/
section
/-! # Rayleigh upper bound with the mission's Gibbs inner product

The spectral gap is defined from eigenvalues of the generator. This lemma
bounds it using the actual Gibbs Dirichlet form of a centered observable.
-/

namespace DaviesMissionPort

open MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace

/-- The Dirichlet quotient of a nonzero observable orthogonal to the kernel
bounds the mission's extended-real gap from above. -/
theorem gap_le_dirichlet {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (hs : ∀ X Y, kmsInner β (-(L X)) Y = kmsInner β X (-(L Y)))
    {X : Op n} (hx : X ≠ 0) (hcent : ∀ A, L A = 0 → kmsInner β A X = 0) :
    gap L ≤ ((dirichlet β L X / kmsNormSq β X : ℝ) : EReal) := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  have hs' : (-L).IsSymmetric := hs
  have hK : X ∈ (LinearMap.ker (-L))ᗮ := by
    intro A hA
    exact hcent A (by simpa using LinearMap.mem_ker.mp hA)
  have hbound := gap_le_rayleigh L hs' hx hK
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)] at hbound
  change gap L ≤ (((kmsInner β (-(L X)) X).re / (kmsInner β X X).re : ℝ) : EReal) at hbound
  rw [hs] at hbound
  exact hbound

/-- The critical magnetization estimate after Dirichlet energy, KMS variance and
stationary-space orthogonality have been verified for the physical model. -/
theorem critical_gap_of_magnetization {n : ℕ} (hn : 0 < n)
    (hs : ∀ X Y, kmsInner 2 (-(Lloc 2 n X)) Y = kmsInner 2 X (-(Lloc 2 n Y)))
    (hcent : ∀ A, Lloc 2 n A = 0 → kmsInner 2 A (Stot n 2) = 0)
    (henergy : dirichlet 2 (Lloc 2 n) (Stot n 2) ≤ n / 4)
    (hvariance : (n : ℝ) * Real.sqrt n / 12288 ≤ kmsNormSq 2 (Stot n 2)) :
    gap (Lloc 2 n) ≤ ((3072 / Real.sqrt n : ℝ) : EReal) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt := Real.sqrt_pos.mpr hn₀
  have hnorm : 0 < kmsNormSq 2 (Stot n 2) := lt_of_lt_of_le (by positivity) hvariance
  have hx : Stot n 2 ≠ 0 := by
    intro hx
    simp [hx, kmsNormSq, kmsInner] at hnorm
  refine (gap_le_dirichlet 2 (Lloc 2 n) hs hx hcent).trans ?_
  apply EReal.coe_le_coe_iff.mpr
  apply (div_le_div_iff₀ hnorm hsqrt).mpr
  calc
    dirichlet 2 (Lloc 2 n) (Stot n 2) * Real.sqrt n ≤ (n / 4 : ℝ) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right henergy hsqrt.le
    _ ≤ 3072 * kmsNormSq 2 (Stot n 2) := by linarith

end DaviesMissionPort
end

/-! variational.Centered -/
section
/-! # Gibbs centering in the mission's Rayleigh bound -/

namespace DaviesMissionPort

open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder

/-- Normalization of the actual physical Gibbs state. -/
theorem trace_gibbs (β : ℝ) (n : ℕ) : (rhoPow β 1 n).trace = 1 := by
  let W := NormedSpace.exp ((-(β : ℂ)) • Hn n)
  have hW : W.IsHermitian := (Hn_isHermitian n).smul
    (show IsSelfAdjoint (-(β : ℂ)) by simp [IsSelfAdjoint]) |>.exp
  have hstar : star W.trace = W.trace := by rw [← Matrix.trace_conjTranspose, hW.eq]
  have ht : ((partition β n : ℝ) : ℂ) = W.trace :=
    Complex.conj_eq_iff_re.mp hstar
  simp only [rhoPow, one_mul, Real.rpow_neg_one, Matrix.trace_smul, smul_eq_mul,
    Complex.ofReal_inv]
  change (partition β n : ℂ)⁻¹ * W.trace = 1
  rw [← ht, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (partition_pos n β).ne')]

/-- Multiplication of the two half densities recovers the normalized Gibbs state. -/
theorem rhoHalf_sq (β : ℝ) (n : ℕ) :
    rhoPow β (1 / 2) n * rhoPow β (1 / 2) n = rhoPow β 1 n := by
  simp only [rhoPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos n β), ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul, ← Complex.ofReal_neg, ← Complex.ofReal_add, one_mul]
  norm_num
  ring_nf
  rw [neg_smul]
  rfl

/-- The KMS pairing with the identity is Gibbs expectation. -/
theorem kmsInner_one (β : ℝ) {n : ℕ} (X : Op n) :
    kmsInner β (1 : Op n) X = (rhoPow β 1 n * X).trace := by
  simp only [kmsInner, Matrix.conjTranspose_one, mul_one, rhoHalf_sq]

/-- Under detailed balance and scalar fixed observables, the mission's spectral
gap is bounded by its precise Dirichlet form divided by Gibbs variance. -/
theorem gap_le_dirichlet_div_variance {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (hs : ∀ X Y, kmsInner β (-(L X)) Y = kmsInner β X (-(L Y)))
    (hk : ∀ A, L A = 0 ↔ ∃ c : ℂ, A = c • (1 : Op n))
    (X : Op n) (hvar : 0 < gibbsVar β X) :
    gap L ≤ ((dirichlet β L X / gibbsVar β X : ℝ) : EReal) := by
  let m := (rhoPow β 1 n * X).trace
  let Y := X - m • (1 : Op n)
  have hY : Y ≠ 0 := by
    intro hy
    change 0 < kmsNormSq β Y at hvar
    simp [hy, kmsNormSq, kmsInner] at hvar
  have hOne : L 1 = 0 := (hk 1).mpr ⟨1, by simp⟩
  have hLY : L Y = L X := by simp [Y, hOne]
  have hOneY : kmsInner β (1 : Op n) Y = 0 := by
    rw [kmsInner_one]
    simp [Y, m, Matrix.mul_sub, trace_gibbs]
  have hcent (A : Op n) (hA : L A = 0) : kmsInner β A Y = 0 := by
    obtain ⟨c, rfl⟩ := (hk A).mp hA
    simpa [kmsInner] using congrArg (fun z : ℂ ↦ star c * z) hOneY
  have hOneLX : kmsInner β (1 : Op n) (-(L X)) = 0 := by
    rw [← hs, hOne]
    simp [kmsInner]
  have henergy : dirichlet β L Y = dirichlet β L X := by
    simp only [dirichlet, hLY]
    have heq : kmsInner β Y (-(L X)) = kmsInner β X (-(L X)) -
        star m * kmsInner β (1 : Op n) (-(L X)) := by
      simp [Y, kmsInner, Matrix.mul_sub, Matrix.sub_mul]
      ring
    rw [heq, hOneLX, mul_zero, sub_zero]
  change gap L ≤ ((dirichlet β L X / kmsNormSq β Y : ℝ) : EReal)
  simpa only [henergy] using gap_le_dirichlet β L hs hY hcent

end DaviesMissionPort
end

/-! phase.Discriminant -/
section
open Matrix MFHeisGibbs DaviesMissionPort
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram

/-- The normalized Gibbs powers multiply with addition of their real exponents. -/
theorem gibbs_power_add (β a b : ℝ) (n : ℕ) :
    rhoPow β a n * rhoPow β b n = rhoPow β (a+b) n := by
  have hc : Commute ((-((a*β:ℝ):ℂ)) • Hn n) ((-((b*β:ℝ):ℂ)) • Hn n) :=
    ((Commute.refl (Hn n)).smul_left _).smul_right _
  simp only [rhoPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos n β), ← Matrix.exp_add_of_commute _ _ hc,
    ← add_smul, add_mul, Complex.ofReal_add, neg_add]
  rw [add_comm (-b) (-a)]

theorem gibbs_power_zero (β : ℝ) (n : ℕ) : rhoPow β 0 n = 1 := by simp [rhoPow]

private noncomputable def quarterMap (β a : ℝ) (n : ℕ) := conjMap (rhoPow β a n) (rhoPow β a n)

private theorem undo_quarter (β a : ℝ) {n : ℕ} (X : Op n) : quarterMap β (-a) n (quarterMap β a n X) = X := by
  change rhoPow β (-a) n * (rhoPow β a n * X * rhoPow β a n) * rhoPow β (-a) n = X
  rw [← mul_assoc (rhoPow β (-a) n), ← mul_assoc (rhoPow β (-a) n), gibbs_power_add, neg_add_cancel,
    gibbs_power_zero, one_mul, mul_assoc, gibbs_power_add, add_neg_cancel, gibbs_power_zero, mul_one]

private theorem conjugate_eval (β : ℝ) {n : ℕ} (L : Module.End ℂ (Op n)) (X : Op n) :
    discriminant β L (quarterMap β (1/4) n X) = quarterMap β (1/4) n (L X) := by
  change quarterMap β (1/4) n (L (quarterMap β (-(1/4)) n (quarterMap β (1/4) n X))) = _
  rw [undo_quarter]

/-- The mission's discriminant is similar to the original generator at every temperature. -/
theorem discriminant_gap {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n)) : specGap (discriminant β L) = specGap L := by
  let Q := quarterMap β (1/4) n
  let R := quarterMap β (-(1/4)) n
  have rq (X : Op n) : R (Q X) = X := undo_quarter β _ X
  have qr (X : Op n) : Q (R X) = X := by simpa only [neg_neg] using undo_quarter β (-(1/4)) X
  have he (z : ℂ) : (discriminant β L).HasEigenvalue z ↔ L.HasEigenvalue z := by
    constructor
    · intro h
      obtain ⟨X,hX⟩ := h.exists_hasEigenvector
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := R X)
      constructor
      · apply Module.End.mem_eigenspace_iff.mpr
        have e := congrArg R hX.apply_eq_smul
        change R (Q (L (R X))) = R (z • X) at e
        simpa only [rq, map_smul] using e
      · intro hzero; apply hX.2; rw [← qr X, hzero, map_zero]
    · intro h
      obtain ⟨X,hX⟩ := h.exists_hasEigenvector
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := Q X)
      constructor
      · apply Module.End.mem_eigenspace_iff.mpr
        rw [conjugate_eval, hX.apply_eq_smul, map_smul]
      · intro hzero; apply hX.2; rw [← rq X, hzero, map_zero]
  simp only [specGap, he]

private theorem quarter_pair {n : ℕ} (β : ℝ) (X Y : Op n) :
    ((quarterMap β (1/4) n X)ᴴ * quarterMap β (1/4) n Y).trace = kmsInner β X Y := by
  let A := rhoPow β (1/4) n
  have adj : Aᴴ = A := (rhoPow_posDef n β (1/4)).isHermitian.eq
  have sq : A*A = rhoPow β (1/2) n := by rw [gibbs_power_add]; norm_num
  change ((A*X*A)ᴴ * (A*Y*A)).trace = _
  rw [conjTranspose_mul, conjTranspose_mul, adj]
  simp only [mul_assoc]
  rw [← mul_assoc A A, sq, ← Matrix.trace_mul_cycle', mul_assoc]
  simp only [kmsInner, mul_assoc]
  rw [Matrix.trace_mul_comm (rhoPow β (1/2) n)]
  simp only [mul_assoc, sq]

/-- KMS symmetry gives Hilbert–Schmidt symmetry after the discriminant transformation. -/
theorem discriminant_trace_symmetric {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (hs : ∀ X Y, kmsInner β X (L Y) = kmsInner β (L X) Y) (X Y : Op n) :
    (Xᴴ * discriminant β L Y).trace = ((discriminant β L X)ᴴ * Y).trace := by
  let Q := quarterMap β (1/4) n
  let R := quarterMap β (-(1/4)) n
  have qr (Z : Op n) : Q (R Z) = Z := by simpa only [neg_neg] using undo_quarter β (-(1/4)) Z
  calc
    _ = ((Q (R X))ᴴ * Q (L (R Y))).trace := by rw [qr]; rfl
    _ = kmsInner β (R X) (L (R Y)) := quarter_pair ..
    _ = kmsInner β (L (R X)) (R Y) := hs ..
    _ = ((Q (L (R X)))ᴴ * Q (R Y)).trace := (quarter_pair ..).symm
    _ = _ := by rw [qr]; rfl

/-- A unital KMS-symmetric Heisenberg generator fixes the Gibbs state in the adjoint picture. -/
theorem gibbs_stationary {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n)) (h1 : L 1=0)
    (hs : ∀ X Y, kmsInner β X (L Y) = kmsInner β (L X) Y) : hsAdjoint L (rhoPow β 1 n) = 0 := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have h := hs 1 Xᴴ
  rw [kmsInner_one, h1] at h
  simp only [kmsInner, conjTranspose_zero, mul_zero, zero_mul, trace_zero] at h
  have h' := congrArg star h
  rw [← Matrix.trace_conjTranspose, conjTranspose_mul, (rhoPow_posDef n β 1).isHermitian.eq, star_zero] at h'
  simpa only [conjTranspose_conjTranspose, mul_zero, trace_zero] using (hsAdjoint_trace L Xᴴ (rhoPow β 1 n)).trans h'

end PhaseDiagram
end

/-! phase.GapNormalization -/
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMFHeis

private theorem eigen_four_iff {n : ℕ} {L : Module.End ℂ (Op n)} {z : ℂ} :
    ((4 : ℂ) • L).HasEigenvalue z ↔ L.HasEigenvalue (z / 4) := by
  constructor
  · intro h
    obtain ⟨X,hX⟩ := h.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_,hX.2⟩
    apply Module.End.mem_eigenspace_iff.mpr
    have h := congrArg ((4 : ℂ)⁻¹ • · : Op n → Op n) hX.apply_eq_smul
    simpa [smul_smul, div_eq_inv_mul] using h
  · intro h
    obtain ⟨X,hX⟩ := h.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_,hX.2⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change (4 : ℂ) • L X = _
    rw [hX.apply_eq_smul, smul_smul]
    congr 1
    ring

private theorem mem_top_eigs {n : ℕ} {L : Module.End ℂ (Op n)} {z : ℂ} :
    z ∈ eigsOn L ⊤ ↔ L.HasEigenvalue z := by
  constructor
  · rintro ⟨X, _, hX, hx⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx,hX⟩
  · intro h
    obtain ⟨X,hX⟩ := h.exists_hasEigenvector
    exact ⟨X,Submodule.mem_top,hX.2,hX.apply_eq_smul⟩

/-- On any generator with finite old gap, the doubled jumps give four
times its real decay rate in the new spectral-gap convention. -/
theorem specGap_four {n : ℕ} (L : Module.End ℂ (Op n)) (h : gap L ≠ ⊤) :
    (specGap ((4 : ℂ) • L) : EReal) = 4 * gap L := by
  classical
  let S : Set ℂ := {z | L.HasEigenvalue z ∧ z ≠ 0}
  have he : eigsOn L ⊤ \ {0} = S := by
    ext x
    simp [S, mem_top_eigs]
  have hf : S.Finite := L.finite_hasEigenvalue.subset (fun _ hx => hx.1)
  have hn : S.Nonempty := by
    by_contra hempty
    apply h
    simp [gap, gapOn, he, Set.not_nonempty_iff_eq_empty.mp hempty]
  obtain ⟨u,hu,hmin⟩ := Set.exists_min_image S (fun z : ℂ => -z.re) hf hn
  have old : gap L = ((-u.re : ℝ) : EReal) := by
    unfold gap gapOn
    rw [he]
    apply IsLeast.csInf_eq
    exact ⟨⟨u,hu,rfl⟩,fun _ ⟨v,hv,heq⟩ => heq ▸ EReal.coe_le_coe_iff.mpr (hmin v hv)⟩
  have new : specGap ((4 : ℂ) • L) = 4 * (-u.re) := by
    unfold specGap
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨4*u, mul_ne_zero (by norm_num) hu.2, eigen_four_iff.mpr ?_, ?_⟩
      · simpa using hu.1
      · simp [Complex.mul_re]
    · rintro r ⟨v,hv,heig,rfl⟩
      have hh := hmin (v/4) ⟨eigen_four_iff.mp heig,div_ne_zero hv (by norm_num)⟩
      simp only [Complex.div_ofNat_re] at hh
      linarith
  rw [new, old]
  norm_cast

end PhaseDiagram
end

/-! variance.PhysicalMoment -/
section
/-! # The physical magnetization variance is one third of the Casimir expectation -/

namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis

private theorem casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel

/-- The total-spin Casimir commutes with every total spin component. -/
theorem casimir_commutes (n : ℕ) (a : Fin 3) : Commute (S2tot n) (Stot n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  rw [S2tot, Fin.sum_univ_three]
  simp only [← pow_two]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((Stot n 0) ^ 2)]
    exact casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((Stot n 2) ^ 2), ← add_assoc]
    exact casimir_commutes_first _ _ _ hzx hyz

/-- Any Gibbs density power commutes with each collective spin. -/
theorem rhoPow_commutes_Stot (n : ℕ) (β u : ℝ) (a : Fin 3) :
    Commute (rhoPow β u n) (Stot n a) := by
  have h : Commute (Hn n) (Stot n a) := (casimir_commutes n a).smul_left _
  exact ((h.smul_left _).exp_left).smul_left _

private theorem trace_commutator {d : Type*} [Fintype d] (W X Y : Matrix d d ℂ)
    (h : Commute W X) : (W * (X * Y - Y * X)).trace = 0 := by
  rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle W Y X, ← h.eq, sub_self]

private theorem trace_sq_eq {d : Type*} [Fintype d] [DecidableEq d] (W X Y Z : Matrix d d ℂ)
    (hw : Commute W X) (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    (W * Y ^ 2).trace = (W * Z ^ 2).trace := by
  have h := trace_commutator W X (Y * Z) hw
  have hbr : X * (Y * Z) - (Y * Z) * X = Complex.I • (Z ^ 2 - Y ^ 2) := by
    calc
      _ = (X * Y - Y * X) * Z - Y * (Z * X - X * Z) := by noncomm_ring
      _ = _ := by rw [hxy, hzx, smul_mul_assoc, mul_smul_comm, smul_sub, pow_two, pow_two]
  rw [hbr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  rw [mul_sub, trace_sub, sub_eq_zero] at hz
  exact hz.symm

/-- The magnetization is centered in the mission's actual Gibbs state. -/
theorem trace_gibbs_Stot_z (n : ℕ) (β : ℝ) : (rhoPow β 1 n * Stot n 2).trace = 0 := by
  have h := trace_commutator _ _ (Stot n 1) (rhoPow_commutes_Stot n β 1 0)
  rw [(Stot_commutators n).1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

theorem trace_gibbs_casimir (n : ℕ) (β : ℝ) :
    (rhoPow β 1 n * S2tot n).trace = 3 * (rhoPow β 1 n * (Stot n 2) ^ 2).trace := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  have hy := trace_sq_eq _ _ _ _ (rhoPow_commutes_Stot n β 1 0) hxy hzx
  have hx := trace_sq_eq _ _ _ _ (rhoPow_commutes_Stot n β 1 1) hyz hxy
  rw [S2tot, Fin.sum_univ_three, mul_add, mul_add, trace_add, trace_add]
  simp only [← pow_two, ← hx, hy]
  ring

/-- Magnetization variance as a trace of the actual Casimir with the actual
normalized Gibbs state. This holds at every finite temperature and every size. -/
theorem gibbsVar_Stot_z (n : ℕ) (β : ℝ) :
    gibbsVar β (Stot n 2) = (rhoPow β 1 n * S2tot n).trace.re / 3 := by
  rw [gibbsVar, trace_gibbs_Stot_z, zero_smul, sub_zero, kmsNormSq, kmsInner,
    (Stot_isHermitian n 2).eq, mul_assoc (rhoPow β (1/2) n) (Stot n 2),
    ← (rhoPow_commutes_Stot n β (1/2) 2).eq, ← mul_assoc, DaviesMissionPort.rhoHalf_sq,
    mul_assoc, ← pow_two, trace_gibbs_casimir]
  simp [Complex.mul_re]

end DaviesPort
end

/-! PaperLib.RepresentationTheory.SU2.Sl2StarRep -/
section
/-!
# Hermitian $\mathfrak{sl}_2$ $*$-Representations, Casimir Sectors, and Ladder Isometries

This module develops the general theory of Hermitian $\mathfrak{sl}_2$ $*$-representations on
complex inner product spaces, their quadratic Casimir operator, simultaneous orthogonal sector
decompositions, normalized ladder isometries, and finite-dimensional spectral branching:

1. **Hermitian $\mathfrak{sl}_2$ $*$-representations (`Sl2StarRep.IsSl2StarRep`)**:
   equivalence with `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm` under Hermiticity of `Sz` and adjointness
   of `Sp` and `Sm`, normal- and anti-normal-ordered identities for `Sl2StarRep.casimirOp`,
   symmetry, commutation with all generators, and positive semidefiniteness.
2. **Joint Casimir and magnetic sectors (`Sl2StarRep.sector`, `Sl2StarRep.casimirSector`)**:
   normalized raising/lowering ladder maps `Sl2StarRep.stepRaiseIsometry`,
   `Sl2StarRep.raiseToTopIsometry`, and `Sl2StarRep.ladderIsometry`, together with $M$-independence
   of matrix elements and restricted traces for operators commuting with `Sz, Sp, Sm`.
3. **Finite-dimensional spectral decomposition and rank-nullity branching**:
   vanishing of invalid `(twoS, twoM)` sectors, pairwise orthogonality of sectors, exhaustion of
   `V` and `casimirSector twoS` by valid sectors, multiplicity formula
   `dim (casimirSector twoS) = (twoS + 1) * dim (sector twoS twoS)`, and the highest-weight
   rank-nullity identity `Sl2StarRep.IsSl2StarRep.finrank_sector_top_add_finrank_eigenspace`.
4. **Spin-$1/2$ Pauli witness (`Sl2StarRep.isSl2StarRep_spinHalf`)**:
   concrete realization on `EuclideanSpace ℂ (Fin 2)` verifying `finrank (sector ... 1 1) = 1`,
   `finrank (sector ... 1 (-1)) = 1`, and `sector ... 0 0 = ⊥`.

## Main declarations

* `Sl2StarRep.IsSl2StarRep`, `Sl2StarRep.casimirOp`: Hermitian $\mathfrak{sl}_2$ $*$-representation
  predicate and quadratic Casimir operator `Sz² + (1 / 2) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)`.
* `Sl2StarRep.IsSl2StarRep.toIsSl2Triple`, `Sl2StarRep.IsSl2StarRep.ofIsSl2Triple`:
  bridge to Mathlib's `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm`.
* `Sl2StarRep.IsSl2StarRep.casimirOp_isSymmetric`, `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sz`,
  `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sp`, `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sm`,
  `Sl2StarRep.IsSl2StarRep.inner_casimirOp_nonneg`: symmetry, centrality, and positivity of
  `casimirOp`.
* `Sl2StarRep.casimirEigenvalue`, `Sl2StarRep.szEigenvalue`, `Sl2StarRep.sector`,
  `Sl2StarRep.casimirSector`, `Sl2StarRep.raiseCoeff`: eigenvalues, joint sectors, and ladder
  normalization constants.
* `Sl2StarRep.IsSl2StarRep.stepRaiseIsometry`, `Sl2StarRep.IsSl2StarRep.raiseToTopIsometry`,
  `Sl2StarRep.IsSl2StarRep.ladderIsometry`: unitary ladder equivalences between `(twoS, twoM)`
  sectors.
* `Sl2StarRep.IsSl2StarRep.ladderIsometry_comm_of_comm`,
  `Sl2StarRep.IsSl2StarRep.inner_ladderIsometry_of_comm`,
  `Sl2StarRep.IsSl2StarRep.trace_restrict_sector_eq_of_comm`:
  spin-$0$ Wigner–Eckart commutation and $M$-independence of inner products and sector traces.
* `Sl2StarRep.IsSl2StarRep.orthogonalFamily_sector`,
  `Sl2StarRep.IsSl2StarRep.sector_eq_bot_of_not_valid`,
  `Sl2StarRep.IsSl2StarRep.iSup_sector_eq_top`,
  `Sl2StarRep.IsSl2StarRep.casimirSector_eq_iSup_sector`,
  `Sl2StarRep.IsSl2StarRep.finrank_casimirSector_eq`,
  `Sl2StarRep.IsSl2StarRep.finrank_sector_top_add_finrank_eigenspace`:
  finite-dimensional spectral decomposition and rank-nullity branching.
* `Sl2StarRep.spinHalfSz`, `Sl2StarRep.spinHalfSp`, `Sl2StarRep.spinHalfSm`,
  `Sl2StarRep.isSl2StarRep_spinHalf`: explicit spin-$1/2$ Pauli realization on
  `EuclideanSpace ℂ (Fin 2)`.
-/

section

open scoped ComplexConjugate InnerProductSpace

namespace Sl2StarRep

section StarRepAndCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A Hermitian $\mathfrak{sl}_2$ $*$-representation on a complex inner product space `V`. -/
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm

/-- The quadratic Casimir operator `Sz ^ 2 + (1 / 2) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)`. -/
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)

/-- Definitional unfolding of `Sl2StarRep.casimirOp`. -/
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl

/-- Pointwise evaluation of `Sl2StarRep.casimirOp`. -/
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]

namespace IsSl2StarRep

variable {Sz Sp Sm : V →ₗ[ℂ] V}

/-- The lowering operator is adjoint to the raising operator: `⟪Sm x, y⟫ = ⟪x, Sp y⟫`. -/
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _

/-- Any `IsSl2StarRep` with `Sz ≠ 0` induces `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm`. -/
theorem toIsSl2Triple (h : IsSl2StarRep Sz Sp Sm) (hsz : Sz ≠ 0) :
    IsSl2Triple ((2 : ℂ) • Sz) Sp Sm where
  h_ne_zero h0 := hsz <| LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h0 v
    simp only [LinearMap.smul_apply, LinearMap.zero_apply] at hv
    exact (smul_eq_zero.mp hv).resolve_left (two_ne_zero' ℂ)
  lie_e_f := by
    rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    exact h.comm_sp_sm
  lie_h_e_nsmul := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hv
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul]
    calc (2 : ℂ) • Sz (Sp v) - (2 : ℂ) • Sp (Sz v)
        = (2 : ℂ) • (Sz (Sp v) - Sp (Sz v)) := (smul_sub _ _ _).symm
      _ = (2 : ℂ) • Sp v := by rw [hv]
      _ = (2 • Sp) v := by rw [two_smul, two_smul, LinearMap.add_apply]
  lie_h_f_nsmul := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h.comm_sz_sm v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hv
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.neg_apply]
    calc (2 : ℂ) • Sz (Sm v) - (2 : ℂ) • Sm (Sz v)
        = (2 : ℂ) • (Sz (Sm v) - Sm (Sz v)) := (smul_sub _ _ _).symm
      _ = (2 : ℂ) • (-Sm v) := by rw [hv]
      _ = (-(2 • Sm)) v := by
          rw [LinearMap.neg_apply, two_smul, two_smul, LinearMap.add_apply]
          abel

/-- Conversely, an `IsSl2Triple` for `((2 : ℂ) • Sz, Sp, Sm)` with Hermitian generators
yields an `IsSl2StarRep`. -/
theorem ofIsSl2Triple (ht : IsSl2Triple ((2 : ℂ) • Sz) Sp Sm)
    (hsz : Sz.IsSymmetric) (hadj : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ) :
    IsSl2StarRep Sz Sp Sm where
  sz_isSymmetric := hsz
  sp_adjoint_sm := hadj
  comm_sp_sm := by
    have he := ht.lie_e_f
    rwa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp] at he
  comm_sz_sp := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun ht.lie_h_e_nsmul v
    rw [LieRing.of_associative_ring_bracket] at hv
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul] at hv
    have h2 : (2 : ℂ) • (Sz (Sp v) - Sp (Sz v)) = (2 : ℂ) • Sp v := by
      calc (2 : ℂ) • (Sz (Sp v) - Sp (Sz v))
          = (2 : ℂ) • Sz (Sp v) - (2 : ℂ) • Sp (Sz v) := smul_sub _ _ _
        _ = (2 • Sp) v := hv
        _ = (2 : ℂ) • Sp v := by rw [two_smul, two_smul, LinearMap.add_apply]
    calc (Sz ∘ₗ Sp - Sp ∘ₗ Sz) v = ((2 : ℂ)⁻¹ * 2) • (Sz (Sp v) - Sp (Sz v)) := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (Sz (Sp v) - Sp (Sz v))) := by rw [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sp v) := by rw [h2]
      _ = Sp v := by rw [smul_smul]; norm_num
  comm_sz_sm := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun ht.lie_h_f_nsmul v
    rw [LieRing.of_associative_ring_bracket] at hv
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.neg_apply] at hv
    have h2 : (2 : ℂ) • (Sz (Sm v) - Sm (Sz v)) = (2 : ℂ) • (-Sm v) := by
      calc (2 : ℂ) • (Sz (Sm v) - Sm (Sz v))
          = (2 : ℂ) • Sz (Sm v) - (2 : ℂ) • Sm (Sz v) := smul_sub _ _ _
        _ = -(2 • Sm) v := hv
        _ = (2 : ℂ) • (-Sm v) := by
            rw [two_smul, two_smul, LinearMap.add_apply]
            abel
    calc (Sz ∘ₗ Sm - Sm ∘ₗ Sz) v = ((2 : ℂ)⁻¹ * 2) • (Sz (Sm v) - Sm (Sz v)) := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (Sz (Sm v) - Sm (Sz v))) := by rw [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (-Sm v)) := by rw [h2]
      _ = (-Sm) v := by rw [smul_smul]; norm_num

/-- Normal-ordered Casimir identity: `S² = Sz² + Sz + Sm ∘ₗ Sp`. -/
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module

/-- Anti-normal-ordered Casimir identity: `S² = Sz² - Sz + Sp ∘ₗ Sm`. -/
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module

/-- The Casimir operator of an `IsSl2StarRep` is symmetric (Hermitian). -/
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]

/-- `casimirOp` commutes with `Sz`. -/
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]

/-- `casimirOp` commutes with `Sp`. -/
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module

/-- `casimirOp` commutes with `Sm`. -/
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module

/-- The Casimir operator is positive semidefinite: `0 ≤ Re ⟪x, casimirOp x⟫`. -/
theorem inner_casimirOp_nonneg (h : IsSl2StarRep Sz Sp Sm) (x : V) :
    0 ≤ (⟪x, casimirOp Sz Sp Sm x⟫_ℂ).re := by
  have h1 : ⟪x, Sz (Sz x)⟫_ℂ = ((‖Sz x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sz_isSymmetric x (Sz x), inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪x, Sp (Sm x)⟫_ℂ = ((‖Sm x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sm_adjoint_sp x (Sm x), inner_self_eq_norm_sq_to_K]; simp
  have h3 : ⟪x, Sm (Sp x)⟫_ℂ = ((‖Sp x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sp_adjoint_sm x (Sp x), inner_self_eq_norm_sq_to_K]; simp
  rw [casimirOp_apply, inner_add_right, inner_smul_right, inner_add_right, h1, h2, h3]
  have hcast : (((‖Sz x‖ ^ 2 : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (((‖Sm x‖ ^ 2 : ℝ) : ℂ) + ((‖Sp x‖ ^ 2 : ℝ) : ℂ))) =
      ((‖Sz x‖ ^ 2 + (1 / 2 : ℝ) * (‖Sm x‖ ^ 2 + ‖Sp x‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
  positivity

end IsSl2StarRep

end StarRepAndCasimir

section SectorAndLadder

/-- The quadratic Casimir eigenvalue `(twoS / 2) * (twoS / 2 + 1)` for `twoS = 2s`. -/
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)

/-- Definitional unfolding of `Sl2StarRep.casimirEigenvalue`. -/
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl

/-- `casimirEigenvalue` is injective on `ℕ`. -/
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))

/-- The spin-projection eigenvalue `m = twoM / 2` for `twoM = 2m`. -/
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2

/-- Definitional unfolding of `Sl2StarRep.szEigenvalue`. -/
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl

/-- `szEigenvalue` is injective on `ℤ`. -/
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast

/-- The joint `(twoS, twoM)` eigenspace of `casimirOp Sz Sp Sm` and `Sz`. -/
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)

/-- Definitional unfolding of `Sl2StarRep.sector`. -/
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl

/-- Membership characterization for `Sl2StarRep.sector`. -/
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]

/-- The total-spin Casimir eigenspace for `twoS = 2s`. -/
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)

/-- Definitional unfolding of `Sl2StarRep.casimirSector`. -/
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl

/-- Membership characterization for `Sl2StarRep.casimirSector`. -/
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]

/-- Squared ladder normalization `(s - m)(s + m + 1) = (2s - 2m)(2s + 2m + 2) / 4`. -/
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4

/-- Definitional unfolding of `Sl2StarRep.raiseCoeff`. -/
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl

/-- Positivity of `raiseCoeff` for `-(twoS : ℤ) ≤ twoM < twoS`. -/
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity

namespace IsSl2StarRep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}

private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring

private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring

/-- `Sp` maps `sector twoS twoM` into `sector twoS (twoM + 2)`. -/
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module

/-- `Sm` maps `sector twoS twoM` into `sector twoS (twoM - 2)`. -/
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module

/-- Action of `Sm ∘ Sp` on `sector twoS twoM`. -/
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module

/-- Action of `Sp ∘ Sm` on `sector twoS twoM`. -/
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module

/-- Squared norm identity `‖Sp v‖² = raiseCoeff twoS twoM * ‖v‖²` on `sector twoS twoM`. -/
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp

/-- Highest-weight characterization: `v ∈ sector twoS twoS ↔ Sp v = 0 ∧ (2 • Sz) v = twoS • v`. -/
theorem mem_sector_top_iff_sp_eq_zero (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {v : V} :
    v ∈ sector Sz Sp Sm twoS (twoS : ℤ) ↔ Sp v = 0 ∧ (2 : ℂ) • Sz v = (twoS : ℂ) • v := by
  constructor
  · intro hv
    have hnorm := h.norm_sq_sp_of_mem_sector hv
    rw [raiseCoeff_def] at hnorm
    norm_num at hnorm
    refine ⟨hnorm, ?_⟩
    rw [(mem_sector_iff.mp hv).2, szEigenvalue_def, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨hsp0, hsz⟩
    have hsz' : Sz v = szEigenvalue (twoS : ℤ) • v := by
      calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
        _ = (2 : ℂ)⁻¹ • ((twoS : ℂ) • v) := by rw [hsz]
        _ = szEigenvalue (twoS : ℤ) • v := by
            rw [smul_smul, szEigenvalue_def]
            congr 1
            push_cast
            ring
    refine mem_sector_iff.mpr ⟨?_, hsz'⟩
    have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
    rw [hc, hsp0, map_zero, add_zero, hsz', map_smul, hsz', smul_smul, casimirEigenvalue_def,
      szEigenvalue_def]
    push_cast
    module

/-- Single-step normalized raising isometry `sector twoS twoM ≃ₗᵢ[ℂ] sector twoS (twoM + 2)`. -/
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.1, Submodule.smul_mem _ _ (h.sp_mem_sector v.2)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.1, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.2)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.1) = v.1
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.2, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.2
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.1) = w.1
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.1‖ = ‖v.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.1‖ ^ 2 = (α * ‖v.1‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.2, ← hαsq]
        ring
      have hnorm : ‖Sp v.1‖ = α * ‖v.1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.1)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.1))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }

/-- Evaluation of `stepRaiseIsometry` in `V`. -/
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl

/-- Evaluation of `stepRaiseIsometry.symm` in `V`. -/
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.1 := by
  rfl

private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _

private theorem coe_sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) (v : sector Sz Sp Sm twoS m₁) :
    (sectorCast (Sz := Sz) (Sp := Sp) (Sm := Sm) hm v : V) = (v : V) := by
  subst hm
  rfl

private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))

/-- Canonical normalized iterated raising isometry from `sector twoS twoM` to `sector twoS twoS`. -/
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)

/-- Canonical ladder linear isometry equivalence `sector twoS twoM ≃ₗᵢ[ℂ] sector twoS twoM'`. -/
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm

/-- `ladderIsometry` from `twoM` to itself is the identity map. -/
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]

private theorem raiseToTopIsometry_step (h : IsSl2StarRep Sz Sp Sm) (d : ℕ) (p : ℤ)
    (hlo : -(d : ℤ) ≤ p) (hhi : p + 2 ≤ d) (hp : Even ((d : ℤ) - p))
    (hp' : Even ((d : ℤ) - (p + 2))) (w : sector Sz Sp Sm d p) :
    h.raiseToTopIsometry d p hlo (by omega) hp w =
      h.raiseToTopIsometry d (p + 2) (by omega) hhi hp'
        (h.stepRaiseIsometry d p hlo (by omega) w) := by
  let k := ((d : ℤ) - (p + 2)).toNat / 2
  have hk : ((d : ℤ) - p).toNat / 2 = k + 1 := by dsimp [k]; omega
  apply Subtype.ext
  simp only [raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
  change (iterateRaiseIsometry h d p (((d : ℤ) - p).toNat / 2) _ _ w : V) =
    (iterateRaiseIsometry h d (p + 2) k _ _ (h.stepRaiseIsometry d p _ _ w) : V)
  have htransport {k₁ k₂ : ℕ} (hk' : k₁ = k₂)
      (hb : p + 2 * (k₁ : ℤ) ≤ d) :
      (iterateRaiseIsometry h d p k₁ hlo hb w : V) =
        (iterateRaiseIsometry h d p k₂ hlo (by omega) w : V) := by
    subst k₂
    rfl
  rw [htransport hk]
  simp only [iterateRaiseIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]

/-- Lowering a normalized ladder vector one weight step from the top-sector identification.
The input can have the top weight, and the output can have the bottom weight. -/
theorem coe_ladderIsometry_top_sub_two_apply (h : IsSl2StarRep Sz Sp Sm) (d : ℕ) (m : ℤ)
    (hlo : -(d : ℤ) < m) (hhi : m ≤ d) (hpar : Even ((d : ℤ) - m))
    (v : sector Sz Sp Sm d d) :
    (h.ladderIsometry d d (m - 2) (by omega) le_rfl (by simp)
      (by obtain ⟨r, hr⟩ := hpar; omega) (by omega)
      (by obtain ⟨r, hr⟩ := hpar; exact ⟨r + 1, by omega⟩) v : V) =
      (((Real.sqrt (raiseCoeff d (m - 2)))⁻¹ : ℝ) : ℂ) •
        Sm (h.ladderIsometry d d m (by omega) le_rfl (by simp) hlo.le hhi hpar v : V) := by
  obtain ⟨p, rfl⟩ : ∃ p : ℤ, m = p + 2 := ⟨m - 2, by omega⟩
  have hl : -(d : ℤ) ≤ p := by obtain ⟨r, hr⟩ := hpar; omega
  have hp : Even ((d : ℤ) - p) := by obtain ⟨r, hr⟩ := hpar; exact ⟨r + 1, by omega⟩
  let x := h.ladderIsometry d d p (by omega) le_rfl (by simp) hl (by omega) hp v
  let y := h.ladderIsometry d d (p + 2) (by omega) le_rfl (by simp) hlo.le hhi hpar v
  have hstep : h.stepRaiseIsometry d p hl (by omega) x = y := by
    apply (h.raiseToTopIsometry d (p + 2) hlo.le hhi hpar).injective
    rw [← h.raiseToTopIsometry_step d p hl hhi hp hpar x]
    simp [x, y, ladderIsometry]
  have hx : x = (h.stepRaiseIsometry d p hl (by omega)).symm y := by
    rw [← hstep, LinearIsometryEquiv.symm_apply_apply]
  have hcast (q : ℤ) (hq : q = p) (hlq : -(d : ℤ) ≤ q) (hhq : q ≤ d)
      (hpq : Even ((d : ℤ) - q)) :
      (h.ladderIsometry d d q (by omega) le_rfl (by simp) hlq hhq hpq v : V) = (x : V) := by
    subst q
    rfl
  rw [hcast (p + 2 - 2) (by omega), hx, coe_stepRaiseIsometry_symm_apply, add_sub_cancel_right]

section InvariantOperator

variable {E : V →ₗ[ℂ] V}

/-- An operator commuting with `Sz, Sp, Sm` commutes with `casimirOp Sz Sp Sm`. -/
theorem comm_casimirOp_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) :
    E ∘ₗ casimirOp Sz Sp Sm = casimirOp Sz Sp Sm ∘ₗ E := by
  ext v
  have hz := LinearMap.congr_fun hEz v
  have hzz := LinearMap.congr_fun hEz (Sz v)
  have hp := LinearMap.congr_fun hEp (Sm v)
  have hm := LinearMap.congr_fun hEm (Sp v)
  have hp' := LinearMap.congr_fun hEp v
  have hm' := LinearMap.congr_fun hEm v
  simp only [LinearMap.comp_apply] at hz hzz hp hm hp' hm' ⊢
  simp only [casimirOp_apply, map_add, map_smul, hzz, hz, hp, hm, hp', hm']

/-- An operator commuting with `Sz, Sp, Sm` preserves every `(twoS, twoM)` sector. -/
theorem mem_sector_map_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : E v ∈ sector Sz Sp Sm twoS twoM := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun (comm_casimirOp_of_comm hEz hEp hEm) v
  have hz := LinearMap.congr_fun hEz v
  simp only [LinearMap.comp_apply] at hc hz
  exact mem_sector_iff.mpr ⟨by rw [← hc, hcas, map_smul], by rw [← hz, hsz, map_smul]⟩

private theorem iterateRaiseIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    (twoS : ℕ) (twoM : ℤ) (k : ℕ) (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM + 2 * (k : ℤ) ≤ (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    E (iterateRaiseIsometry h twoS twoM k hlo hhi v : V) =
      (iterateRaiseIsometry h twoS twoM k hlo hhi
        ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
  induction k generalizing twoM with
  | zero => simp only [iterateRaiseIsometry, coe_sectorCast]
  | succ k ih =>
      simp only [iterateRaiseIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
      have hstep : E (h.stepRaiseIsometry twoS twoM hlo (by omega) v : V) =
          (h.stepRaiseIsometry twoS twoM hlo (by omega)
            ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
        have hp := LinearMap.congr_fun hEp v.1
        simp only [LinearMap.comp_apply] at hp
        simp only [coe_stepRaiseIsometry_apply, map_smul, hp]
      rw [ih (twoM + 2) (by omega) (by omega) _]
      congr 1
      congr 1
      exact Subtype.ext hstep

/-- **Spin-$0$ Wigner–Eckart commutation**: `ladderIsometry` commutes with any invariant `E`. -/
theorem ladderIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (v : sector Sz Sp Sm twoS twoM) :
    E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' v : V) =
      (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
        ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
  let Φ := h.raiseToTopIsometry twoS twoM hlo hhi hpar
  let Ψ := h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar'
  have hΦ : E (Φ v : V) = (Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
    simp only [Φ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM _ hlo _ v
  let w : sector Sz Sp Sm twoS twoM' := Ψ.symm (Φ v)
  have hΨ : E (Ψ w : V) = (Ψ ⟨E w.1, mem_sector_map_of_comm hEz hEp hEm w.2⟩ : V) := by
    simp only [Ψ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM' _ hlo' _ w
  have h_eq : Ψ ⟨E w.1, mem_sector_map_of_comm hEz hEp hEm w.2⟩ =
      Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ :=
    Subtype.ext (by rw [← hΨ, show Ψ w = Φ v from Ψ.apply_symm_apply (Φ v), hΦ])
  have h_symm := congrArg Ψ.symm h_eq
  rw [Ψ.symm_apply_apply] at h_symm
  change E (w : V) = (Ψ.symm (Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩) : V)
  exact congrArg Subtype.val h_symm

/-- **$M$-independence of matrix elements** for spin-$0$ invariant operators. -/
theorem inner_ladderIsometry_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (x y : sector Sz Sp Sm twoS twoM) :
    ⟪(h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' x : V),
        E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' y : V)⟫_ℂ =
      ⟪(x : V), E (y : V)⟫_ℂ := by
  let Φ := h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
  rw [h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' y]
  exact Φ.inner_map_map x ⟨E y.1, mem_sector_map_of_comm hEz hEp hEm y.2⟩

/-- **$M$-independence of sector traces** for spin-$0$ invariant operators. -/
theorem trace_restrict_sector_eq_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM)
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) =
      LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM')
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
  let Φ := (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar').toLinearEquiv
  have hconj : E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv) =
      Φ.conj (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have hc := h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' (Φ.symm x)
    have hΦ : (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar') (Φ.symm x) = x :=
      Φ.apply_symm_apply x
    rw [hΦ] at hc
    simpa [Φ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply] using hc
  rw [hconj, LinearMap.trace_conj']

end InvariantOperator

section FiniteDimensionalSpectrum

private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', Module.End.mul_apply] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', Module.End.mul_apply] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, Module.End.mul_apply] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl

/-- Distinct `(twoS, twoM)` sectors are pairwise orthogonal. -/
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.2 with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.2 with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyc⟩

variable [FiniteDimensional ℂ V]

/-- Invalid `(twoS, twoM)` pairs give `sector = ⊥`. -/
theorem sector_eq_bot_of_not_valid (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ}
    (hbad : ¬ (-(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM))) :
    sector Sz Sp Sm twoS twoM = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  obtain ⟨twoS', twoM', hlo', hhi', hpar', hc', hμ'⟩ :=
    exists_twoS_twoM_of_hasJointEigenvector h hv0 hcas hsz
  obtain rfl := casimirEigenvalue_inj hc'
  obtain rfl := szEigenvalue_inj hμ'
  exact hbad ⟨hlo', hhi', hpar'⟩

/-- Simultaneous spectral decomposition: the `(twoS, twoM)` sectors span all of `V`. -/
theorem iSup_sector_eq_top (h : IsSl2StarRep Sz Sp Sm) :
    ⨆ p : ℕ × ℤ, sector Sz Sp Sm p.1 p.2 = ⊤ := by
  have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
  have htop := h.casimirOp_isSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    h.sz_isSymmetric hcomm
  rw [eq_top_iff, ← htop]
  refine iSup₂_le fun c μ ↦ ?_
  intro w ⟨hwc, hwμ⟩
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem _
  obtain ⟨twoS, twoM, _, _, _, rfl, rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
    (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
  exact Submodule.mem_iSup_of_mem (twoS, twoM) (mem_sector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩)

/-- Every `casimirSector twoS` decomposes orthogonally over its `twoS + 1` magnetic sectors. -/
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1

/-- Dimension of `casimirSector twoS`: `(twoS + 1)` times the highest-weight multiplicity. -/
theorem finrank_casimirSector_eq (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (casimirSector Sz Sp Sm twoS) =
      (twoS + 1) * Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S_sub) hint).finrank_eq,
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (twoS + 1)) fun k ↦ S_sub k).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin (twoS + 1),
      Module.finrank ℂ (S_sub k) = Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) :=
    fun k ↦ by
      have heq : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
        ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.2)
        ⟨fun a b hab ↦ by
           have hval := congrArg (Subtype.val : ↥(S_fin k) → V) hab
           exact Subtype.ext (Subtype.ext hval),
         fun y ↦ ⟨⟨⟨y.1, hle k y.2⟩, y.2⟩, Subtype.ext rfl⟩⟩
      rw [heq.finrank_eq]
      exact (h.raiseToTopIsometry twoS (2 * (k : ℤ) - twoS) (by omega) (by omega)
        ⟨(twoS : ℤ) - (k : ℤ), by omega⟩).toLinearEquiv.finrank_eq
  simp [hterm]

/-- Rank-nullity branching identity for any finite-dimensional `IsSl2StarRep`. -/
theorem finrank_sector_top_add_finrank_eigenspace (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) +
        Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)) =
      Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)) := by
  let W0 := Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)
  let W2 := Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)
  have hW_iff : ∀ (m : ℤ) (v : V),
      v ∈ Module.End.eigenspace ((2 : ℂ) • Sz) (m : ℂ) ↔ Sz v = szEigenvalue m • v :=
    fun m v ↦ by
      rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, szEigenvalue_def]
      constructor <;> intro hv
      · calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
          _ = (2 : ℂ)⁻¹ • ((m : ℂ) • v) := by rw [hv]
          _ = ((m : ℂ) / 2) • v := by rw [smul_smul]; congr 1; ring
      · rw [hv, smul_smul]
        congr 1
        ring
  have hW0_iff : ∀ v : V, v ∈ W0 ↔ Sz v = szEigenvalue (twoS : ℤ) • v := fun v ↦ by
    simpa [W0] using hW_iff (twoS : ℤ) v
  have hW2_iff : ∀ v : V, v ∈ W2 ↔ Sz v = szEigenvalue ((twoS : ℤ) + 2) • v := fun v ↦ by
    simpa [W2] using hW_iff ((twoS : ℤ) + 2) v
  have hsp_mem : ∀ v ∈ W0, Sp v ∈ W2 := fun v hv ↦ by
    rw [hW2_iff]
    have hs := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
    have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
    rw [hsp, (hW0_iff v).mp hv, map_smul, szEigenvalue_def, szEigenvalue_def]
    push_cast
    module
  let f : W0 →ₗ[ℂ] W2 := (Sp.comp W0.subtype).codRestrict W2 (fun v ↦ hsp_mem v.1 v.2)
  have hker : LinearMap.ker f ≃ₗ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, (h.mem_sector_top_iff_sp_eq_zero).mpr
          ⟨congrArg Subtype.val (LinearMap.mem_ker.mp x.2),
            Module.End.mem_eigenspace_iff.mp x.1.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun y ↦ by
         obtain ⟨hsp0, hsz⟩ := (h.mem_sector_top_iff_sp_eq_zero).mp y.2
         exact ⟨⟨⟨y.1, Module.End.mem_eigenspace_iff.mpr hsz⟩,
           LinearMap.mem_ker.mpr (Subtype.ext hsp0)⟩, Subtype.ext rfl⟩⟩
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw2⟩ _
    have hcomm : Commute Sz (casimirOp Sz Sp Sm) := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← h.comm_casimirOp_sz]
    have hspan : w ∈ ⨆ c : ℂ, Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
        Module.End.eigenspace (casimirOp Sz Sp Sm) c := by
      rw [h.casimirOp_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute hcomm]
      exact Module.End.mem_eigenspace_iff.mpr ((hW2_iff w).mp hw2)
    have hex : ∃ u0 ∈ W0, Sp u0 = w := by
      refine Submodule.iSup_induction
        (fun c : ℂ ↦ Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
          Module.End.eigenspace (casimirOp Sz Sp Sm) c)
        (motive := fun z ↦ ∃ u0 ∈ W0, Sp u0 = z) hspan ?_ ⟨0, zero_mem _, map_zero _⟩
        fun a b ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ ↦ ⟨u1 + u2, add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
      rintro c z ⟨hzs, hzc⟩
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, zero_mem _, map_zero _⟩
      obtain ⟨twoS', twoM', hlo', hhi', _, hcas', hμ'⟩ :=
        exists_twoS_twoM_of_hasJointEigenvector h hz0
          (Module.End.mem_eigenspace_iff.mp hzc) (Module.End.mem_eigenspace_iff.mp hzs)
      have hm : twoM' = (twoS : ℤ) + 2 := (szEigenvalue_inj hμ').symm
      subst hm
      have hz_sec : z ∈ sector Sz Sp Sm twoS' ((twoS : ℤ) + 2) := mem_sector_iff.mpr
        ⟨by rw [← hcas']; exact Module.End.mem_eigenspace_iff.mp hzc,
         Module.End.mem_eigenspace_iff.mp hzs⟩
      let x := (h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).symm ⟨z, hz_sec⟩
      have hx := congrArg Subtype.val
        ((h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).apply_symm_apply ⟨z, hz_sec⟩)
      rw [coe_stepRaiseIsometry_apply] at hx
      let α := Real.sqrt (raiseCoeff twoS' (twoS : ℤ))
      refine ⟨((α⁻¹ : ℝ) : ℂ) • x.1,
        Submodule.smul_mem _ _ ((hW0_iff _).mpr (mem_sector_iff.mp x.2).2), ?_⟩
      rw [map_smul, hx]
    obtain ⟨u0, hu0, rfl⟩ := hex
    exact ⟨⟨u0, hu0⟩, Subtype.ext rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker.finrank_eq] at hrn
  dsimp only [W0, W2] at hrn
  omega

end FiniteDimensionalSpectrum

end IsSl2StarRep

end SectorAndLadder

section SpinHalfWitness

/-- Spin-`z` Pauli generator `(1 / 2) σ_z` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `Sl2StarRep.spinHalfSz`. -/
theorem spinHalfSz_def :
    (spinHalfSz : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSz`. -/
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl

/-- Raising Pauli generator `σ_+` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfSp`. -/
theorem spinHalfSp_def :
    (spinHalfSp : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSp`. -/
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl

/-- Lowering Pauli generator `σ_-` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfSm`. -/
theorem spinHalfSm_def :
    (spinHalfSm : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSm`. -/
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl

/-- Non-vacuity witness: the spin-`1/2` Pauli operators on `EuclideanSpace ℂ (Fin 2)` satisfy
`Sl2StarRep.IsSl2StarRep`. -/
theorem isSl2StarRep_spinHalf : IsSl2StarRep spinHalfSz spinHalfSp spinHalfSm where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, spinHalfSz_apply, Fin.isValue, one_div, neg_mul,
      RCLike.inner_apply, Fin.sum_univ_two, ↓reduceIte, map_mul, map_inv₀, one_ne_zero, map_neg,
      mul_neg, ite_mul, map_ofNat]
    ring
  sp_adjoint_sm x y := by
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  comm_sp_sm := by
    ext v i
    fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  comm_sz_sp := by
    ext v i
    (fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply]); ring
  comm_sz_sm := by
    ext v i
    (fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply]); ring

/-- The spin-`1/2` generator `spinHalfSz` is nonzero. -/
theorem spinHalfSz_ne_zero : spinHalfSz ≠ 0 := by
  intro h0
  have h := LinearMap.congr_fun h0 (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  have h00 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  simp [EuclideanSpace.basisFun_apply] at h00

/-- The Casimir operator of the spin-`1/2` Pauli representation equals `(3 / 4) • id`. -/
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 1 1` has dimension `1`. -/
theorem finrank_sector_spinHalf_one_one :
    Module.finrank ℂ (sector spinHalfSz spinHalfSp spinHalfSm 1 1) = 1 := by
  have hmem : ∀ v : EuclideanSpace ℂ (Fin 2),
      v ∈ sector spinHalfSz spinHalfSp spinHalfSm 1 1 ↔ v 1 = 0 := fun v ↦ by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      isSl2StarRep_spinHalf.mem_sector_top_iff_sp_eq_zero, PiLp.ext_iff, PiLp.ext_iff]
    simp only [Fin.forall_fin_two, spinHalfSp_apply, PiLp.smul_apply,
      spinHalfSz_apply, smul_eq_mul, Fin.isValue]
    constructor
    · rintro ⟨⟨h0, _⟩, _⟩; simpa using h0
    · intro h1; simp [h1]
  let e : sector spinHalfSz spinHalfSp spinHalfSm 1 1 ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨WithLp.toLp 2 ![c, 0], (hmem _).mpr rfl⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun i ↦ by
        fin_cases i <;> simp [(hmem v.1).mp v.2]
      right_inv := fun c ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 1 (-1)` has dimension `1`. -/
theorem finrank_sector_spinHalf_one_neg_one :
    Module.finrank ℂ (sector spinHalfSz spinHalfSp spinHalfSm 1 (-1)) = 1 := by
  have heq := (isSl2StarRep_spinHalf.stepRaiseIsometry 1 (-1) (by omega) (by omega)).toLinearEquiv
  rw [heq.finrank_eq]
  exact finrank_sector_spinHalf_one_one

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 0 0` is trivial (`⊥`). -/
theorem sector_spinHalf_zero_zero :
    sector spinHalfSz spinHalfSp spinHalfSm 0 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hcas := (mem_sector_iff.mp hv).1
  rw [casimirOp_spinHalf, LinearMap.smul_apply, LinearMap.id_apply, casimirEigenvalue_def] at hcas
  norm_num at hcas
  exact hcas

end SpinHalfWitness

end Sl2StarRep
end
end

/-! variational.RankSpectrum -/
section
/- Adapted from the Apache-2.0 Formal Papers proof of adjoint spin quantization. -/

namespace DaviesMissionPort
open Matrix Sl2StarRep MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace ComplexConjugate ComplexOrder

@[simp] private theorem adL_apply {d : Type} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ) :
    adL A X = A * X - X * A := rfl
private theorem adjoint_commutator {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    adL A ∘ₗ adL B - adL B ∘ₗ adL A =
      adL (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, adL_apply]
  noncomm_ring

private theorem adjoint_smul {d : Type} [Fintype d] [DecidableEq d] (c : ℂ) (A : Matrix d d ℂ) :
    adL (c • A) = c • adL A := by
  ext1 X
  simp only [LinearMap.smul_apply, adL_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem cartesian_starRep (X Y Z : Module.End ℂ E)
    (hx : X.IsSymmetric) (hy : Y.IsSymmetric) (hz : Z.IsSymmetric)
    (hxy : X ∘ₗ Y - Y ∘ₗ X = Complex.I • Z)
    (hyz : Y ∘ₗ Z - Z ∘ₗ Y = Complex.I • X)
    (hzx : Z ∘ₗ X - X ∘ₗ Z = Complex.I • Y) :
    IsSl2StarRep Z (X + Complex.I • Y) (X - Complex.I • Y) where
  sz_isSymmetric := hz
  sp_adjoint_sm u v := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left,
      inner_smul_left, inner_sub_right, inner_smul_right, Complex.conj_I, hx u v, hy u v]
    ring
  comm_sp_sm := by
    calc
      _ = (-2 * Complex.I) • (X ∘ₗ Y - Y ∘ₗ X) := by
        simp only [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_sub,
          LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hxy, smul_smul]; simp [mul_assoc]
  comm_sz_sp := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) - Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
  comm_sz_sm := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) + Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module

private theorem cartesian_casimir (X Y Z : Module.End ℂ E) :
    casimirOp Z (X + Complex.I • Y) (X - Complex.I • Y) = X ^ 2 + Y ^ 2 + Z ^ 2 := by
  rw [casimirOp_def]
  simp only [sq, Module.End.mul_eq_comp, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
  match_scalars <;> ring_nf
  simp

private theorem even_spin_of_integral_weights [FiniteDimensional ℂ E]
    {Z P M : Module.End ℂ E} (h : IsSl2StarRep Z P M)
    (n : ℕ) (hmag : ∀ m : ℤ, ∀ v : E, v ≠ 0 → Z v = szEigenvalue m • v → Even m ∧ m ≤ 2 * (n : ℤ))
    {c : ℂ} (hc : Module.End.HasEigenvalue (casimirOp Z P M) c) :
    ∃ l ≤ n, c = (l : ℂ) * (l + 1) := by
  obtain ⟨v, hv, hv0⟩ := hc.exists_hasEigenvector
  by_contra hnone
  have horth : v ∈ (⨆ p : ℕ × ℤ, sector Z P M p.1 p.2)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr fun p w hw ↦ ?_
    by_cases hw0 : w = 0
    · simp [hw0]
    have hvalid : -(p.1 : ℤ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℤ) ∧ Even ((p.1 : ℤ) - p.2) := by
      by_contra hh
      rw [h.sector_eq_bot_of_not_valid hh] at hw
      exact hw0 (by simpa using hw)
    let e := h.raiseToTopIsometry p.1 p.2 hvalid.1 hvalid.2.1 hvalid.2.2
    let t := e ⟨w,hw⟩
    have ht : (t : E) ≠ 0 := by
      intro hz
      have hh : t = 0 := Subtype.ext hz
      apply hw0
      exact congrArg Subtype.val (e.injective (hh.trans e.map_zero.symm))
    obtain ⟨⟨r,hr⟩,hn⟩ := hmag p.1 t ht (mem_sector_iff.mp t.property).2
    obtain ⟨s, hs⟩ := hvalid.2.2
    have hj : p.1 = 2 * (p.1 / 2) := by omega
    have hne : casimirEigenvalue p.1 ≠ c := by
      intro he
      apply hnone
      refine ⟨p.1 / 2, by omega, ?_⟩
      rw [← he, casimirEigenvalue_def]
      conv_lhs => rw [hj]
      push_cast
      ring
    exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces hne
      ⟨w, Module.End.mem_eigenspace_iff.mpr (mem_sector_iff.mp hw).1⟩ ⟨v, hv⟩
  rw [h.iSup_sector_eq_top, Submodule.top_orthogonal_eq_bot] at horth
  exact hv0 (by simpa using horth)


end
/-- Number of occupied down-spin entries in a computational bitstring. -/
def downCount {n : ℕ} (b : Fin n → Bool) : ℕ := (Finset.univ.filter fun i ↦ b i = true).card

private theorem spinZ_diag {n : ℕ} (i : Fin n) :
    spinAt i 2 = diagonal (fun b ↦ (1 / 2 : ℂ) - if b i = true then 1 else 0) := by
  ext b t
  by_cases h : b = t
  · subst t
    cases he : b i <;> norm_num [spinAt,siteOp,pauli,he,Matrix.smul_apply]
  · by_cases ho : ∀ j ≠ i, b j = t j
    · have hi : b i ≠ t i := by
        intro he; apply h; funext j; by_cases hj : j = i
        · simpa [hj] using he
        · exact ho j hj
      simp [spinAt,siteOp,pauli,h,hi,Matrix.smul_apply]
    · simp [spinAt,siteOp,ho,h]

/-- Explicit longitudinal magnetization in the computational basis. -/
theorem magnetization_diagonal (n : ℕ) :
    Stot n 2 = diagonal (fun b ↦ (n : ℂ) / 2 - (downCount b : ℂ)) := by
  have hs : Stot n 2 = ∑ i, spinAt i 2 := by simp [Stot,spinAt_eq_half,Finset.smul_sum]
  ext b t
  by_cases he : b = t
  · subst t
    simp only [hs, Matrix.sum_apply, spinZ_diag, diagonal_apply_eq, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole, downCount]
    ring
  · simp [hs, Matrix.sum_apply, spinZ_diag, diagonal_apply_ne _ he]

theorem adjoint_z_integral (n : ℕ) (m : ℤ) (v : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hv : v ≠ 0) (hz : adL (Stot n 2) v = szEigenvalue m • v) : Even m ∧ m ≤ 2 * (n : ℤ) := by
  classical
  obtain ⟨b, t, hbt⟩ : ∃ b t, v b t ≠ 0 := by
    by_contra! h
    exact hv (Matrix.ext h)
  have hh := congrFun (congrFun hz b) t
  simp only [adL_apply, magnetization_diagonal, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, szEigenvalue_def] at hh
  have hdiff : ((downCount t : ℂ) - (downCount b : ℂ)) = (m : ℂ) / 2 := by
    apply mul_right_cancel₀ hbt
    linear_combination hh
  have he : ((downCount t : ℂ) - (downCount b : ℂ)) * 2 = m := (eq_div_iff (by norm_num)).mp hdiff
  have hint : ((downCount t : ℤ) - (downCount b : ℤ)) * 2 = m := by exact_mod_cast he
  have hb : downCount t ≤ n := by simpa [downCount] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ t i = true))
  exact ⟨⟨(downCount t : ℤ) - downCount b, by omega⟩, by omega⟩

namespace ObservableHilbert

/-- Hilbert–Schmidt norm for the observable representation. -/
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Op n) Matrix.PosDef.one

/-- Hilbert–Schmidt inner product for the observable representation. -/
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Op n) Matrix.PosSemidef.one

end ObservableHilbert

open scoped ObservableHilbert

/-- The Cartesian infinitesimal rotations acting on all observables. -/
noncomputable abbrev adjointAxis (n : ℕ) (a : Fin 3) := adL (Stot n a)

/-- The Hermitian ladder representation of collective conjugation on the matrix algebra. -/
theorem observableSl2StarRep (n : ℕ) :
    IsSl2StarRep (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) := by
  let J := fun a ↦ adL (Stot n a)
  have sym (a) : (J a).IsSymmetric := by
    intro A B
    change (B * 1 * (adL (Stot n a) A)ᴴ).trace =
      (adL (Stot n a) B * 1 * Aᴴ).trace
    simp only [adL_apply, mul_one, conjTranspose_sub, conjTranspose_mul,
      (Stot_isHermitian n a).eq, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    rw [← Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  obtain ⟨hxy, hyz, hzx⟩ := DaviesPort.Stot_commutators n
  exact cartesian_starRep (J 0) (J 1) (J 2) (sym 0) (sym 1) (sym 2)
    (by dsimp only [J]; rw [adjoint_commutator, hxy, adjoint_smul])
    (by dsimp only [J]; rw [adjoint_commutator, hyz, adjoint_smul])
    (by dsimp only [J]; rw [adjoint_commutator, hzx, adjoint_smul])
/-- Cartesian and ladder-operator expressions of the physical adjoint Casimir agree. -/
theorem physical_adjoint_casimir (n : ℕ) :
    casimirOp (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) = (-2 : ℂ) • Lsu2 n := by
  rw [cartesian_casimir, Lsu2, Finset.smul_sum, Fin.sum_univ_three]
  simp only [smul_smul, show (-2 : ℂ) * (-(1 / 2)) = 1 by norm_num, one_smul,
    pow_two, Module.End.mul_eq_comp,adjointAxis]

/-- Every eigenvalue of the adjoint Casimir on all `n`-qubit observables is
`ℓ(ℓ+1)` for an integer `0 ≤ ℓ ≤ n`. -/
theorem physical_rank_bounds (n : ℕ) {k : ℂ} (hk : ((-2 : ℂ) • Lsu2 n).HasEigenvalue k) :
    ∃ ℓ ≤ n, k = ((ℓ * (ℓ + 1) : ℕ) : ℂ) := by
  rw [← physical_adjoint_casimir] at hk
  obtain ⟨ℓ,hℓ,he⟩ := even_spin_of_integral_weights (observableSl2StarRep n) n (adjoint_z_integral n) hk
  exact ⟨ℓ,hℓ,by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using he⟩

end DaviesMissionPort
end

/-! phase.VariationalEquality -/
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
open scoped InnerProductSpace
namespace PhaseDiagram

private theorem scalar_gap_witness {n : ℕ} (L : Module.End ℂ (Op n)) (hfin : gap L ≠ ⊤) :
    ∃ u : ℂ, u ≠ 0 ∧ L.HasEigenvalue u ∧ gap L = ((-u.re : ℝ) : EReal) ∧ specGap L = -u.re := by
  let S : Set ℂ := {u | L.HasEigenvalue u ∧ u ≠ 0}
  have he : eigsOn L ⊤ \ {0} = S := by
    ext z
    constructor
    · rintro ⟨⟨X, _, hX, hx⟩,hz⟩
      exact ⟨Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx,hX⟩,hz⟩
    · rintro ⟨hz,hn⟩
      obtain ⟨X,hX⟩ := hz.exists_hasEigenvector
      exact ⟨⟨X,Submodule.mem_top,hX.2,hX.apply_eq_smul⟩,hn⟩
  have hf : S.Finite := L.finite_hasEigenvalue.subset (fun _ hz => hz.1)
  have hne : S.Nonempty := by
    by_contra hempty
    exact hfin (by simp [gap, gapOn, he, Set.not_nonempty_iff_eq_empty.mp hempty])
  obtain ⟨u,hu,hmin⟩ := Set.exists_min_image S (fun z : ℂ => -z.re) hf hne
  refine ⟨u,hu.2,hu.1,?_,?_⟩
  · unfold gap gapOn
    rw [he]
    apply IsLeast.csInf_eq
    exact ⟨⟨u,hu,rfl⟩,fun _ ⟨v,hv,heq⟩ => heq ▸ EReal.coe_le_coe_iff.mpr (hmin v hv)⟩
  · apply IsLeast.csInf_eq
    exact ⟨⟨u,hu.2,hu.1,rfl⟩,fun _ ⟨v,hv,hev,heq⟩ => heq ▸ hmin v ⟨hev,hv⟩⟩

/-- The real Rayleigh minimum for every KMS-symmetric generator with scalar kernel.
No separate positivity or irreducibility assertion is needed. -/
theorem symmetric_variational_gap {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (L : Module.End ℂ (Op n))
    (hs : ∀ X Y, kmsInner β X (L Y) = kmsInner β (L X) Y) (hk : ScalarKernel L) :
    specGap L = sInf {r : ℝ | ∃ X : Op n, X ≠ 0 ∧ trace (rhoPow β 1 n * X) = 0 ∧
          r = dirichlet β L X / kmsNormSq β X} ∧ specGap L = sectorGap β L Set.univ := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  have hs' (A B : Op n) : kmsInner β (-L A) B = kmsInner β A (-L B) := by
    simpa [kmsInner] using congrArg Neg.neg (hs A B).symm
  have bound (X : Op n) (hv : 0 < gibbsVar β X) := gap_le_dirichlet_div_variance β L hs' hk X hv
  have zne : Stot n 2 ≠ 0 := by
    intro h
    have e := congrFun (congrFun h (fun _ => false)) (fun _ => false)
    simp [magnetization_diagonal, downCount] at e
    omega
  have positive (Y : Op n) (hy : Y ≠ 0) : 0 < kmsNormSq β Y := (re_inner_self_pos (𝕜 := ℂ)).mpr hy
  have center (Y : Op n) (hy : trace (rhoPow β 1 n * Y) = 0) : gibbsVar β Y = kmsNormSq β Y := by
    simp [gibbsVar, hy]
  have hfin : gap L ≠ ⊤ := by
    have h := bound (Stot n 2) (by rw [center _ (DaviesPort.trace_gibbs_Stot_z ..)]; exact positive _ zne)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h
  obtain ⟨u,hune,heig,hold,hnew⟩ := scalar_gap_witness L hfin
  obtain ⟨X,hX⟩ := heig.exists_hasEigenvector
  have h1 : L 1=0 := (hk 1).2 ⟨1, by simp⟩
  have hcenter : trace (rhoPow β 1 n * X) = 0 := by
    have e := hs 1 X
    rw [kmsInner_one, h1, hX.apply_eq_smul] at e
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, kmsInner, conjTranspose_zero, mul_zero, zero_mul, trace_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hune
  have hnorm := positive _ hX.2
  have q : dirichlet β L X / kmsNormSq β X = -u.re := by
    have him : (kmsInner β X X).im = 0 := inner_self_im (𝕜 := ℂ) X
    rw [div_eq_iff hnorm.ne']
    simp only [dirichlet, hX.apply_eq_smul, ← neg_smul, kmsInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, kmsNormSq]
    change _ - _ * (kmsInner β X X).im = _
    rw [him, mul_zero, sub_zero]
  have lb (Y : Op n) (hy : 0 < gibbsVar β Y) : -u.re ≤ dirichlet β L Y / gibbsVar β Y := by
    have b := bound Y hy
    rw [hold] at b
    exact EReal.coe_le_coe_iff.mp b
  rw [hnew]
  constructor
  · symm
    apply IsLeast.csInf_eq
    refine ⟨⟨X,hX.2,hcenter,q.symm⟩,?_⟩
    rintro _ ⟨Y,hy,hc,rfl⟩
    simpa only [center _ hc] using lb Y (by rw [center _ hc]; exact positive _ hy)
  · symm
    apply IsLeast.csInf_eq
    refine ⟨⟨X,Set.mem_univ _,by rw [center _ hcenter]; exact hnorm,by rw [center _ hcenter, q]⟩,?_⟩
    rintro _ ⟨Y,_,hy,rfl⟩
    exact lb Y hy

end PhaseDiagram
end

/-! phase.DetailedBalance -/
section
open Matrix MFHeisGibbs DaviesMissionPort
namespace PhaseDiagram

private theorem lindblad_one {n : ℕ} (T : Module.End ℂ (Op n)) : lindbladOf T 1 = 0 := by
  simp [lindbladOf, ← two_smul ℂ, smul_smul]

private theorem hot_one {n : ℕ} (s : ℝ) (f : ℝ → ℂ) : LF0 s f n 1 = 0 := by
  have pauli_sq (i : Fin n) (a : Fin 3) : pauliAt i a * pauliAt i a = 1 := by
    have h := congrArg ((4:ℂ) • ·) (localSpin_sq i a)
    norm_num [spinAt_eq_half, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
    exact h
  simp [LF0, conjMap, pauli_sq]

theorem detailed_balance (f : ℝ → ℂ) (hf : IsKMSFilter f) (s : ℝ) (hs : 0 < s) (β : ℝ) (hβ : 0 ≤ β)
    (n : ℕ) (hn : 2 ≤ n) :
    ∀ L ∈ ({LC β f n, LD β f n, LFall β s f n} : Set (Module.End ℂ (Op n))),
      hsAdjoint L (rhoPow β 1 n) = 0 ∧
      (∀ X Y : Op n, kmsInner β X (L Y) = kmsInner β (L X) Y) ∧
      (∀ X Y : Op n, trace (Xᴴ * discriminant β L Y) = trace ((discriminant β L X)ᴴ * Y)) ∧
      specGap (discriminant β L) = specGap L ∧
      (ScalarKernel L →
        specGap L = sInf {r : ℝ | ∃ X : Op n, X ≠ 0 ∧ trace (rhoPow β 1 n * X) = 0 ∧
          r = dirichlet β L X / kmsNormSq β X} ∧
        specGap L = sectorGap β L Set.univ) := by
  intro L hL
  have h : L 1 = 0 ∧ (∀ X Y, kmsInner β X (L Y) = kmsInner β (L X) Y) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl
    · exact ⟨lindblad_one _,coherent_KMS_symmetric hf.1 β n⟩
    · refine ⟨lindblad_one _,?_⟩
      intro X Y
      have hs' := (filter_symmetric_positive (n := n) β hf.1).1 X Y
      simpa [kmsInner] using congrArg Neg.neg hs'.symm
    · by_cases hb : β = 0
      · subst β
        rw [LFall, if_pos rfl]
        exact ⟨hot_one s f, hot_KMS_symmetric f s⟩
      · rw [LFall, if_neg hb]
        exact ⟨lindblad_one _, oft_KMS_symmetric hf.1 (lt_of_le_of_ne hβ (Ne.symm hb)) hs n⟩
  exact ⟨gibbs_stationary β L h.1 h.2, h.2, discriminant_trace_symmetric β L h.2,
    discriminant_gap β L, symmetric_variational_gap (by omega) β L h.2⟩

end PhaseDiagram
end

open Matrix MFHeisGibbs

theorem solution (f : ℝ → ℂ) (hf : IsKMSFilter f) (s : ℝ) (hs : 0 < s) (β : ℝ) (hβ : 0 ≤ β)
    (n : ℕ) (hn : 2 ≤ n) :
    ∀ L ∈ ({LC β f n, LD β f n, LFall β s f n} : Set (Module.End ℂ (Op n))),
      hsAdjoint L (rhoPow β 1 n) = 0 ∧
      (∀ X Y : Op n, kmsInner β X (L Y) = kmsInner β (L X) Y) ∧
      (∀ X Y : Op n, trace (Xᴴ * discriminant β L Y) = trace ((discriminant β L X)ᴴ * Y)) ∧
      specGap (discriminant β L) = specGap L ∧
      (ScalarKernel L →
        specGap L = sInf {r : ℝ | ∃ X : Op n, X ≠ 0 ∧ trace (rhoPow β 1 n * X) = 0 ∧
          r = dirichlet β L X / kmsNormSq β X} ∧
        specGap L = sectorGap β L Set.univ) :=
  PhaseDiagram.detailed_balance f hf s hs β hβ n hn

