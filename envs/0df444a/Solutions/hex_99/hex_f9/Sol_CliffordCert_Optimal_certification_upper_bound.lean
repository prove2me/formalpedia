-- Prove2me | solution 1 for CliffordCert.Optimal.certification_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:10:48.947593+00:00
-- url     : https://prove2.me/submissions/d8020efd-4700-4c56-a9df-ba401119366c

import Theorems.hex_ff.hex_85.Thm_CliffordCert_Optimal_universal_clifford_compression
import Theorems.hex_c1.hex_7f.Thm_CliffordCert_Optimal_spectral_estimator
import Theorems.hex_3a.hex_25.Thm_CliffordCert_Optimal_UB_block_chebyshev
import Theorems.hex_42.hex_db.Thm_CliffordCert_Optimal_Tools_hermitian_norm_facts
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace CliffordCert.Optimal.CBAux
section spectral
variable {I : Type} [Fintype I] {dI : DecidableEq I}
lemma proj_apply (A : Mat I) (hA : A.IsHermitian) (j a b : I) :
    spectralProjection A j a b = (hA.eigenvectorBasis j) a * star ((hA.eigenvectorBasis j) b) := by
  have : spectralProjection A j = fun a b =>
      (hA.eigenvectorBasis j) a * star ((hA.eigenvectorBasis j) b) := dif_pos hA
  rw [this]
lemma value_eq (A : Mat I) (hA : A.IsHermitian) (j : I) :
    spectralValue A j = hA.eigenvalues j := by
  exact dif_pos hA
lemma decomp (A : Mat I) (hA : A.IsHermitian) :
    A = ∑ j, ((spectralValue A j : ℝ) : ℂ) • spectralProjection A j := by
  have h := hA.spectral_theorem
  ext a b
  conv_lhs => rw [h]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, Matrix.smul_apply, proj_apply A hA, value_eq A hA, smul_eq_mul,
    Function.comp_apply, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, RCLike.star_def]
  apply Finset.sum_congr rfl; intro j _
  simp [Matrix.IsHermitian.eigenvectorUnitary_apply]
  ring
lemma complete (A : Mat I) (hA : A.IsHermitian) :
    ∑ j, spectralProjection A j = 1 := by
  have hU := (hA.eigenvectorUnitary).2
  rw [Matrix.mem_unitaryGroup_iff] at hU
  ext a b
  have := congrFun (congrFun hU a) b
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
    RCLike.star_def] at this
  rw [Matrix.sum_apply]
  simp only [proj_apply A hA, RCLike.star_def]
  rw [← this]
lemma orth (A : Mat I) (hA : A.IsHermitian) (j k : I) :
    spectralProjection A j * spectralProjection A k =
      if j = k then spectralProjection A j else 0 := by
  have hU := (hA.eigenvectorUnitary).2
  rw [Matrix.mem_unitaryGroup_iff'] at hU
  have hjk := congrFun (congrFun hU j) k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
    RCLike.star_def, Matrix.one_apply] at hjk
  ext a b
  simp only [Matrix.mul_apply, proj_apply A hA, RCLike.star_def]
  have : ∑ x, (hA.eigenvectorBasis j) a * (starRingEnd ℂ) ((hA.eigenvectorBasis j) x) *
      ((hA.eigenvectorBasis k) x * (starRingEnd ℂ) ((hA.eigenvectorBasis k) b)) =
      (hA.eigenvectorBasis j) a * (∑ x, (starRingEnd ℂ) ((hA.eigenvectorBasis j) x) *
        (hA.eigenvectorBasis k) x) * (starRingEnd ℂ) ((hA.eigenvectorBasis k) b) := by
    rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring
  rw [this, hjk]
  split_ifs with h
  · subst h; simp [proj_apply A hA]
  · simp
lemma weight_nonneg (A ρ : Mat I) (hρ : ρ.PosSemidef) (j : I) :
    0 ≤ spectralWeight A ρ j := by
  unfold spectralWeight born
  by_cases hA : A.IsHermitian
  · set v := (hA.eigenvectorBasis j : I → ℂ)
    have h1 : Matrix.trace (ρ * spectralProjection A j) = star v ⬝ᵥ (ρ *ᵥ v) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj_apply A hA, dotProduct,
        Matrix.mulVec, Pi.star_apply, RCLike.star_def]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
      simp only [v]; ring
    rw [h1]
    have := hρ.dotProduct_mulVec_nonneg v
    exact (Complex.nonneg_iff.mp this).1
  · have : spectralProjection A j = 0 := dif_neg hA
    rw [this]; simp
lemma born_sum_smul {Z : Type} [Fintype Z] (ρ : Mat I) (c : Z → ℝ) (P : Z → Mat I) :
    born ρ (∑ z, ((c z : ℝ) : ℂ) • P z) = ∑ z, c z * born ρ (P z) := by
  unfold born
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro z _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
lemma mean_trace (A ρ : Mat I) (hA : A.IsHermitian) :
    spectralMean A ρ = born ρ A := by
  conv_rhs => rw [decomp A hA]
  rw [born_sum_smul]; unfold spectralMean spectralWeight
  apply Finset.sum_congr rfl; intro j _; ring
lemma weight_sum (A ρ : Mat I) (hA : A.IsHermitian) :
    ∑ j, spectralWeight A ρ j = born ρ 1 := by
  rw [← complete A hA]
  have : (∑ j, spectralProjection A j) = ∑ j, (((1 : ℝ)) : ℂ) • spectralProjection A j := by simp
  rw [this, born_sum_smul]; unfold spectralWeight; simp
lemma sq_decomp (A : Mat I) (hA : A.IsHermitian) :
    A * A = ∑ j, (((spectralValue A j) ^ 2 : ℝ) : ℂ) • spectralProjection A j := by
  conv_lhs => rw [decomp A hA]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, orth A hA, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl; intro j _
  rw [smul_smul]; congr 1; push_cast; ring
lemma second_trace (A ρ : Mat I) (hA : A.IsHermitian) :
    ∑ j, spectralWeight A ρ j * spectralValue A j ^ 2 = born ρ (A * A) := by
  rw [sq_decomp A hA, born_sum_smul]; unfold spectralWeight
  apply Finset.sum_congr rfl; intro j _; ring
lemma var_trace (A ρ : Mat I) (hA : A.IsHermitian) :
    spectralVariance A ρ = born ρ (A * A) - 2 * spectralMean A ρ ^ 2 +
      spectralMean A ρ ^ 2 * born ρ 1 := by
  rw [← second_trace A ρ hA, ← weight_sum A ρ hA]
  unfold spectralVariance
  have hm : spectralMean A ρ = ∑ j, spectralWeight A ρ j * spectralValue A j := rfl
  simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  have e1 : ∑ j, spectralWeight A ρ j * (2 * spectralValue A j * spectralMean A ρ) =
      2 * spectralMean A ρ * spectralMean A ρ := by
    rw [show 2 * spectralMean A ρ * spectralMean A ρ =
      (∑ j, spectralWeight A ρ j * spectralValue A j) * (2 * spectralMean A ρ) by rw [← hm]; ring,
      Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [e1]
  have e2 : ∑ j, spectralWeight A ρ j * spectralMean A ρ ^ 2 =
      ∑ j, spectralMean A ρ ^ 2 * spectralWeight A ρ j := by
    apply Finset.sum_congr rfl; intro j _; ring
  rw [e2]; ring
end spectral
section transport
variable {I J : Type} [Fintype I] [Fintype J] {dI : DecidableEq I} {dJ : DecidableEq J}
lemma born_submatrix (g : J ≃ I) (ρ A : Mat I) :
    born (ρ.submatrix g g) (A.submatrix g g) = born ρ A := by
  unfold born
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp g (fun i => (ρ * A) i i)
lemma hsSq_submatrix (g : J ≃ I) (X : Mat I) : hsSq (X.submatrix g g) = hsSq X := by
  unfold hsSq
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp g (fun i => (Xᴴ * X) i i)
lemma state_submatrix (g : J ≃ I) (ρ : Mat I) (h : IsState ρ) : IsState (ρ.submatrix g g) := by
  refine ⟨(Matrix.posSemidef_submatrix_equiv g).mpr h.1, ?_⟩
  rw [← h.2]; simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp g (fun i => ρ i i)
lemma tensorPower_submatrix (g : J ≃ I) (ω : Mat I) (s : ℕ) :
    tensorPower (ω.submatrix g g) s =
      (tensorPower ω s).submatrix (Equiv.piCongrRight fun _ : Fin s => g)
        (Equiv.piCongrRight fun _ : Fin s => g) := by
  ext x y; rfl
lemma distanceObservable_submatrix (g : J ≃ I) (τ : Mat I) (s : ℕ) :
    distanceObservable (τ.submatrix g g) s =
      (distanceObservable τ s).submatrix (Equiv.piCongrRight fun _ : Fin s => g)
        (Equiv.piCongrRight fun _ : Fin s => g) := by
  have htr : Matrix.trace (τ.submatrix g g * τ.submatrix g g) = Matrix.trace (τ * τ) := by
    rw [Matrix.submatrix_mul_equiv]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp g (fun i => (τ * τ) i i)
  ext x y
  simp only [distanceObservable, htr, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply]
  congr 1
  · congr 1
    · congr 1; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      unfold swapRegisters
      split_ifs with h1 h2 h2 <;> first
        | rfl
        | (exfalso; apply h2; funext k; simp [h1])
        | (exfalso; apply h1; funext k; apply g.injective; have := congrFun h2 k; simpa using this)
    · congr 1; apply Finset.sum_congr rfl; intro i _
      unfold onRegister
      simp only [Matrix.submatrix_apply, Equiv.piCongrRight_apply, Pi.map_apply]
      congr 1
      split_ifs with h1 h2 h2 <;> first
        | rfl
        | (exfalso; apply h2; intro j hj; simp [h1 j hj])
        | (exfalso; apply h1; intro j hj; exact g.injective (h2 j hj))
  · congr 1
    by_cases hc : x = y
    · subst hc; simp
    · rw [if_neg hc, if_neg]
      intro h; apply hc; funext k
      exact g.injective (by simpa using congrFun h k)
end transport
section states
variable {I J : Type} [Fintype I] [Fintype J] {dI : DecidableEq I} {dJ : DecidableEq J}
lemma tensorStates_psd {m : ℕ} (ρ : Fin m → Mat I) (hρ : ∀ j, (ρ j).PosSemidef) :
    (tensorStates ρ).PosSemidef := by
  classical
  set W : (Fin m → I) → (Fin m → I) → ℂ :=
    fun κ a => ∏ j, ((hρ j).1.eigenvectorBasis (κ j)) (a j) with hW
  have key : tensorStates ρ = ∑ κ : Fin m → I,
      (((∏ j, spectralValue (ρ j) (κ j) : ℝ)) : ℂ) • Matrix.vecMulVec (W κ) (star (W κ)) := by
    ext a b
    simp only [tensorStates, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, hW, smul_eq_mul]
    have hd : ∀ j, ρ j (a j) (b j) = ∑ k, ((spectralValue (ρ j) k : ℝ) : ℂ) *
        (((hρ j).1.eigenvectorBasis k) (a j) * star (((hρ j).1.eigenvectorBasis k) (b j))) := by
      intro j
      conv_lhs => rw [decomp (ρ j) (hρ j).1]
      simp only [Matrix.sum_apply, Matrix.smul_apply, proj_apply (ρ j) (hρ j).1, smul_eq_mul]
    simp only [hd]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro κ _
    rw [star_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [key]
  apply Matrix.posSemidef_sum
  intro κ _
  apply Matrix.PosSemidef.smul (Matrix.posSemidef_vecMulVec_self_star _)
  have : (0 : ℝ) ≤ ∏ j, spectralValue (ρ j) (κ j) := by
    apply Finset.prod_nonneg; intro j _
    rw [value_eq (ρ j) (hρ j).1]; exact (hρ j).eigenvalues_nonneg _
  exact_mod_cast this
lemma channel_state (Φ : Mat I →ₗ[ℂ] Mat J) (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ)
    (ρ : Mat I) (hρ : IsState ρ) : IsState (Φ ρ) := by
  refine ⟨?_, by rw [hΦ.2]; exact hρ.2⟩
  let g : Fin 1 × I ≃ I := Equiv.uniqueProd I (Fin 1)
  let gJ : Fin 1 × J ≃ J := Equiv.uniqueProd J (Fin 1)
  have hX : (ρ.submatrix g g).PosSemidef := (Matrix.posSemidef_submatrix_equiv g).mpr hρ.1
  have h := hΦ.1 1 (ρ.submatrix g g) hX
  have : QAlgorithms.idTensorSuperop (⇑Φ) (ρ.submatrix g g) = (Φ ρ).submatrix gJ gJ := by
    ext p q
    have hp : p.1 = 0 := Subsingleton.elim _ _
    have hq : q.1 = 0 := Subsingleton.elim _ _
    simp only [QAlgorithms.idTensorSuperop, Matrix.of_apply, Matrix.submatrix_apply]
    congr 2
  rw [this] at h
  exact (Matrix.posSemidef_submatrix_equiv gJ).mp h
end states
section moments
variable {I : Type} [Fintype I] {dI : DecidableEq I}
lemma block_moments {r : ℕ} (hr : 1 ≤ r) (g : Fin r ≃ I) {s : ℕ} (hs : 2 ≤ s)
    (ω τ : Mat I) (hω : IsState ω) (hτ : IsState τ) :
    (distanceObservable τ s).IsHermitian ∧
    (∀ j, 0 ≤ spectralWeight (distanceObservable τ s) (tensorPower ω s) j) ∧
    ∑ j, spectralWeight (distanceObservable τ s) (tensorPower ω s) j = 1 ∧
    spectralMean (distanceObservable τ s) (tensorPower ω s) = hsSq (ω - τ) ∧
    spectralVariance (distanceObservable τ s) (tensorPower ω s) ≤
      4 * hsSq (ω - τ) / s + 64 / (s : ℝ) ^ 2 := by
  have h := spectral_estimator r s hr hs (ω.submatrix g g) (τ.submatrix g g)
    (state_submatrix g ω hω) (state_submatrix g τ hτ)
  obtain ⟨hA', -, -, -, hsum', hmean', hvar', hle'⟩ := h
  simp only [distanceObservable_submatrix, tensorPower_submatrix] at hA' hsum' hmean' hvar'
  have hsub : ω.submatrix g g - τ.submatrix g g = (ω - τ).submatrix g g := rfl
  rw [hsub, hsSq_submatrix] at hmean' hvar' hle'
  set E' : (Fin s → Fin r) ≃ (Fin s → I) := Equiv.piCongrRight fun _ : Fin s => g with hE'
  have hA : (distanceObservable τ s).IsHermitian := by
    have := hA'.submatrix E'.symm
    rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at this
  set A := distanceObservable τ s
  set R := tensorPower ω s
  have hR : R.PosSemidef := tensorStates_psd _ (fun _ => hω.1)
  refine ⟨hA, fun j => weight_nonneg A R hR j, ?_, ?_, ?_⟩
  · rw [weight_sum A R hA, ← born_submatrix E', Matrix.submatrix_one_equiv,
      ← weight_sum _ _ hA']
    exact hsum'
  · rw [mean_trace A R hA, ← born_submatrix E', ← mean_trace _ _ hA']; exact hmean'
  · have hv : spectralVariance A R = spectralVariance (A.submatrix E' E') (R.submatrix E' E') := by
      rw [var_trace A R hA, var_trace _ _ hA', mean_trace A R hA, mean_trace _ _ hA',
        Matrix.submatrix_mul_equiv, ← Matrix.submatrix_one_equiv E']
      simp only [born_submatrix]
    rw [hv]; exact hvar'.trans hle'
end moments
section effect
variable {X K : Type} [Fintype X] [Fintype K] {dX : DecidableEq X} {dK : DecidableEq K} {L : ℕ}
lemma proj_eq_vmv (B : Mat K) (hB : B.IsHermitian) (j : K) :
    spectralProjection B j = Matrix.vecMulVec (hB.eigenvectorBasis j) (star (hB.eigenvectorBasis j)) := by
  ext a b
  rw [proj_apply B hB]
  simp [Matrix.vecMulVec_apply]
lemma proj_herm (B : Mat K) (hB : B.IsHermitian) (j : K) : (spectralProjection B j).IsHermitian := by
  rw [proj_eq_vmv B hB]; exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
lemma effect_general (B : Fin L → Mat K) (hB : ∀ i, (B i).IsHermitian)
    (acc : (Fin L → K) → Prop) {dacc : DecidablePred acc}
    (f : X → Fin L → K) (hf : Function.Injective f) :
    IsEffect (fun x y : X => ∑ z : Fin L → K, if acc z then
      ∏ i, spectralProjection (B i) (z i) (f x i) (f y i) else 0) := by
  set W : (Fin L → K) → X → ℂ := fun z x => ∏ i, ((hB i).eigenvectorBasis (z i)) (f x i) with hW
  set M : (Fin L → K) → Mat X := fun z => Matrix.vecMulVec (W z) (star (W z)) with hM
  have hterm : ∀ z x y, ∏ i, spectralProjection (B i) (z i) (f x i) (f y i) = M z x y := by
    intro z x y
    simp only [hM, hW, Matrix.vecMulVec_apply, Pi.star_apply, star_prod, proj_apply _ (hB _),
      ← Finset.prod_mul_distrib]
  have hE : (fun x y : X => ∑ z : Fin L → K, if acc z then
      ∏ i, spectralProjection (B i) (z i) (f x i) (f y i) else 0) =
      ∑ z, if acc z then M z else 0 := by
    ext x y
    simp only [Matrix.sum_apply, hterm]
    apply Finset.sum_congr rfl; intro z _
    split_ifs <;> rfl
  have hall : ∑ z, M z = 1 := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [← hterm]
    rw [← Fintype.prod_sum (fun i j => spectralProjection (B i) j (f x i) (f y i))]
    have : ∀ i, ∑ j, spectralProjection (B i) j (f x i) (f y i) = (1 : Mat K) (f x i) (f y i) := by
      intro i; rw [← Matrix.sum_apply, complete (B i) (hB i)]
    simp only [this, Matrix.one_apply]
    rw [Finset.prod_boole]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : ¬ ∀ i ∈ Finset.univ, f x i = f y i := by
        intro h; exact hxy (hf (funext fun i => h i (Finset.mem_univ i)))
      rw [if_neg this, if_neg hxy]
  have hpsd : ∀ z, (M z).PosSemidef := fun z => Matrix.posSemidef_vecMulVec_self_star _
  rw [hE]
  refine ⟨Matrix.posSemidef_sum _ fun z _ => ?_, ?_⟩
  · split_ifs
    · exact hpsd z
    · exact Matrix.PosSemidef.zero
  · have : (1 : Mat X) - ∑ z, (if acc z then M z else 0) = ∑ z, if acc z then 0 else M z := by
      rw [← hall, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro z _
      split_ifs <;> simp
    rw [this]
    refine Matrix.posSemidef_sum _ fun z _ => ?_
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact hpsd z
lemma trace_herm_real (T P : Mat K) (hT : T.IsHermitian) (hP : P.IsHermitian) :
    Matrix.trace (T * P) = ((born T P : ℝ) : ℂ) := by
  unfold born
  symm
  rw [← Complex.conj_eq_iff_re]
  change star (Matrix.trace (T * P)) = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hT.eq, hP.eq, Matrix.trace_mul_comm]
lemma pair_sum (G : X ≃ (Fin L → K)) (F : Fin L → K → K → ℂ) :
    ∑ x, ∑ y, ∏ i, F i (G x i) (G y i) = ∏ i, ∑ a, ∑ b, F i a b := by
  symm
  calc ∏ i, ∑ a, ∑ b, F i a b = ∑ u : Fin L → K, ∏ i, ∑ b, F i (u i) b :=
        Fintype.prod_sum (fun i a => ∑ b, F i a b)
    _ = ∑ x, ∏ i, ∑ b, F i (G x i) b := (G.sum_comp (fun u => ∏ i, ∑ b, F i (u i) b)).symm
    _ = ∑ x, ∑ v : Fin L → K, ∏ i, F i (G x i) (v i) := by
        apply Finset.sum_congr rfl; intro x _
        exact Fintype.prod_sum (fun i b => F i (G x i) b)
    _ = ∑ x, ∑ y, ∏ i, F i (G x i) (G y i) := by
        apply Finset.sum_congr rfl; intro x _
        exact (G.sum_comp (fun v => ∏ i, F i (G x i) (v i))).symm
lemma born_general (T : Fin L → Mat K) (hT : ∀ i, (T i).IsHermitian)
    (B : Fin L → Mat K) (hB : ∀ i, (B i).IsHermitian)
    (acc : (Fin L → K) → Prop) {dacc : DecidablePred acc}
    (G : X ≃ (Fin L → K)) (R E : Mat X) (hR : ∀ x y, R x y = ∏ i, T i (G x i) (G y i))
    (hE : ∀ x y, E x y = ∑ z : Fin L → K, if acc z then
      ∏ i, spectralProjection (B i) (z i) (G x i) (G y i) else 0) :
    born R E = ∑ z : Fin L → K, if acc z then ∏ i, spectralWeight (B i) (T i) (z i) else 0 := by
  have htr : Matrix.trace (R * E) =
      ∑ z : Fin L → K, if acc z then
        ∏ i, Matrix.trace (T i * spectralProjection (B i) (z i)) else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hR, hE, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    split_ifs
    · simp only [← Finset.prod_mul_distrib]
      rw [pair_sum G (fun i a b => T i a b * spectralProjection (B i) (z i) b a)]
    · rfl
  unfold born
  rw [htr]
  simp only [trace_herm_real _ _ (hT _) (proj_herm _ (hB _) _)]
  simp only [← Complex.ofReal_prod]
  rw [show (∑ z : Fin L → K, if acc z then ((∏ i, born (T i) (spectralProjection (B i) (z i)) : ℝ) : ℂ) else 0)
      = ((∑ z : Fin L → K, if acc z then ∏ i, born (T i) (spectralProjection (B i) (z i)) else 0 : ℝ) : ℂ) by
    rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro z _; split_ifs <;> simp]
  rw [Complex.ofReal_re]
  rfl
end effect
section cheb
variable {Ω : Type} [Fintype Ω] {L : ℕ}
lemma total_one (p : Fin L → Ω → ℝ) (hp1 : ∀ i, ∑ ω, p i ω = 1) :
    ∑ z : Fin L → Ω, ∏ i, p i (z i) = 1 := by
  rw [← Fintype.prod_sum p]; simp [hp1]
lemma cheb_null (hL : 0 < L) (p x : Fin L → Ω → ℝ) (hp : ∀ i ω, 0 ≤ p i ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1) (hm : ∀ i, ∑ ω, p i ω * x i ω = 0) (c : ℝ) (hc : 0 < c)
    (acc : (Fin L → Ω) → Prop) {dacc : DecidablePred acc}
    (hacc : ∀ z, acc z ↔ (∑ i, x i (z i)) / L < c) :
    1 - (∑ i, ∑ ω, p i ω * (x i ω - ∑ ω', p i ω' * x i ω') ^ 2) / ((L : ℝ) ^ 2 * c ^ 2) ≤
      ∑ z : Fin L → Ω, if acc z then ∏ i, p i (z i) else 0 := by
  have hch := UB.block_chebyshev hL p x hp hp1 c hc
  have hmean : (∑ i, ∑ ω, p i ω * x i ω) / (L : ℝ) = 0 := by simp [hm]
  rw [hmean] at hch
  simp only [sub_zero] at hch
  have hsplit : (∑ z : Fin L → Ω, if acc z then ∏ i, p i (z i) else 0) +
      (∑ z : Fin L → Ω, if acc z then 0 else ∏ i, p i (z i)) = 1 := by
    rw [← Finset.sum_add_distrib, ← total_one p hp1]
    apply Finset.sum_congr rfl; intro z _; split_ifs <;> simp
  have hrej : (∑ z : Fin L → Ω, if acc z then 0 else ∏ i, p i (z i)) ≤
      ∑ z : Fin L → Ω, if c ≤ |(∑ i, x i (z i)) / L| then ∏ i, p i (z i) else 0 := by
    apply Finset.sum_le_sum; intro z _
    have hP : 0 ≤ ∏ i, p i (z i) := Finset.prod_nonneg fun i _ => hp i _
    by_cases ha : acc z
    · rw [if_pos ha]; split_ifs <;> simp [hP]
    · rw [if_neg ha, if_pos]
      rw [hacc] at ha
      push_neg at ha
      exact ha.trans (le_abs_self _)
  linarith
lemma cheb_alt (hL : 0 < L) (p x : Fin L → Ω → ℝ) (hp : ∀ i ω, 0 ≤ p i ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1) (c : ℝ)
    (hS : 2 * L * c ≤ ∑ i, ∑ ω, p i ω * x i ω) (hSpos : 0 < ∑ i, ∑ ω, p i ω * x i ω)
    (acc : (Fin L → Ω) → Prop) {dacc : DecidablePred acc}
    (hacc : ∀ z, acc z ↔ (∑ i, x i (z i)) / L < c) :
    (∑ z : Fin L → Ω, if acc z then ∏ i, p i (z i) else 0) ≤
      (∑ i, ∑ ω, p i ω * (x i ω - ∑ ω', p i ω' * x i ω') ^ 2) /
        ((L : ℝ) ^ 2 * ((∑ i, ∑ ω, p i ω * x i ω) / (2 * L)) ^ 2) := by
  set S := ∑ i, ∑ ω, p i ω * x i ω with hSdef
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have ha : 0 < S / (2 * L) := by positivity
  have hch := UB.block_chebyshev hL p x hp hp1 (S / (2 * L)) ha
  refine le_trans ?_ hch
  apply Finset.sum_le_sum; intro z _
  have hP : 0 ≤ ∏ i, p i (z i) := Finset.prod_nonneg fun i _ => hp i _
  by_cases hz : acc z
  · rw [if_pos hz, if_pos]
    rw [hacc] at hz
    have hc : c ≤ S / (2 * L) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : S / L - S / (2 * L) = S / (2 * L) := by field_simp; ring
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith
  · rw [if_neg hz]; split_ifs <;> simp [hP]
end cheb
end CliffordCert.Optimal.CBAux
attribute [local instance] Classical.propDecidable Classical.decEq
open CliffordCert.Optimal CliffordCert.Optimal.CBAux
theorem solution (n q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) :
    ∃ C : EncoderFamily n q, 0 < C.length ∧ (C.length : ℝ) ≤ 6 * (2 : ℝ)^(2*n) / (2 : ℝ)^(2*q) ∧
    ∀ (σ : Mat (Bits n)) (ε : ℝ), IsState σ → 0 < ε → ε ≤ 1 →
      2 ≤ blockSize n ε ∧
      ((C.length * blockSize n ε : ℕ) : ℝ) ≤ 774 * (2 : ℝ)^(3*n) / ((2 : ℝ)^(2*q) * ε^2) ∧
      (∀ j, WildeQIT.EntBreaking.IsQuantumChannel (blockSchedule hqn C ε j)) ∧
      IsEffect (blockEffect hqn C σ ε) ∧
      (∀ ρ, IsState ρ → born (tensorStates (fun j => blockSchedule hqn C ε j ρ)) (blockEffect hqn C σ ε) = blockAcceptance hqn C σ ρ ε) ∧
      (2 / 3 : ℝ) ≤ blockAcceptance hqn C σ σ ε ∧
      ∀ ρ, IsState ρ → ε ≤ WildeQIT.traceNorm (ρ - σ) → blockAcceptance hqn C σ ρ ε ≤ 1 / 3 := by
  obtain ⟨C, hCpos, hClen, hCch, hCcomp, -, -⟩ := universal_clifford_compression n q hq hqn
  refine ⟨C, hCpos, hClen, ?_⟩
  intro σ ε hσ hε hε1
  have hK1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hQ1 : (1:ℝ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hQK : (2:ℝ)^q ≤ 2^n := pow_le_pow_right₀ (by norm_num) hqn
  have he : 0 < ε^2 := by positivity
  have he1 : ε^2 ≤ 1 := by nlinarith
  have hs_ge : 128 * (2:ℝ)^n / ε^2 ≤ (blockSize n ε : ℝ) := Nat.le_ceil _
  have hs_lt : (blockSize n ε : ℝ) < 128 * (2:ℝ)^n / ε^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hbig : (128:ℝ) * 2^n ≤ 128 * (2:ℝ)^n / ε^2 := by
    rw [le_div_iff₀ he]; nlinarith
  have hsK : 128 * (2:ℝ)^n ≤ blockSize n ε * ε^2 := (div_le_iff₀ he).mp hs_ge
  have hs2 : 2 ≤ blockSize n ε := by
    have : (2:ℝ) ≤ blockSize n ε := by linarith
    exact_mod_cast this
  have hspos : 0 < blockSize n ε := by omega
  have hLQ : (C.length:ℝ) * ((2:ℝ)^q)^2 ≤ 6 * ((2:ℝ)^n)^2 := by
    have h := hClen
    rw [le_div_iff₀ (by positivity)] at h
    have e1 : (2:ℝ)^(2*n) = ((2:ℝ)^n)^2 := by rw [← pow_mul, mul_comm]
    have e2 : (2:ℝ)^(2*q) = ((2:ℝ)^q)^2 := by rw [← pow_mul, mul_comm]
    rw [e1, e2] at h; linarith
  have hLr : (0:ℝ) < C.length := by exact_mod_cast hCpos
  have hsr : (0:ℝ) < blockSize n ε := by exact_mod_cast hspos
  have hcard : Fintype.card (Bits q) = 2^q := by simp [Bits]
  have hcardn : Fintype.card (Bits n) = 2^n := by simp [Bits]
  let g : Fin (2^q) ≃ Bits q := (Fintype.equivFinOfCardEq hcard).symm
  have hr : 1 ≤ 2^q := Nat.one_le_two_pow
  have hst : ∀ i (ρ : Mat (Bits n)), IsState ρ → IsState (compression hqn (C.unitary i) ρ) :=
    fun i ρ hρ => channel_state _ (hCch i) ρ hρ
  have hB : ∀ i, (blockObservable hqn C σ ε i).IsHermitian :=
    fun i => (block_moments hr g hs2 _ _ (hst i σ hσ) (hst i σ hσ)).1
  have hsched : ∀ (i : Fin C.length) (j : Fin (blockSize n ε)),
      blockSchedule hqn C ε (finProdFinEquiv (i, j)) = compression hqn (C.unitary i) := by
    intro i j
    rw [blockSchedule, dif_pos hspos]
    congr 2
    ext
    simp only [finProdFinEquiv_apply_val]
    rw [Nat.add_mul_div_left _ _ hspos, Nat.div_eq_of_lt j.isLt, zero_add]
  let G : (Fin (C.length * blockSize n ε) → Bits q) ≃ (Fin C.length → Fin (blockSize n ε) → Bits q) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  have hGapp : ∀ x i j, G x i j = x (finProdFinEquiv (i, j)) := fun x i j => rfl
  have hG : ∀ x, regroup x = G x := by
    intro x; funext i j; rw [hGapp]; unfold regroup; congr 1; ext
    simp only [finProdFinEquiv_apply_val]; ring
  have hEff : ∀ x y, blockEffect hqn C σ ε x y = ∑ z : Fin C.length → Fin (blockSize n ε) → Bits q,
      if acceptsOutcome hqn C σ ε z then
        ∏ i, spectralProjection (blockObservable hqn C σ ε i) (z i) (G x i) (G y i) else 0 := by
    intro x y; simp only [blockEffect, hG]
  refine ⟨hs2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    have hs129 : (blockSize n ε : ℝ) ≤ 129 * (2:ℝ)^n / ε^2 := by
      have : (1:ℝ) ≤ (2:ℝ)^n / ε^2 := by rw [le_div_iff₀ he]; linarith
      have e : 129 * (2:ℝ)^n / ε^2 = 128 * (2:ℝ)^n / ε^2 + (2:ℝ)^n / ε^2 := by ring
      linarith
    push_cast
    have e3 : (2:ℝ)^(3*n) = ((2:ℝ)^n)^2 * 2^n := by rw [← pow_mul, ← pow_add]; ring_nf
    have e2 : (2:ℝ)^(2*q) = ((2:ℝ)^q)^2 := by rw [← pow_mul, mul_comm]
    rw [e3, e2, le_div_iff₀ (by positivity)]
    have hL' : (C.length:ℝ) ≤ 6 * ((2:ℝ)^n)^2 / ((2:ℝ)^q)^2 := by
      rw [le_div_iff₀ (by positivity)]; exact hLQ
    calc (C.length:ℝ) * blockSize n ε * (((2:ℝ)^q)^2 * ε^2)
        = ((C.length:ℝ) * ((2:ℝ)^q)^2) * ((blockSize n ε : ℝ) * ε^2) := by ring
      _ ≤ (6 * ((2:ℝ)^n)^2) * (129 * (2:ℝ)^n) := by
          apply mul_le_mul hLQ _ (by positivity) (by positivity)
          rw [le_div_iff₀ he] at hs129; exact hs129
      _ = 774 * (((2:ℝ)^n)^2 * 2^n) := by ring
  · intro j
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [hsched]; exact hCch i
  · rw [show blockEffect hqn C σ ε = fun x y => ∑ z : Fin C.length → Fin (blockSize n ε) → Bits q,
      if acceptsOutcome hqn C σ ε z then
        ∏ i, spectralProjection (blockObservable hqn C σ ε i) (z i) (G x i) (G y i) else 0 from by
      ext x y; exact hEff x y]
    exact effect_general _ hB _ G G.injective
  · intro ρ hρ
    have hR : ∀ x y, tensorStates (fun j => blockSchedule hqn C ε j ρ) x y =
        ∏ i, tensorPower (compression hqn (C.unitary i) ρ) (blockSize n ε) (G x i) (G y i) := by
      intro x y
      simp only [tensorStates, tensorPower]
      rw [← Equiv.prod_comp (finProdFinEquiv : Fin C.length × Fin (blockSize n ε) ≃ _),
        Fintype.prod_prod_type]
      apply Finset.prod_congr rfl; intro i _
      apply Finset.prod_congr rfl; intro j _
      rw [hsched, hGapp, hGapp]
    rw [born_general (fun i => tensorPower (compression hqn (C.unitary i) ρ) (blockSize n ε))
      (fun i => (tensorStates_psd _ fun _ => (hst i ρ hρ).1).isHermitian) _ hB _ G _ _ hR hEff]
    rfl
  · 
    have hm := fun i => block_moments (dI := inferInstance) hr g hs2 _ _ (hst i σ hσ) (hst i σ hσ)
    set c : ℝ := ε^2 / ((2:ℝ)^q * C.length) / 2 with hcdef
    have hc : 0 < c := by positivity
    have hmean0 : ∀ i, ∑ ω, spectralWeight (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) σ) (blockSize n ε)) ω *
        spectralValue (blockObservable hqn C σ ε i) ω = 0 := by
      intro i
      have h := (hm i).2.2.2.1
      rw [sub_self] at h
      simp only [hsSq, Matrix.conjTranspose_zero, zero_mul, Matrix.trace_zero, Complex.zero_re] at h
      exact h
    have key := cheb_null (dacc := fun _ => Classical.propDecidable _) hCpos
      (fun i ω => spectralWeight (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) σ) (blockSize n ε)) ω)
      (fun i ω => spectralValue (blockObservable hqn C σ ε i) ω)
      (fun i ω => (hm i).2.1 ω) (fun i => (hm i).2.2.1) hmean0 c hc
      (acceptsOutcome hqn C σ ε) (fun z => Iff.rfl)
    have hV : ∀ i, ∑ ω, spectralWeight (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) σ) (blockSize n ε)) ω *
        (spectralValue (blockObservable hqn C σ ε i) ω -
          ∑ ω', spectralWeight (blockObservable hqn C σ ε i)
            (tensorPower (compression hqn (C.unitary i) σ) (blockSize n ε)) ω' *
          spectralValue (blockObservable hqn C σ ε i) ω') ^ 2 ≤ 64 / (blockSize n ε : ℝ)^2 := by
      intro i
      have h := (hm i).2.2.2.2
      rw [sub_self] at h
      simp only [hsSq, Matrix.conjTranspose_zero, zero_mul, Matrix.trace_zero, Complex.zero_re,
        mul_zero, zero_div, zero_add] at h
      exact h
    have hSV := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hV i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSV
    have hLc : (C.length : ℝ)^2 * c^2 = (ε^2 / (2 * (2:ℝ)^q))^2 := by
      rw [hcdef]; field_simp; try ring
    rw [hLc] at key
    have hfin : (C.length : ℝ) * (64 / (blockSize n ε : ℝ)^2) / (ε^2 / (2 * (2:ℝ)^q))^2 ≤ 1/3 := by
      rw [div_le_iff₀ (by positivity)]
      have e : 1/3 * (ε^2 / (2 * (2:ℝ)^q))^2 = (blockSize n ε * ε^2)^2 / (12 * ((2:ℝ)^q)^2) /
          (blockSize n ε : ℝ)^2 := by field_simp; ring
      rw [e, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity), le_div_iff₀ (by positivity)]
      have h1 : (128 * (2:ℝ)^n)^2 ≤ (blockSize n ε * ε^2)^2 :=
        pow_le_pow_left₀ (by positivity) hsK 2
      nlinarith [hLQ, h1]
    have hdiv := div_le_div_of_nonneg_right hSV (by positivity : (0:ℝ) ≤ (ε^2 / (2 * (2:ℝ)^q))^2)
    show (2/3 : ℝ) ≤ ∑ z : Fin C.length → Fin (blockSize n ε) → Bits q,
      if acceptsOutcome hqn C σ ε z then ∏ i, spectralWeight (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) σ) (blockSize n ε)) (z i) else 0
    linarith
  · 
    intro ρ hρ hdist
    have hm := fun i => block_moments (dI := inferInstance) hr g hs2 _ _ (hst i ρ hρ) (hst i σ hσ)
    set c : ℝ := ε^2 / ((2:ℝ)^q * C.length) / 2 with hcdef
    set S : ℝ := ∑ i, hsSq (compression hqn (C.unitary i) ρ - compression hqn (C.unitary i) σ)
      with hSdef
    set T := ρ - σ with hTdef
    have hT : T.IsHermitian := hρ.1.isHermitian.sub hσ.1.isHermitian
    have htr : Matrix.trace T = 0 := by rw [hTdef, Matrix.trace_sub, hρ.2, hσ.2, sub_self]
    have hcomp := hCcomp T hT htr
    simp only [hTdef, map_sub] at hcomp
    have hnf := Tools.hermitian_norm_facts T hT
    have hhs0 : 0 ≤ hsSq T := by rw [hnf.2.1]; positivity
    have hεT : ε^2 ≤ (2:ℝ)^n * hsSq T := by
      have h3 := hnf.2.2.1
      rw [hcardn, hsNorm] at h3
      push_cast at h3
      rw [← Real.sqrt_mul (by positivity)] at h3
      have := hdist.trans h3
      have h4 := pow_le_pow_left₀ hε.le this 2
      rwa [Real.sq_sqrt (by positivity)] at h4
    have hSQ : ε^2 ≤ S * (2:ℝ)^q := by
      have h5 : (2:ℝ)^n / (2:ℝ)^q * hsSq T ≤ S := hcomp
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
      linarith
    have hSpos : 0 < S := by
      by_contra hneg; push Not at hneg; nlinarith
    have hmeanS : ∑ i, ∑ ω, spectralWeight (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) ρ) (blockSize n ε)) ω *
        spectralValue (blockObservable hqn C σ ε i) ω = S := by
      apply Finset.sum_congr rfl; intro i _; exact (hm i).2.2.2.1
    have h2Lc : 2 * C.length * c = ε^2 / (2:ℝ)^q := by rw [hcdef]; field_simp
    have hS2 : 2 * C.length * c ≤ ∑ i, ∑ ω, spectralWeight (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) ρ) (blockSize n ε)) ω *
        spectralValue (blockObservable hqn C σ ε i) ω := by
      rw [hmeanS, h2Lc, div_le_iff₀ (by positivity)]; exact hSQ
    have key := cheb_alt (dacc := fun _ => Classical.propDecidable _) hCpos
      (fun i ω => spectralWeight (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) ρ) (blockSize n ε)) ω)
      (fun i ω => spectralValue (blockObservable hqn C σ ε i) ω)
      (fun i ω => (hm i).2.1 ω) (fun i => (hm i).2.2.1) c hS2 (by rw [hmeanS]; exact hSpos)
      (acceptsOutcome hqn C σ ε) (fun z => Iff.rfl)
    simp only [hmeanS] at key
    have hSV := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hm i).2.2.2.2)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hSV
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSV
    have hLS : (C.length : ℝ)^2 * (S / (2 * C.length))^2 = S^2 / 4 := by field_simp; ring
    rw [hLS] at key
    set t := S * blockSize n ε with htdef
    have ht : 128 * (2:ℝ)^n ≤ t * (2:ℝ)^q := by nlinarith [hsK, hSQ]
    have ht128 : 128 ≤ t := by
      by_contra hneg; push Not at hneg
      have : t * (2:ℝ)^q < 128 * (2:ℝ)^q := mul_lt_mul_of_pos_right hneg (by positivity)
      linarith
    have hL6 : 16384 * (C.length : ℝ) ≤ 6 * t^2 := by
      have h1 : (128 * (2:ℝ)^n)^2 ≤ (t * (2:ℝ)^q)^2 := pow_le_pow_left₀ (by positivity) ht 2
      have h2 : 16384 * (C.length : ℝ) * ((2:ℝ)^q)^2 ≤ 6 * t^2 * ((2:ℝ)^q)^2 := by
        calc 16384 * (C.length : ℝ) * ((2:ℝ)^q)^2 = 16384 * ((C.length : ℝ) * ((2:ℝ)^q)^2) := by ring
          _ ≤ 16384 * (6 * ((2:ℝ)^n)^2) := by linarith
          _ = 6 * (128 * (2:ℝ)^n)^2 := by ring
          _ ≤ 6 * (t * (2:ℝ)^q)^2 := by linarith
          _ = 6 * t^2 * ((2:ℝ)^q)^2 := by ring
      exact le_of_mul_le_mul_right h2 (by positivity)
    have hfin : (4 * S / blockSize n ε + C.length * (64 / (blockSize n ε : ℝ)^2)) / (S^2/4) ≤ 1/3 := by
      rw [div_le_iff₀ (by positivity)]
      have e : 4 * S / blockSize n ε + C.length * (64 / (blockSize n ε : ℝ)^2) =
          (4 * t + 64 * C.length) / (blockSize n ε : ℝ)^2 := by rw [htdef]; field_simp; try ring
      have e2 : 1/3 * (S^2/4) = t^2 / 12 / (blockSize n ε : ℝ)^2 := by rw [htdef]; field_simp; ring
      rw [e, e2, div_le_div_iff_of_pos_right (by positivity)]
      have htt : 128 * t ≤ t * t := mul_le_mul_of_nonneg_right ht128 (by linarith)
      have hsq : t^2 = t * t := by ring
      rw [hsq]
      linarith
    have hSV' : ∑ i, spectralVariance (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) ρ) (blockSize n ε)) ≤
        4 * S / blockSize n ε + C.length * (64 / (blockSize n ε : ℝ)^2) := hSV
    have key' : (∑ z : Fin C.length → Fin (blockSize n ε) → Bits q,
      if acceptsOutcome hqn C σ ε z then ∏ i, spectralWeight (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) ρ) (blockSize n ε)) (z i) else 0) ≤
        (∑ i, spectralVariance (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) ρ) (blockSize n ε))) / (S^2/4) := key
    have hdiv := div_le_div_of_nonneg_right hSV' (by positivity : (0:ℝ) ≤ S^2/4)
    show (∑ z : Fin C.length → Fin (blockSize n ε) → Bits q,
      if acceptsOutcome hqn C σ ε z then ∏ i, spectralWeight (blockObservable hqn C σ ε i)
        (tensorPower (compression hqn (C.unitary i) ρ) (blockSize n ε)) (z i) else 0) ≤ 1/3
    linarith
