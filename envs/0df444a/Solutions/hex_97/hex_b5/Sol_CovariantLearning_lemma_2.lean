-- Prove2me | solution 1 for CovariantLearning.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:55:17.844232+00:00
-- url     : https://prove2.me/submissions/4f75c988-0b2f-4ad9-95c5-a9332f2469c3

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

open CovariantLearning
namespace L2Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma msqrt_sa (A : Matrix ι ι ℂ) : IsSelfAdjoint (msqrt A) := cfc_predicate _ _

lemma msqrt_ct (A : Matrix ι ι ℂ) : (msqrt A)ᴴ = msqrt A := (msqrt_sa A).star_eq

lemma spec_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∀ x ∈ spectrum ℝ A, 0 ≤ x := by
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma msqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : msqrt A * msqrt A = A := by
  unfold msqrt
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  have hsa : IsSelfAdjoint A := hA.isHermitian
  conv_rhs => rw [← cfc_id' ℝ A hsa]
  apply cfc_congr
  intro x hx
  exact Real.mul_self_sqrt (spec_nonneg hA x hx)

lemma msqrt_unique {A B : Matrix ι ι ℂ} (hB : B.PosSemidef) (hBA : B * B = A) : msqrt A = B := by
  subst hBA
  unfold msqrt
  have hsa : IsSelfAdjoint B := hB.isHermitian
  have h1 : B * B = cfc (fun x : ℝ => x * x) B := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) B, cfc_id' ℝ B hsa]
  rw [h1, ← cfc_comp Real.sqrt (fun x : ℝ => x * x) B]
  conv_rhs => rw [← cfc_id' ℝ B hsa]
  apply cfc_congr
  intro x hx
  simp only [Function.comp]
  exact Real.sqrt_mul_self (spec_nonneg hB x hx)

lemma msqrt_psd {A : Matrix ι ι ℂ} (hA : IsSelfAdjoint A) : (msqrt A).PosSemidef := by
  have hH : (msqrt A).IsHermitian := msqrt_sa A
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have h1 := hH.eigenvalues_mem_spectrum_real i
  have h2 : spectrum ℝ (msqrt A) = Real.sqrt '' spectrum ℝ A := by
    unfold msqrt
    exact cfc_map_spectrum Real.sqrt A
  rw [h2] at h1
  obtain ⟨x, _, hx⟩ := h1
  show (0 : ℝ) ≤ hH.eigenvalues i
  rw [← hx]
  exact Real.sqrt_nonneg x

lemma comm_of_conj {g A : Matrix ι ι ℂ} (hg1 : gᴴ * g = 1) (h : g * A * gᴴ = A) :
    g * A = A * g := by
  calc g * A = g * A * (gᴴ * g) := by rw [hg1, Matrix.mul_one]
    _ = (g * A * gᴴ) * g := by simp only [Matrix.mul_assoc]
    _ = A * g := by rw [h]

lemma conj_of_comm {g A : Matrix ι ι ℂ} (hg2 : g * gᴴ = 1) (h : g * A = A * g) :
    g * A * gᴴ = A := by
  rw [h, Matrix.mul_assoc, hg2, Matrix.mul_one]

lemma ct_comm {g A : Matrix ι ι ℂ} (hg1 : gᴴ * g = 1) (hg2 : g * gᴴ = 1) (h : g * A = A * g) :
    g * Aᴴ = Aᴴ * g := by
  have h' : Aᴴ * gᴴ = gᴴ * Aᴴ := by
    have := congrArg Matrix.conjTranspose h
    simpa [Matrix.conjTranspose_mul] using this
  calc g * Aᴴ = g * Aᴴ * (gᴴ * g) := by rw [hg1, Matrix.mul_one]
    _ = g * (Aᴴ * gᴴ) * g := by simp only [Matrix.mul_assoc]
    _ = g * (gᴴ * Aᴴ) * g := by rw [h']
    _ = (g * gᴴ) * Aᴴ * g := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * g := by rw [hg2, Matrix.one_mul]

noncomputable def conjHom (V : Matrix ι ι ℂ) (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1) :
    Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix ι ι ℂ where
  toFun X := V * X * Vᴴ
  map_one' := by simp [hV2]
  map_mul' X Y := by
    calc V * (X * Y) * Vᴴ = V * X * (Vᴴ * V) * Y * Vᴴ := by rw [hV1]; simp [Matrix.mul_assoc]
      _ = V * X * Vᴴ * (V * Y * Vᴴ) := by simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV2]
  map_star' X := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma msqrt_comm {g A : Matrix ι ι ℂ} (hg1 : gᴴ * g = 1) (hg2 : g * gᴴ = 1)
    (hA : IsSelfAdjoint A) (h : g * A = A * g) : g * msqrt A = msqrt A * g := by
  apply comm_of_conj hg1
  have hφA : IsSelfAdjoint (g * A * gᴴ) := by rw [conj_of_comm hg2 h]; exact hA
  have hcont : Continuous (conjHom g hg1 hg2) := by
    show Continuous (fun X : Matrix ι ι ℂ => g * X * gᴴ)
    fun_prop
  have hmap := StarAlgHom.map_cfc (conjHom g hg1 hg2) Real.sqrt A
    Real.continuous_sqrt.continuousOn hcont hA hφA
  have e1 : ∀ X, conjHom g hg1 hg2 X = g * X * gᴴ := fun X => rfl
  rw [e1, e1, conj_of_comm hg2 h] at hmap
  unfold msqrt
  exact hmap

lemma inv_comm {g R : Matrix ι ι ℂ} (hR : IsUnit R.det) (h : g * R = R * g) :
    g * R⁻¹ = R⁻¹ * g := by
  calc g * R⁻¹ = R⁻¹ * (R * g) * R⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul]
    _ = R⁻¹ * (g * R) * R⁻¹ := by rw [← h]
    _ = R⁻¹ * g := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]

/-- the matrix `Φ(h, e) = ψ(e, h)` of a vector on `E ⊗ H` -/
def phiM (ψ : ι × ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun h e => ψ (e, h)

lemma ptrace1_outer (ψ : ι × ι → ℂ) : ptrace1 (outer ψ ψ) = phiM ψ * (phiM ψ)ᴴ := by
  ext h h'
  simp [ptrace1, outer, phiM, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma phiM_kron (W X : Matrix ι ι ℂ) (ψ : ι × ι → ℂ) :
    phiM ((mconj W ⊗ₖ X) *ᵥ ψ) = X * phiM ψ * Wᴴ := by
  ext h e
  simp only [phiM, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, mconj,
    Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e' _
  apply Finset.sum_congr rfl
  intro h' _
  ring

lemma phiM_canonPur (ρ : Matrix ι ι ℂ) : phiM (canonPur ρ) = msqrt ρ := by
  ext h e
  simp [phiM, canonPur, choiVec]

lemma phiM_inj {ψ ψ' : ι × ι → ℂ} (h : phiM ψ = phiM ψ') : ψ = ψ' := by
  funext p
  have := congrFun (congrFun h p.2) p.1
  simpa [phiM] using this

lemma unitary_entry_le (W : Matrix ι ι ℂ) (hW : W * Wᴴ = 1) (i j : ι) : ‖W i j‖ ≤ 1 := by
  have h := congrFun (congrFun hW i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ k, Complex.normSq (W i k) = 1 := by
    have : ∑ k, W i k * star (W i k) = ((∑ k, Complex.normSq (W i k) : ℝ) : ℂ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro k _
      rw [Complex.star_def, Complex.mul_conj]
    rw [this] at h
    exact_mod_cast h
  have h3 : Complex.normSq (W i j) ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun k => Complex.normSq (W i k))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  have h4 : ‖W i j‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq]; exact h3
  nlinarith [norm_nonneg (W i j)]

/-- the unitary matrices -/
def uSet : Set (Matrix ι ι ℂ) := {W | Wᴴ * W = 1 ∧ W * Wᴴ = 1}

lemma uSet_closed : IsClosed (uSet (ι := ι)) := by
  have hc1 : Continuous fun W : Matrix ι ι ℂ => Wᴴ * W :=
    (continuous_id.matrix_conjTranspose).matrix_mul continuous_id
  have hc2 : Continuous fun W : Matrix ι ι ℂ => W * Wᴴ :=
    continuous_id.matrix_mul (continuous_id.matrix_conjTranspose)
  exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)

lemma uSet_compact : IsCompact (uSet (ι := ι)) := by
  have hK : IsCompact (Set.pi Set.univ
      (fun _ : ι => Set.pi Set.univ (fun _ : ι => Metric.closedBall (0 : ℂ) 1)) :
        Set (Matrix ι ι ℂ)) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  apply hK.of_isClosed_subset uSet_closed
  intro W hW
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  intro i j
  exact unitary_entry_le W hW.2 i j

lemma exists_seq (A : Matrix ι ι ℂ) : ∃ s : ℕ → ℝ, Filter.Tendsto s Filter.atTop (nhds 0) ∧
    ∀ k, IsUnit (A + ((s k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).det := by
  set p := (-A).charpoly with hp
  have hp0 : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hdet : ∀ t : ℂ, (A + t • (1 : Matrix ι ι ℂ)).det = p.eval t := by
    intro t
    rw [hp, Matrix.eval_charpoly]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [add_comm]
  have hfin : Set.Finite {k : ℕ | p.IsRoot (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)} := by
    have h1 := Polynomial.finite_setOfPred_isRoot hp0
    have hinj : Function.Injective (fun k : ℕ => (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) := by
      intro a b hab
      simp only at hab
      have hab' : (1 : ℝ) / ((a : ℝ) + 1) = 1 / ((b : ℝ) + 1) := by exact_mod_cast hab
      have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      rw [div_eq_div_iff ha.ne' hb.ne'] at hab'
      have : (a : ℝ) = b := by linarith
      exact_mod_cast this
    exact h1.preimage (hinj.injOn)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨fun k => 1 / (((k + N + 1 : ℕ) : ℝ) + 1), ?_, fun k => ?_⟩
  · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 : Filter.Tendsto (fun k : ℕ => k + N + 1) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_mono (fun k => (by simp; omega : id k ≤ k + N + 1))
        Filter.tendsto_id
    exact h1.comp h2
  · rw [hdet, isUnit_iff_ne_zero]
    intro hroot
    have hmem : (k + N + 1) ∈ {k : ℕ | p.IsRoot (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)} := hroot
    have := hN hmem
    omega

theorem polar_comm {G : Type} (f : G → Matrix ι ι ℂ) (hf1 : ∀ g, (f g)ᴴ * f g = 1)
    (hf2 : ∀ g, f g * (f g)ᴴ = 1) (A : Matrix ι ι ℂ) (hA : ∀ g, f g * A = A * f g) :
    ∃ W : Matrix ι ι ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ (∀ g, f g * W = W * f g) ∧
      A = msqrt (A * Aᴴ) * W := by
  obtain ⟨s, hslim, hsunit⟩ := exists_seq A
  set Ak : ℕ → Matrix ι ι ℂ := fun k => A + ((s k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) with hAk
  set Rk : ℕ → Matrix ι ι ℂ := fun k => msqrt (Ak k * (Ak k)ᴴ) with hRk
  set Wk : ℕ → Matrix ι ι ℂ := fun k => (Rk k)⁻¹ * Ak k with hWk
  have hsa : ∀ k, IsSelfAdjoint (Ak k * (Ak k)ᴴ) := fun k => by
    unfold IsSelfAdjoint
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hpsd : ∀ k, (Ak k * (Ak k)ᴴ).PosSemidef := fun k =>
    Matrix.posSemidef_self_mul_conjTranspose _
  have hRR : ∀ k, Rk k * Rk k = Ak k * (Ak k)ᴴ := fun k => msqrt_mul_self (hpsd k)
  have hRu : ∀ k, IsUnit (Rk k).det := by
    intro k
    have h1 : IsUnit (Ak k * (Ak k)ᴴ).det := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose]
      exact (hsunit k).mul (hsunit k).star
    rw [← hRR k, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  have hRct : ∀ k, (Rk k)ᴴ = Rk k := fun k => msqrt_ct _
  have hRinvct : ∀ k, ((Rk k)⁻¹)ᴴ = (Rk k)⁻¹ := fun k => by
    rw [Matrix.conjTranspose_nonsing_inv, hRct]
  have hW2 : ∀ k, Wk k * (Wk k)ᴴ = 1 := by
    intro k
    simp only [hWk]
    rw [Matrix.conjTranspose_mul, hRinvct]
    calc (Rk k)⁻¹ * Ak k * ((Ak k)ᴴ * (Rk k)⁻¹)
        = (Rk k)⁻¹ * (Ak k * (Ak k)ᴴ) * (Rk k)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Rk k)⁻¹ * (Rk k * Rk k) * (Rk k)⁻¹ := by rw [hRR]
      _ = 1 := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hRu k), Matrix.one_mul,
            Matrix.mul_nonsing_inv _ (hRu k)]
  have hW1 : ∀ k, (Wk k)ᴴ * Wk k = 1 := fun k => mul_eq_one_comm.mp (hW2 k)
  have hAkc : ∀ g k, f g * Ak k = Ak k * f g := by
    intro g k
    simp only [hAk, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hA g]
  have hAkct : ∀ g k, f g * (Ak k)ᴴ = (Ak k)ᴴ * f g := fun g k =>
    ct_comm (hf1 g) (hf2 g) (hAkc g k)
  have hρkc : ∀ g k, f g * (Ak k * (Ak k)ᴴ) = (Ak k * (Ak k)ᴴ) * f g := by
    intro g k
    calc f g * (Ak k * (Ak k)ᴴ) = (f g * Ak k) * (Ak k)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (Ak k * f g) * (Ak k)ᴴ := by rw [hAkc]
      _ = Ak k * (f g * (Ak k)ᴴ) := Matrix.mul_assoc _ _ _
      _ = Ak k * ((Ak k)ᴴ * f g) := by rw [hAkct]
      _ = (Ak k * (Ak k)ᴴ) * f g := (Matrix.mul_assoc _ _ _).symm
  have hRc : ∀ g k, f g * Rk k = Rk k * f g := fun g k =>
    msqrt_comm (hf1 g) (hf2 g) (hsa k) (hρkc g k)
  have hRic : ∀ g k, f g * (Rk k)⁻¹ = (Rk k)⁻¹ * f g := fun g k => inv_comm (hRu k) (hRc g k)
  have hWc : ∀ g k, f g * Wk k = Wk k * f g := by
    intro g k
    simp only [hWk]
    calc f g * ((Rk k)⁻¹ * Ak k) = (f g * (Rk k)⁻¹) * Ak k := (Matrix.mul_assoc _ _ _).symm
      _ = ((Rk k)⁻¹ * f g) * Ak k := by rw [hRic]
      _ = (Rk k)⁻¹ * (f g * Ak k) := Matrix.mul_assoc _ _ _
      _ = (Rk k)⁻¹ * (Ak k * f g) := by rw [hAkc]
      _ = ((Rk k)⁻¹ * Ak k) * f g := (Matrix.mul_assoc _ _ _).symm
  have hAW : ∀ k, Ak k * (Wk k)ᴴ = Rk k := by
    intro k
    simp only [hWk]
    rw [Matrix.conjTranspose_mul, hRinvct, ← Matrix.mul_assoc, ← hRR k, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (hRu k), Matrix.mul_one]
  have hmem : ∀ k, Wk k ∈ uSet := fun k => ⟨hW1 k, hW2 k⟩
  have : FirstCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℂ))
  obtain ⟨W, hWmem, φ, hφ, hlim⟩ := uSet_compact.tendsto_subseq hmem
  have hsφ : Filter.Tendsto (s ∘ φ) Filter.atTop (nhds 0) := hslim.comp hφ.tendsto_atTop
  have hAlim : Filter.Tendsto (fun k => Ak (φ k)) Filter.atTop (nhds A) := by
    have hc : Continuous fun t : ℝ => A + ((t : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by fun_prop
    have := (hc.tendsto 0).comp hsφ
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
    exact this
  have hct : Continuous fun M : Matrix ι ι ℂ => Mᴴ := continuous_id.matrix_conjTranspose
  have hWlim : Filter.Tendsto (fun k => Wk (φ k)) Filter.atTop (nhds W) := hlim
  have hPlim : Filter.Tendsto (fun k => Ak (φ k) * (Wk (φ k))ᴴ) Filter.atTop (nhds (A * Wᴴ)) :=
    hAlim.mul ((hct.tendsto W).comp hWlim)
  have hP : (A * Wᴴ).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · have h1 : Filter.Tendsto (fun k => (Ak (φ k) * (Wk (φ k))ᴴ)ᴴ) Filter.atTop
          (nhds ((A * Wᴴ)ᴴ)) := (hct.tendsto _).comp hPlim
      have h2 : (fun k => (Ak (φ k) * (Wk (φ k))ᴴ)ᴴ) = fun k => Ak (φ k) * (Wk (φ k))ᴴ := by
        funext k
        rw [hAW, hRct]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 hPlim
    · intro x
      have hc : Continuous fun M : Matrix ι ι ℂ => star x ⬝ᵥ (M *ᵥ x) := by
        exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
      have h1 := (hc.tendsto _).comp hPlim
      apply ge_of_tendsto' h1
      intro k
      simp only [Function.comp]
      rw [hAW]
      exact (msqrt_psd (hsa (φ k))).dotProduct_mulVec_nonneg x
  have hWu1 : Wᴴ * W = 1 := hWmem.1
  have hWu2 : W * Wᴴ = 1 := hWmem.2
  have hPP : (A * Wᴴ) * (A * Wᴴ) = A * Aᴴ := by
    have hH : (A * Wᴴ)ᴴ = A * Wᴴ := hP.isHermitian
    calc (A * Wᴴ) * (A * Wᴴ) = (A * Wᴴ) * (A * Wᴴ)ᴴ := by rw [hH]
      _ = A * (Wᴴ * W) * Aᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hWu1, Matrix.mul_one]
  have hsq : msqrt (A * Aᴴ) = A * Wᴴ := msqrt_unique hP hPP
  have hWc' : ∀ g, f g * W = W * f g := by
    intro g
    have h1 : Filter.Tendsto (fun k => f g * Wk (φ k)) Filter.atTop (nhds (f g * W)) :=
      tendsto_const_nhds.mul hWlim
    have h2 : Filter.Tendsto (fun k => Wk (φ k) * f g) Filter.atTop (nhds (W * f g)) :=
      hWlim.mul tendsto_const_nhds
    have h3 : (fun k => f g * Wk (φ k)) = (fun k => Wk (φ k) * f g) :=
      funext fun k => hWc g (φ k)
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨W, hWu1, hWu2, hWc', ?_⟩
  rw [hsq, Matrix.mul_assoc, hWu1, Matrix.mul_one]

end L2Aux

/-- **Lemma 2** (G-invariant purification), arXiv:2609.39280v1, p. 10. For a compact group `G`,
a continuous unitary representation `U` on `H = ℂ^ι` and every `ρ ∈ S_G(H)`,
`Pur_G(ρ) = {(V̄ ⊗ 1_H)|√ρ⟩⟩ : V ∈ U_G(H)}`. -/
theorem solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : G →* UMat ι) (hU : Continuous fun g => rm U g) (ρ : Matrix ι ι ℂ)
    (hρ : ρ ∈ invStates (rm U)) :
    purG (rm U) ρ = {ψ | ∃ V ∈ UG (rm U),
      ψ = (mconj (V : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ canonPur ρ} := by
  have hf1 : ∀ g, (rm U g)ᴴ * rm U g = 1 := fun g => by
    have := Unitary.star_mul_self_of_mem (U g).2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hf2 : ∀ g, rm U g * (rm U g)ᴴ = 1 := fun g => by
    have := Unitary.mul_star_self_of_mem (U g).2
    simpa [Matrix.star_eq_conjTranspose] using this
  obtain ⟨hρd, hρinv⟩ := hρ
  have hρpsd : ρ.PosSemidef := hρd.1
  have hρsa : IsSelfAdjoint ρ := hρpsd.isHermitian
  have hρc : ∀ g, rm U g * ρ = ρ * rm U g := fun g => L2Aux.comm_of_conj (hf1 g) (hρinv g)
  have hsρc : ∀ g, rm U g * msqrt ρ = msqrt ρ * rm U g := fun g =>
    L2Aux.msqrt_comm (hf1 g) (hf2 g) hρsa (hρc g)
  ext ψ
  simp only [purG, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hpt, hinv⟩
    rw [L2Aux.ptrace1_outer] at hpt
    have hΦc : ∀ g, rm U g * L2Aux.phiM ψ = L2Aux.phiM ψ * rm U g := by
      intro g
      have := congrArg L2Aux.phiM (hinv g)
      rw [L2Aux.phiM_kron] at this
      exact L2Aux.comm_of_conj (hf1 g) this
    obtain ⟨W, hW1, hW2, hWc, hΦ⟩ := L2Aux.polar_comm (rm U) hf1 hf2 (L2Aux.phiM ψ) hΦc
    rw [hpt] at hΦ
    have hWu : Wᴴ ∈ unitary (Matrix ι ι ℂ) := by
      rw [Unitary.mem_iff]
      constructor
      · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hW2
      · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hW1
    refine ⟨⟨Wᴴ, hWu⟩, ?_, ?_⟩
    · intro X hX
      obtain ⟨g, rfl⟩ := hX
      show Wᴴ * rm U g = rm U g * Wᴴ
      exact (L2Aux.ct_comm (hf1 g) (hf2 g) (hWc g)).symm
    · apply L2Aux.phiM_inj
      show L2Aux.phiM ψ = L2Aux.phiM ((mconj Wᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ canonPur ρ)
      rw [L2Aux.phiM_kron, L2Aux.phiM_canonPur, Matrix.one_mul, Matrix.conjTranspose_conjTranspose]
      exact hΦ
  · rintro ⟨V, hV, rfl⟩
    have hV1 : (V : Matrix ι ι ℂ)ᴴ * V = 1 := by
      have := Unitary.star_mul_self_of_mem V.2
      simpa [Matrix.star_eq_conjTranspose] using this
    have hVc : ∀ g, rm U g * V = V * rm U g := fun g => (hV (rm U g) ⟨g, rfl⟩).symm
    constructor
    · rw [L2Aux.ptrace1_outer, L2Aux.phiM_kron, L2Aux.phiM_canonPur, Matrix.one_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, L2Aux.msqrt_ct]
      calc msqrt ρ * (V : Matrix ι ι ℂ)ᴴ * ((V : Matrix ι ι ℂ) * msqrt ρ)
          = msqrt ρ * ((V : Matrix ι ι ℂ)ᴴ * V) * msqrt ρ := by simp only [Matrix.mul_assoc]
        _ = ρ := by rw [hV1, Matrix.mul_one, L2Aux.msqrt_mul_self hρpsd]
    · intro g
      apply L2Aux.phiM_inj
      rw [L2Aux.phiM_kron, L2Aux.phiM_kron, L2Aux.phiM_canonPur, Matrix.one_mul]
      apply L2Aux.conj_of_comm (hf2 g)
      have hVc' := L2Aux.ct_comm (hf1 g) (hf2 g) (hVc g)
      calc rm U g * (msqrt ρ * (V : Matrix ι ι ℂ)ᴴ)
          = (rm U g * msqrt ρ) * (V : Matrix ι ι ℂ)ᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = (msqrt ρ * rm U g) * (V : Matrix ι ι ℂ)ᴴ := by rw [hsρc]
        _ = msqrt ρ * (rm U g * (V : Matrix ι ι ℂ)ᴴ) := Matrix.mul_assoc _ _ _
        _ = msqrt ρ * ((V : Matrix ι ι ℂ)ᴴ * rm U g) := by rw [hVc']
        _ = (msqrt ρ * (V : Matrix ι ι ℂ)ᴴ) * rm U g := (Matrix.mul_assoc _ _ _).symm
