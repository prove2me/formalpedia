-- Prove2me | solution 1 for WildeQIT.DiamondDist.theorem_9_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Glitzy
-- created : 2026-11-27T15:05:28.962637+00:00
-- url     : https://prove2.me/submissions/268c1225-fbf8-423b-ab87-66aacecd9a9a

import Mathlib
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Theorems.hex_b2.hex_5e.Thm_WildeQIT_DiamondDist_property_9_1_4
import Theorems.hex_f3.hex_ef.Thm_WildeQIT_DiamondDist_property_9_1_6

open Matrix
open scoped Kronecker ComplexOrder
open WildeQIT WildeQIT.DiamondDist

namespace DiamondSol

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- The trace distance between the two channel outputs on a reference `r`. -/
noncomputable def val (N M : QChannel a b) (r : Type) [Fintype r] [DecidableEq r]
    (X : Matrix (r × a) (r × a) ℂ) : ℝ :=
  traceDist (N.tensorIdApply r X) (M.tensorIdApply r X)

/-- `id ⊗ N` commutes with operations on the reference. -/
theorem tid_conj (N : QChannel a b) {r r' : Type} [Fintype r] [DecidableEq r] [Fintype r']
    [DecidableEq r'] (V : Matrix r' r ℂ) (X : Matrix (r × a) (r × a) ℂ) :
    N.tensorIdApply r' ((V ⊗ₖ (1 : Matrix a a ℂ)) * X * (V ⊗ₖ (1 : Matrix a a ℂ))ᴴ) =
      (V ⊗ₖ (1 : Matrix b b ℂ)) * N.tensorIdApply r X * (V ⊗ₖ (1 : Matrix b b ℂ))ᴴ := by
  unfold QChannel.tensorIdApply
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((1 : Matrix r' r' ℂ) ⊗ₖ N.K i) * (V ⊗ₖ (1 : Matrix a a ℂ)) =
      (V ⊗ₖ (1 : Matrix b b ℂ)) * ((1 : Matrix r r ℂ) ⊗ₖ N.K i) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  calc ((1 : Matrix r' r' ℂ) ⊗ₖ N.K i) * ((V ⊗ₖ (1 : Matrix a a ℂ)) * X *
          (V ⊗ₖ (1 : Matrix a a ℂ))ᴴ) * ((1 : Matrix r' r' ℂ) ⊗ₖ N.K i)ᴴ
      = (((1 : Matrix r' r' ℂ) ⊗ₖ N.K i) * (V ⊗ₖ (1 : Matrix a a ℂ))) * X *
          (((1 : Matrix r' r' ℂ) ⊗ₖ N.K i) * (V ⊗ₖ (1 : Matrix a a ℂ)))ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = (V ⊗ₖ (1 : Matrix b b ℂ)) * (((1 : Matrix r r ℂ) ⊗ₖ N.K i) * X *
          ((1 : Matrix r r ℂ) ⊗ₖ N.K i)ᴴ) * (V ⊗ₖ (1 : Matrix b b ℂ))ᴴ := by
        rw [h, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

theorem kron_iso {r r' c : Type} [Fintype r] [DecidableEq r] [Fintype r'] [Fintype c]
    [DecidableEq c] (V : Matrix r' r ℂ) (hV : Vᴴ * V = 1) :
    (V ⊗ₖ (1 : Matrix c c ℂ))ᴴ * (V ⊗ₖ (1 : Matrix c c ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.one_kronecker_one]

/-- Isometric invariance of the value in the reference. -/
theorem val_conj (N M : QChannel a b) {r r' : Type} [Fintype r] [DecidableEq r] [Fintype r']
    [DecidableEq r'] (V : Matrix r' r ℂ) (hV : Vᴴ * V = 1) (X : Matrix (r × a) (r × a) ℂ) :
    val N M r' ((V ⊗ₖ (1 : Matrix a a ℂ)) * X * (V ⊗ₖ (1 : Matrix a a ℂ))ᴴ) = val N M r X := by
  unfold val traceDist
  rw [tid_conj, tid_conj, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact property_9_1_4 _ _ _ (kron_iso V hV) (kron_iso V hV)

theorem pure_conj {m n : Type} [Fintype n] (U : Matrix m n ℂ) (w : n → ℂ) :
    U * vecMulVec w (star w) * Uᴴ = vecMulVec (U *ᵥ w) (star (U *ᵥ w)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem nsq_eq {n : Type} [Fintype n] (v : n → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul' (v i)]
  rfl

theorem nsq_iso {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (U : Matrix m n ℂ)
    (hU : Uᴴ * U = 1) (w : n → ℂ) :
    ∑ i, ‖(U *ᵥ w) i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [nsq_eq, nsq_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- Moving a pure state along an isometry of the reference changes neither norm nor value. -/
theorem iso_pure (N M : QChannel a b) {r r' : Type} [Fintype r] [DecidableEq r] [Fintype r']
    [DecidableEq r'] (V : Matrix r' r ℂ) (hV : Vᴴ * V = 1) (w : r × a → ℂ) :
    ∑ i, ‖((V ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ w) i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 ∧
      val N M r' (vecMulVec ((V ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ w)
        (star ((V ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ w))) = val N M r (vecMulVec w (star w)) := by
  refine ⟨nsq_iso _ (kron_iso V hV) w, ?_⟩
  rw [← pure_conj]
  exact val_conj N M V hV _

/-- The 0/1 matrix of an injection. -/
def inj {r r' : Type} [DecidableEq r'] (g : r → r') : Matrix r' r ℂ :=
  Matrix.of fun i' i => if g i = i' then 1 else 0

theorem inj_iso {r r' : Type} [Fintype r'] [DecidableEq r] [DecidableEq r'] (g : r → r')
    (hg : Function.Injective g) : (inj g)ᴴ * inj g = 1 := by
  ext i j
  simp only [Matrix.mul_apply, inj, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : i = j
  · simp [h]
  · have : g j ≠ g i := fun h' => h (hg h').symm
    simp [h, this]

section tn

variable {n : Type} [Fintype n] [DecidableEq n]

theorem tn_ge (Z : Matrix n n ℂ) (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖(Z * U).trace‖ ≤ traceNorm Z :=
  (property_9_1_6 Z).2 ⟨U, hU, rfl⟩

theorem tn_ex (Z : Matrix n n ℂ) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ, traceNorm Z = ‖(Z * U).trace‖ :=
  (property_9_1_6 Z).1

theorem tn_sum_le {ι : Type} (s : Finset ι) (c : ι → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k)
    (Y : ι → Matrix n n ℂ) :
    traceNorm (∑ k ∈ s, (c k : ℂ) • Y k) ≤ ∑ k ∈ s, c k * traceNorm (Y k) := by
  obtain ⟨U, hU, h⟩ := tn_ex (∑ k ∈ s, (c k : ℂ) • Y k)
  rw [h, Finset.sum_mul, Matrix.trace_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hc k hk)]
  exact mul_le_mul_of_nonneg_left (tn_ge _ U hU) (hc k hk)

theorem tn_le_entries (Z : Matrix n n ℂ) : traceNorm Z ≤ ∑ i, ∑ j, ‖Z i j‖ := by
  obtain ⟨U, hU, h⟩ := tn_ex Z
  rw [h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  calc ‖Z i j‖ * ‖U j i‖ ≤ ‖Z i j‖ * 1 :=
        mul_le_mul_of_nonneg_left (entry_norm_bound_of_unitary hU j i) (norm_nonneg _)
    _ = ‖Z i j‖ := mul_one _

theorem tn_sub_le (X Y : Matrix n n ℂ) : traceNorm X ≤ traceNorm Y + traceNorm (X - Y) := by
  obtain ⟨U, hU, h⟩ := tn_ex X
  rw [h]
  have e : X * U = Y * U + (X - Y) * U := by rw [← Matrix.add_mul]; simp
  rw [e, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add (tn_ge _ U hU) (tn_ge _ U hU))

theorem tn_continuous : Continuous (traceNorm : Matrix n n ℂ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro X
  have hE : Continuous fun Y : Matrix n n ℂ => ∑ i, ∑ j, ‖(Y - X) i j‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_norm.comp ((continuous_id.sub continuous_const).matrix_elem i j)
  have hE0 : (∑ i, ∑ j, ‖(X - X) i j‖) = 0 := by simp
  have hlo : Filter.Tendsto (fun Y : Matrix n n ℂ => traceNorm X - ∑ i, ∑ j, ‖(Y - X) i j‖)
      (nhds X) (nhds (traceNorm X)) := by
    have hc : Continuous fun Y : Matrix n n ℂ => traceNorm X - ∑ i, ∑ j, ‖(Y - X) i j‖ :=
      continuous_const.sub hE
    have := hc.tendsto X
    simpa [hE0] using this
  have hhi : Filter.Tendsto (fun Y : Matrix n n ℂ => traceNorm X + ∑ i, ∑ j, ‖(Y - X) i j‖)
      (nhds X) (nhds (traceNorm X)) := by
    have hc : Continuous fun Y : Matrix n n ℂ => traceNorm X + ∑ i, ∑ j, ‖(Y - X) i j‖ :=
      continuous_const.add hE
    have := hc.tendsto X
    simpa [hE0] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun Y => ?_) (fun Y => ?_)
  · have h1 := tn_sub_le X Y
    have h2 := tn_le_entries (X - Y)
    have h3 : (∑ i, ∑ j, ‖(X - Y) i j‖) = ∑ i, ∑ j, ‖(Y - X) i j‖ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]
    simp only at *
    linarith
  · have h1 := tn_sub_le Y X
    have h2 := tn_le_entries (Y - X)
    simp only at *
    linarith

end tn

/-! ### Spectral decomposition into pure states -/

theorem spectral_sum {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) :
    A = ∑ k, ((hA.eigenvalues k : ℝ) : ℂ) •
      vecMulVec (fun i => (hA.eigenvectorUnitary : Matrix n n ℂ) i k)
        (star fun i => (hA.eigenvectorUnitary : Matrix n n ℂ) i k) := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Function.comp_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.star_apply]
  ring

theorem col_unit {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (k : n) : ∑ i, ‖U i k‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [nsq_eq]
  have h := Matrix.mem_unitaryGroup_iff'.1 hU
  have h2 := congrFun (congrFun h k) k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h2
  simpa [dotProduct] using h2

omit [DecidableEq b] in
theorem tid_sum_smul (N : QChannel a b) (r : Type) [Fintype r] [DecidableEq r] {ι : Type}
    (s : Finset ι) (c : ι → ℂ) (X : ι → Matrix (r × a) (r × a) ℂ) :
    N.tensorIdApply r (∑ k ∈ s, c k • X k) = ∑ k ∈ s, c k • N.tensorIdApply r (X k) := by
  unfold QChannel.tensorIdApply
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_comm

/-- A mixed input is dominated by one of the pure states in its spectral decomposition. -/
theorem mixed_le (N M : QChannel a b) (r : Type) [Fintype r] [DecidableEq r]
    (ρ : Matrix (r × a) (r × a) ℂ) (hρ : IsDensityOperator ρ) :
    ∃ v : r × a → ℂ, ∑ i, ‖v i‖ ^ 2 = 1 ∧ val N M r ρ ≤ val N M r (vecMulVec v (star v)) := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  let u : r × a → r × a → ℂ := fun k i => (hH.eigenvectorUnitary : Matrix _ _ ℂ) i k
  let X : r × a → Matrix (r × a) (r × a) ℂ := fun k => vecMulVec (u k) (star (u k))
  have hdec : ρ = ∑ k, ((hH.eigenvalues k : ℝ) : ℂ) • X k := spectral_sum ρ hH
  have hnn : ∀ k, 0 ≤ hH.eigenvalues k := fun k => hρ.1.eigenvalues_nonneg k
  have hsum : ∑ k, hH.eigenvalues k = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    apply Complex.ofReal_injective
    push_cast
    exact h.symm
  have hunit : ∀ k, ∑ i, ‖u k i‖ ^ 2 = 1 := fun k =>
    col_unit _ hH.eigenvectorUnitary.2 k
  have hle : val N M r ρ ≤ ∑ k, hH.eigenvalues k * val N M r (X k) := by
    have e : N.tensorIdApply r ρ - M.tensorIdApply r ρ =
        ∑ k, ((hH.eigenvalues k : ℝ) : ℂ) •
          (N.tensorIdApply r (X k) - M.tensorIdApply r (X k)) := by
      conv_lhs => rw [hdec]
      rw [tid_sum_smul, tid_sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
    unfold val traceDist
    rw [e]
    exact tn_sum_le _ _ (fun k _ => hnn k) _
  have hne : (Finset.univ : Finset (r × a)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => val N M r (X k)) hne
  refine ⟨u k, hunit k, hle.trans ?_⟩
  calc ∑ j, hH.eigenvalues j * val N M r (X j)
      ≤ ∑ j, hH.eigenvalues j * val N M r (X k) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (hnn j)
    _ = val N M r (X k) := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ### Compressing the reference to the input dimension -/

theorem kron_mulVec {r r' : Type} [Fintype r] (P : Matrix r' r ℂ) (v : r × a → ℂ) (ρ : r')
    (α : a) :
    ((P ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ v) (ρ, α) = ∑ ρ', P ρ ρ' * v (ρ', α) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem compress (N M : QChannel a b) (r : Type) [Fintype r] [DecidableEq r] (v : r × a → ℂ) :
    ∃ ψ : a × a → ℂ, ∑ i, ‖ψ i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 ∧
      val N M a (vecMulVec ψ (star ψ)) = val N M r (vecMulVec v (star v)) := by
  classical
  let Ψ : Matrix r a ℂ := Matrix.of fun ρ α => v (ρ, α)
  have hH : (Ψ * Ψᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Ψ
  let U : Matrix r r ℂ := (hH.eigenvectorUnitary : Matrix r r ℂ)
  have hUmem : U ∈ Matrix.unitaryGroup r ℂ := hH.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hUmem
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hUmem
  have hdiag : Uᴴ * (Ψ * Ψᴴ) * U =
      Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using h
  let R : Matrix r a ℂ := Uᴴ * Ψ
  have hRR : R * Rᴴ = Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
    rw [← hdiag]
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hR0 : ∀ σ, hH.eigenvalues σ = 0 → ∀ α, R σ α = 0 := by
    intro σ hσ α
    have h := congrFun (congrFun hRR σ) σ
    rw [Matrix.diagonal_apply_eq, hσ] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    have h2 : ((∑ α, ‖R σ α‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_zero] at h
      rw [← h]
      push_cast
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Complex.mul_conj']
      rfl
    have h3 : ∑ α, ‖R σ α‖ ^ 2 = 0 := by exact_mod_cast h2
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun α _ => sq_nonneg ‖R σ α‖)).1 h3 α
      (Finset.mem_univ α)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4)
  let C : Matrix {i // hH.eigenvalues i ≠ 0} r ℂ := Matrix.of fun s ρ => Uᴴ s.1 ρ
  have hCC : C * Cᴴ = 1 := by
    ext s s'
    have h := congrFun (congrFun hUU s.1) s'.1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    simp only [C, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_star]
    rw [h, Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  have hP : Cᴴ * (C * Ψ) = Ψ := by
    ext ρ α
    have hfull : Ψ ρ α = ∑ σ, U ρ σ * R σ α := by
      have h : U * R = Ψ := by
        simp only [R]
        rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      rw [← h, Matrix.mul_apply]
    have hC : ∀ s : {i // hH.eigenvalues i ≠ 0},
        Cᴴ ρ s * (C * Ψ) s α = U ρ s.1 * R s.1 α := by
      intro s
      simp only [C, R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_star]
    rw [Matrix.mul_apply, hfull]
    simp only [hC]
    rw [← Finset.sum_subtype (Finset.univ.filter fun σ => hH.eigenvalues σ ≠ 0)
      (fun x => by simp) (fun σ => U ρ σ * R σ α)]
    refine Finset.sum_filter_of_ne fun σ _ hne => ?_
    intro h0
    exact hne (by rw [hR0 σ h0 α, mul_zero])
  have hcard : Fintype.card {i // hH.eigenvalues i ≠ 0} ≤ Fintype.card a := by
    rw [← hH.rank_eq_card_non_zero_eigs]
    exact (Matrix.rank_mul_le_left Ψ Ψᴴ).trans Ψ.rank_le_card_width
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let vS : {i // hH.eigenvalues i ≠ 0} × a → ℂ := (C ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ v
  have hback : (Cᴴ ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ vS = v := by
    simp only [vS]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    funext ⟨ρ, α⟩
    rw [kron_mulVec]
    have h := congrFun (congrFun hP ρ) α
    rw [← Matrix.mul_assoc, Matrix.mul_apply] at h
    exact h
  have h1 := iso_pure N M Cᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hCC) vS
  rw [hback] at h1
  have h2 := iso_pure N M (inj g) (inj_iso g g.injective) vS
  exact ⟨_, h2.1.trans h1.1.symm, h2.2.trans h1.2.symm⟩

end DiamondSol

open DiamondSol

theorem solution {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] (N M : QChannel a b) :
    IsGreatest {x : ℝ | ∃ ψ : a × a → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 ∧ x = traceDist (N.tensorIdApply a (vecMulVec ψ (star ψ))) (M.tensorIdApply a (vecMulVec ψ (star ψ)))} (diamondNorm N M) := by
  classical
  let g : (a × a → ℂ) → ℝ := fun ψ => val N M a (vecMulVec ψ (star ψ))
  have hg : Continuous g := by
    have hX : Continuous fun ψ : a × a → ℂ => vecMulVec ψ (star ψ) := by
      refine continuous_matrix fun i j => ?_
      simp only [Matrix.vecMulVec_apply, Pi.star_apply]
      exact (continuous_apply i).mul (continuous_star.comp (continuous_apply j))
    have htid : ∀ L : QChannel a b,
        Continuous fun X : Matrix (a × a) (a × a) ℂ => L.tensorIdApply a X := by
      intro L
      unfold QChannel.tensorIdApply
      exact continuous_finsetSum _ fun i _ =>
        (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact tn_continuous.comp (((htid N).sub (htid M)).comp hX)
  let K : Set (a × a → ℂ) := {ψ | ∑ i, ‖ψ i‖ ^ 2 = 1}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_eq (continuous_finsetSum _ fun i _ =>
        (continuous_norm.comp (continuous_apply i)).pow 2) continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun ψ hψ => ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h1 : ‖ψ i‖ ^ 2 ≤ ∑ i, ‖ψ i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖ψ i‖ ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      have h2 : ∑ i, ‖ψ i‖ ^ 2 = 1 := hψ
      nlinarith [norm_nonneg (ψ i)]
  have hKne : K.Nonempty := by
    obtain ⟨i0⟩ := ‹Nonempty a›
    refine ⟨Pi.single (i0, i0) 1, ?_⟩
    show ∑ i, ‖(Pi.single (i0, i0) (1 : ℂ) : a × a → ℂ) i‖ ^ 2 = 1
    simp [Pi.single_apply, apply_ite]
  obtain ⟨ψs, hψs, hmax⟩ := hKc.exists_isMaxOn hKne hg.continuousOn
  have hT_le : ∀ x ∈ {x : ℝ | ∃ (n : ℕ) (ρ : Matrix (Fin n × a) (Fin n × a) ℂ),
      IsDensityOperator ρ ∧
        x = traceDist (N.tensorIdApply (Fin n) ρ) (M.tensorIdApply (Fin n) ρ)}, x ≤ g ψs := by
    rintro x ⟨n, ρ, hρ, rfl⟩
    obtain ⟨v, hv, h1⟩ := mixed_le N M (Fin n) ρ hρ
    obtain ⟨ψ, hψ, h2⟩ := compress N M (Fin n) v
    have h3 : g ψ ≤ g ψs := hmax (show ψ ∈ K from hψ.trans hv)
    exact h1.trans (h2 ▸ h3)
  have hD_mem : g ψs ∈ {x : ℝ | ∃ (n : ℕ) (ρ : Matrix (Fin n × a) (Fin n × a) ℂ),
      IsDensityOperator ρ ∧
        x = traceDist (N.tensorIdApply (Fin n) ρ) (M.tensorIdApply (Fin n) ρ)} := by
    let e := Fintype.equivFin a
    have h := iso_pure N M (inj e) (inj_iso e e.injective) ψs
    refine ⟨Fintype.card a, _, ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩, h.2.symm⟩
    rw [Matrix.trace_vecMulVec, dotProduct_comm, ← nsq_eq, h.1]
    have : ∑ i, ‖ψs i‖ ^ 2 = 1 := hψs
    rw [this]
    simp
  have hdn : diamondNorm N M = g ψs :=
    le_antisymm (csSup_le ⟨_, hD_mem⟩ hT_le) (le_csSup ⟨_, hT_le⟩ hD_mem)
  refine ⟨⟨ψs, hψs, hdn⟩, ?_⟩
  rintro x ⟨ψ, hψ, rfl⟩
  rw [hdn]
  exact hmax (show ψ ∈ K from hψ)
