-- Prove2me | solution 1 for PrivCapNonAdd.king_phase_damping_entropy
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T19:40:59.36271+00:00
-- url     : https://prove2.me/submissions/e7182fad-71f2-48a9-be9e-a15c8ec0b9ae

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Theorems.hex_df.hex_90.Thm_PrivCapNonAdd_log_lieb_thirring

open Matrix
open scoped ComplexOrder

open PrivCapNonAdd

/-!
# Proof of `PrivCapNonAdd.king_phase_damping_entropy`

King (2003), arXiv:quant-ph/0204172, Lemma 3 (entropy version): derived directly from the
logarithmic Lieb–Thirring inequality `PrivCapNonAdd.log_lieb_thirring`.
-/

private lemma posSemidef_mul_conjTranspose_self {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) : (A * Aᴴ).PosSemidef := by
  simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same A

private lemma kron_conjTranspose {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [kron, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private lemma unitary_mul_conjTranspose {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conjTranspose_mul {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma posSemidef_add_posDef {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  refine ⟨hA.isHermitian.add hB.isHermitian, @fun x hx => ?_⟩
  have h1 := hA.2 x
  have h2 := hB.2 hx
  have heq : (x.sum fun i xi => x.sum fun j xj => star xi * (A + B) i j * xj) =
      (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) +
      (x.sum fun i xi => x.sum fun j xj => star xi * B i j * xj) := by
    simp only [Finsupp.sum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [heq]
  exact add_pos_of_nonneg_of_pos h1 h2

private lemma herm_spectral {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    using hA.spectral_theorem

private lemma inner_eigenvector_eq_zero {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {v : EuclideanSpace ℂ α} {μ : ℝ}
    (hv : A *ᵥ v.ofLp = (μ : ℂ) • v.ofLp) {k : α} (hk : hA.eigenvalues k ≠ μ) :
    hA.eigenvectorBasis.repr v k = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  have hL : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      (μ : ℂ) * inner ℂ (hA.eigenvectorBasis k) v := by
    rw [hv]; exact inner_smul_right _ _ _
  have hself : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      inner ℂ (WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis k).ofLp)) v := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change (A *ᵥ v.ofLp) ⬝ᵥ star (hA.eigenvectorBasis k).ofLp =
      v.ofLp ⬝ᵥ star (A *ᵥ (hA.eigenvectorBasis k).ofLp)
    have hstar : star (A *ᵥ (hA.eigenvectorBasis k).ofLp) =
        star (hA.eigenvectorBasis k).ofLp ᵥ* A := by
      ext x
      simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hhy := congr_fun (congr_fun hA.eq y) x
      simp only [Matrix.conjTranspose_apply] at hhy
      rw [hhy, mul_comm]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hstar, dotProduct_comm]
  have hR : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      (hA.eigenvalues k : ℂ) * inner ℂ (hA.eigenvectorBasis k) v := by
    rw [hself]
    have heq : WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis k).ofLp) =
        (hA.eigenvalues k : ℂ) • hA.eigenvectorBasis k := by
      ext x; simpa [RCLike.ofReal_eq_complex_ofReal] using congr_fun (hA.mulVec_eigenvectorBasis k) x
    rw [heq, inner_smul_left]; simp
  have hsub : inner ℂ (hA.eigenvectorBasis k) v * ((hA.eigenvalues k : ℂ) - (μ : ℂ)) = 0 := by
    linear_combination hR.symm.trans hL
  exact (mul_eq_zero.mp hsub).resolve_right fun hc => hk (Complex.ofReal_injective (sub_eq_zero.mp hc))

private lemma cfc_mulVec_of_eig {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {v : α → ℂ} {μ : ℝ}
    (hv : A *ᵥ v = (μ : ℂ) • v) :
    cfc f A *ᵥ v = (f μ : ℂ) • v := by
  let w : EuclideanSpace ℂ α := WithLp.toLp 2 v
  have hcfc_eb : ∀ k, cfc f A *ᵥ (hA.eigenvectorBasis k).ofLp =
      (f (hA.eigenvalues k) : ℂ) • (hA.eigenvectorBasis k).ofLp := fun k => by
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec]
    have hu : (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ *ᵥ (hA.eigenvectorBasis k).ofLp = Pi.single k 1 := by
      ext r
      have := congr_fun (congr_fun (unitary_conjTranspose_mul hA.eigenvectorUnitary.2) r) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using this
    rw [hu]
    ext r
    simp only [Matrix.mulVec, dotProduct, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    rw [mul_comm]; rfl
  have hw : w.ofLp = ∑ k, hA.eigenvectorBasis.repr w k • (hA.eigenvectorBasis k).ofLp := by
    ext x; simpa using congr_fun (congr_arg WithLp.ofLp (hA.eigenvectorBasis.sum_repr w).symm) x
  calc cfc f A *ᵥ v = cfc f A *ᵥ w.ofLp := rfl
    _ = ∑ k, hA.eigenvectorBasis.repr w k • (cfc f A *ᵥ (hA.eigenvectorBasis k).ofLp) := by
        rw [hw, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun k _ => Matrix.mulVec_smul _ _ _
    _ = ∑ k, hA.eigenvectorBasis.repr w k • ((f μ : ℂ) • (hA.eigenvectorBasis k).ofLp) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : hA.eigenvalues k = μ
        · rw [hcfc_eb k, hk]
        · rw [inner_eigenvector_eq_zero hA hv hk, zero_smul, zero_smul]
    _ = (f μ : ℂ) • w.ofLp := by
        rw [hw, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    _ = (f μ : ℂ) • v := rfl

private lemma cfc_conj_diag {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) (d : α → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by
  let A : Matrix α α ℂ := U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ
  have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, Matrix.conjTranspose_apply]
  have hcol : ∀ j, cfc f A *ᵥ (fun i => U i j) = (f (d j) : ℂ) • (fun i => U i j) := fun j => by
    refine cfc_mulVec_of_eig hA f ?_
    simp only [A, ← Matrix.mulVec_mulVec]
    have hu : Uᴴ *ᵥ (fun i => U i j) = Pi.single j 1 := by
      ext r
      have := congr_fun (congr_fun hUhU r) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using this
    rw [hu]
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    exact mul_comm _ _
  have heqU : cfc f A * U = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
    ext i j
    have h1 := congr_fun (hcol j) i
    have h2 : (U * Matrix.diagonal (fun k => (f (d k) : ℂ))) i j = (f (d j) : ℂ) * U i j := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]; · simp [mul_comm]
      · intro k _ hk; simp [hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h2]; exact h1
  calc cfc f A = cfc f A * U * Uᴴ := by rw [Matrix.mul_assoc, hUUh, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by rw [heqU]

private lemma entropy_hermitian_eq_shannon {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.IsHermitian) :
    entropy X = shannon hX.eigenvalues := by
  unfold entropy shannon
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose,
    unitary_conjTranspose_mul hX.eigenvectorUnitary.2, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma card_eigenvalues_mul_conjTranspose {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) (μ : ℝ) (hμ : μ ≠ 0) :
    (Finset.univ.filter fun i => (posSemidef_mul_conjTranspose_self A).isHermitian.eigenvalues i = μ).card =
    (Finset.univ.filter fun j => (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues j = μ).card := by
  have le_card : ∀ {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
      (M : Matrix γ δ ℂ),
      (Finset.univ.filter fun i => (posSemidef_mul_conjTranspose_self M).isHermitian.eigenvalues i = μ).card ≤
      (Finset.univ.filter fun j => (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues j = μ).card := by
    intro γ δ _ _ _ _ M
    let h1 := (posSemidef_mul_conjTranspose_self M).isHermitian
    let h2 := (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian
    let S1 := Finset.univ.filter fun i => h1.eigenvalues i = μ
    let S2 := Finset.univ.filter fun j => h2.eigenvalues j = μ
    let V1 : Submodule ℂ (EuclideanSpace ℂ γ) := Submodule.span ℂ (Set.range fun i : S1 => h1.eigenvectorBasis i.1)
    let V2 : Submodule ℂ (EuclideanSpace ℂ δ) := Submodule.span ℂ (Set.range fun j : S2 => h2.eigenvectorBasis j.1)
    have hli1 : LinearIndependent ℂ (fun i : S1 => h1.eigenvectorBasis i.1) :=
      h1.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hli2 : LinearIndependent ℂ (fun j : S2 => h2.eigenvectorBasis j.1) :=
      h2.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hdim1 : Module.finrank ℂ V1 = S1.card := by rw [finrank_span_eq_card hli1, Fintype.card_coe]
    have hdim2 : Module.finrank ℂ V2 = S2.card := by rw [finrank_span_eq_card hli2, Fintype.card_coe]
    let f : EuclideanSpace ℂ γ →ₗ[ℂ] EuclideanSpace ℂ δ :=
      { toFun := fun v => WithLp.toLp 2 (Mᴴ *ᵥ v.ofLp)
        map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
    let g : EuclideanSpace ℂ δ →ₗ[ℂ] EuclideanSpace ℂ γ :=
      { toFun := fun w => WithLp.toLp 2 (M *ᵥ w.ofLp)
        map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
    have hfg : ∀ v ∈ V1, g (f v) = (μ : ℂ) • v := fun v hv => by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy, smul_add])
        (fun c x _ hx => by rw [map_smul, map_smul, hx, smul_comm]) hv
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      ext x
      change (M *ᵥ (Mᴴ *ᵥ (h1.eigenvectorBasis i).ofLp)) x = (μ : ℂ) * (h1.eigenvectorBasis i).ofLp x
      rw [Matrix.mulVec_mulVec]
      simpa [(Finset.mem_filter.mp hi).2, RCLike.ofReal_eq_complex_ofReal] using congr_fun (h1.mulVec_eigenvectorBasis i) x
    have hmaps : ∀ v ∈ V1, f v ∈ V2 := fun v hv => by
      have h1' : (M * Mᴴ) *ᵥ v.ofLp = (μ : ℂ) • v.ofLp := by
        ext x; simpa [f, g, Matrix.mulVec_mulVec] using congr_fun (congr_arg WithLp.ofLp (hfg v hv)) x
      have hfv_eig : (Mᴴ * M) *ᵥ (f v).ofLp = (μ : ℂ) • (f v).ofLp := by
        change (Mᴴ * M) *ᵥ (Mᴴ *ᵥ v.ofLp) = (μ : ℂ) • (Mᴴ *ᵥ v.ofLp)
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h1', Matrix.mulVec_smul]
      rw [← h2.eigenvectorBasis.sum_repr (f v)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j ∈ S2
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · rw [inner_eigenvector_eq_zero h2 hfv_eig (by simpa [S2] using hj), zero_smul]
        exact Submodule.zero_mem _
    have hinj : Function.Injective (f.restrict hmaps) := fun x y hxy => by
      have hfx : f x.1 = f y.1 := congr_arg Subtype.val hxy
      have h0 : g (f (x.1 - y.1)) = 0 := by rw [map_sub, hfx, sub_self, map_zero]
      rw [hfg (x.1 - y.1) (Submodule.sub_mem _ x.2 y.2)] at h0
      exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hμ)))
    rw [← hdim1, ← hdim2]; exact LinearMap.finrank_le_finrank_of_injective hinj
  exact le_antisymm (le_card A) (by simpa [Matrix.conjTranspose_conjTranspose] using le_card Aᴴ)

private lemma entropy_mul_conjTranspose {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) :
    entropy (A * Aᴴ) = entropy (Aᴴ * A) := by
  let h1 := (posSemidef_mul_conjTranspose_self A).isHermitian
  let h2 := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  rw [entropy_hermitian_eq_shannon h1, entropy_hermitian_eq_shannon h2]
  unfold shannon; congr 1
  let S : Finset ℝ := (Finset.univ.image h1.eigenvalues) ∪ (Finset.univ.image h2.eigenvalues)
  have hfib : ∀ {γ : Type} [Fintype γ] (f : γ → ℝ) (hmap : ∀ i ∈ Finset.univ, f i ∈ S),
      ∑ i : γ, Real.negMulLog (f i) =
      ∑ μ ∈ S, ((Finset.univ.filter fun i => f i = μ).card : ℝ) * Real.negMulLog μ := by
    intro γ _ f hmap
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun μ _ => ?_
    calc ∑ i ∈ Finset.univ.filter (fun i => f i = μ), Real.negMulLog (f i)
        = ∑ _i ∈ Finset.univ.filter (fun i => f i = μ), Real.negMulLog μ :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp
  rw [hfib h1.eigenvalues (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    hfib h2.eigenvalues (fun j _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [card_eigenvalues_mul_conjTranspose A μ hμ]

private lemma cfc_sqrt_isHermitian {α : Type} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ) :
    (cfc Real.sqrt ρ)ᴴ = cfc Real.sqrt ρ := by
  by_cases hH : ρ.IsHermitian
  · conv_lhs => rw [herm_spectral hH, cfc_conj_diag _ hH.eigenvectorUnitary.2]
    conv_rhs => rw [herm_spectral hH, cfc_conj_diag _ hH.eigenvectorUnitary.2]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, Matrix.conjTranspose_apply]
  · have hns : ¬ IsSelfAdjoint ρ := hH
    rw [cfc_apply_of_not_predicate ρ hns]; simp

private lemma cfc_sqrt_mul_self {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    cfc Real.sqrt ρ * cfc Real.sqrt ρ = ρ := by
  have hH := hρ.isHermitian
  have hUhU : (hH.eigenvectorUnitary : Matrix α α ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
    unitary_conjTranspose_mul hH.eigenvectorUnitary.2
  conv_lhs => rw [herm_spectral hH, cfc_conj_diag _ hH.eigenvectorUnitary.2]
  conv_rhs => rw [herm_spectral hH]
  calc _ = (hH.eigenvectorUnitary : Matrix α α ℂ) *
          (Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ))) *
          (hH.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc _ (hH.eigenvectorUnitary : Matrix α α ℂ), hUhU, Matrix.one_mul]
    _ = _ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j; by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq]; norm_cast; exact Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)
        · simp [h]

theorem solution {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {d : ℕ} (hd : 2 ≤ d) {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (Fin d × α) (Fin d × α) ℂ} (hρ : IsDensity ρ) :
    (Real.negMulLog (1 - q + q / d) + ((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / d)) / Real.log 2 -
      Real.logb 2 d + ∑ i : Fin d, entropy (fun x y : α => ρ (i, x) (i, y)) ≤
    entropy (fun p q' : Fin d × α => (if p.1 = q'.1 then (1 : ℂ) else ((1 - q : ℝ) : ℂ)) * ρ p q') := by
  let Φρ : Matrix (Fin d × α) (Fin d × α) ℂ :=
    fun p q' => (if p.1 = q'.1 then (1 : ℂ) else ((1 - q : ℝ) : ℂ)) * ρ p q'
  let ρ2 : Fin d → Matrix α α ℂ := fun i x y => ρ (i, x) (i, y)
  let h1q : ℝ := (Real.negMulLog (1 - q + q / d) + ((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / d)) / Real.log 2
  change h1q - Real.logb 2 d + ∑ i : Fin d, entropy (ρ2 i) ≤ entropy Φρ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let S : Matrix (Fin d × α) (Fin d × α) ℂ := cfc Real.sqrt ρ
  have hSH : Sᴴ = S := cfc_sqrt_isHermitian ρ
  have hSS : S * S = ρ := cfc_sqrt_mul_self hρ.1
  let V : Fin d → Matrix (Fin d × α) α ℂ := fun i r y => S r (i, y)
  have hVV : ∀ i j, (V i)ᴴ * V j = fun x y => ρ (i, x) (j, y) := fun i j => by
    ext x y
    rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]
    simp only [V]
    have h1 := congr_fun (congr_fun hSS (i, x)) (j, y); rw [Matrix.mul_apply] at h1
    refine (Finset.sum_congr rfl fun r _ => ?_).trans h1
    have hSr := congr_fun (congr_fun hSH (i, x)) r; rw [Matrix.conjTranspose_apply] at hSr; rw [hSr]
  let A : Matrix (Fin d × (Fin d × α)) (Fin d × (Fin d × α)) ℂ :=
    fun p p' => if p.1 = p'.1 then (V p.1 * (V p.1)ᴴ) p.2 p'.2 else 0
  let B0 : Matrix (Fin d) (Fin d) ℂ := fun i j => if i = j then (1 : ℂ) else ((1 - q : ℝ) : ℂ)
  let B : Matrix (Fin d × (Fin d × α)) (Fin d × (Fin d × α)) ℂ := kron B0 1
  let θ : Fin d → ℂ := fun _ => ((Real.sqrt d : ℝ) : ℂ)⁻¹
  have hsqd : (((Real.sqrt d : ℝ) : ℂ)⁻¹) * star (((Real.sqrt d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    have : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg d)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]; rw [← mul_inv, this]
  have hθ_norm : ∑ i : Fin d, ‖θ i‖ ^ 2 = 1 := by
    simp only [θ, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg d), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hd_pos.ne'
  have hB0_eq : B0 = (((d : ℝ) * (1 - q) : ℝ) : ℂ) • vecMulVec θ (star θ) + ((q : ℝ) : ℂ) • 1 := by
    ext i j
    simp only [B0, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply, Pi.star_apply, θ, smul_eq_mul]
    rw [show (((d : ℝ) * (1 - q) : ℝ) : ℂ) * (((Real.sqrt d : ℝ) : ℂ)⁻¹ * star ((Real.sqrt d : ℝ) : ℂ)⁻¹) =
      ((1 - q : ℝ) : ℂ) by rw [hsqd, Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp [hd0]]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, mul_one]; push_cast; ring
    · simp [h]
  have hB0_pd : B0.PosDef := by
    rw [hB0_eq]
    exact posSemidef_add_posDef
      ((Matrix.posSemidef_vecMulVec_self_star θ).smul (a := (((d : ℝ) * (1 - q) : ℝ) : ℂ))
        (by exact_mod_cast mul_nonneg hd_pos.le (by linarith)))
      ((Matrix.PosDef.one (n := Fin d) (R := ℂ)).smul (by exact_mod_cast hq0))
  have hB_pd : B.PosDef := by simpa [B, kron] using hB0_pd.kronecker (Matrix.PosDef.one (n := Fin d × α) (R := ℂ))
  let L : Matrix (Fin d × (Fin d × α)) (Fin d × α) ℂ := fun p q' => if p.1 = q'.1 then V p.1 p.2 q'.2 else 0
  have hLLh : L * Lᴴ = A := by
    ext ⟨i, r⟩ ⟨j, r'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.conjTranspose_apply]
    simp only [L, A]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [Finset.sum_eq_single i]
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      · intro k _ hk; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hik : i = k; · subst hik; simp [Ne.symm hij]
      · simp [hik]
  have hA_psd : A.PosSemidef := by rw [← hLLh]; exact posSemidef_mul_conjTranspose_self L
  have hΦ_eq : Φρ = Lᴴ * B * L := by
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [Φρ, L, B, kron, Matrix.kroneckerMap_apply, Matrix.one_apply]
    symm
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hinner : ∀ r : Fin d × α, ∑ p : Fin d × (Fin d × α),
          star (if p.1 = i then V p.1 p.2 x else 0) * (B0 p.1 j * if p.2 = r then 1 else 0) = star (V i r x) * B0 i j := fun r => by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single r]; · simp
          · intro r' _ hr'; simp [hr']
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · intro k _ hk; exact Finset.sum_eq_zero fun r' _ => by simp [hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner]
      have hsum : ∑ r : Fin d × α, star (V i r x) * B0 i j * V j r y = B0 i j * ((V i)ᴴ * V j) x y := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [Matrix.conjTranspose_apply]; ring
      rw [hsum, hVV i j]
    · intro k _ hk; exact Finset.sum_eq_zero fun r _ => by simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  let SB := cfc Real.sqrt B; let SA := cfc Real.sqrt A
  have hSBh : SBᴴ = SB := cfc_sqrt_isHermitian B
  have hSB2 : SB * SB = B := cfc_sqrt_mul_self hB_pd.posSemidef
  have hSAh : SAᴴ = SA := cfc_sqrt_isHermitian A
  have hSA2 : SA * SA = A := cfc_sqrt_mul_self hA_psd
  have hEnt_eq : entropy Φρ = entropy (SA * B * SA) := by
    have h1 : Φρ = (SB * L)ᴴ * (SB * L) := by
      rw [hΦ_eq, Matrix.conjTranspose_mul, hSBh]
      calc Lᴴ * B * L = Lᴴ * (SB * SB) * L := by rw [hSB2]
        _ = Lᴴ * SB * (SB * L) := by simp only [Matrix.mul_assoc]
    have h2 : (SB * L) * (SB * L)ᴴ = (SB * SA) * (SB * SA)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSBh, hSAh]
      calc SB * L * (Lᴴ * SB) = SB * (L * Lᴴ) * SB := by simp only [Matrix.mul_assoc]
        _ = SB * (SA * SA) * SB := by rw [hLLh, hSA2]
        _ = SB * SA * (SA * SB) := by simp only [Matrix.mul_assoc]
    have h3 : (SB * SA)ᴴ * (SB * SA) = SA * B * SA := by
      rw [Matrix.conjTranspose_mul, hSBh, hSAh]
      calc SA * SB * (SB * SA) = SA * (SB * SB) * SA := by simp only [Matrix.mul_assoc]
        _ = SA * B * SA := by rw [hSB2]
    rw [h1, ← entropy_mul_conjTranspose, h2, entropy_mul_conjTranspose, h3]
  have hX_psd : (SA * B * SA).PosSemidef := by
    have h1 := hB_pd.posSemidef.mul_mul_conjTranspose_same SA; rwa [hSAh] at h1
  have hLT := PrivCapNonAdd.log_lieb_thirring hA_psd hB_pd hX_psd
  -- Term 1: Tr((A log A) B) = - log 2 * ∑ i, entropy (ρ2 i)
  have hTerm1 : (Matrix.trace (cfc (fun x : ℝ => x * Real.log x) A * B)).re =
      -(Real.log 2 * ∑ i : Fin d, entropy (ρ2 i)) := by
    have hAi : ∀ k : Fin d, (V k * (V k)ᴴ).IsHermitian := fun k => (posSemidef_mul_conjTranspose_self (V k)).isHermitian
    let UA : Matrix (Fin d × (Fin d × α)) (Fin d × (Fin d × α)) ℂ :=
      fun p q' => if p.1 = q'.1 then ((hAi p.1).eigenvectorUnitary : Matrix _ _ ℂ) p.2 q'.2 else 0
    have hUA_mem : UA ∈ Matrix.unitaryGroup (Fin d × (Fin d × α)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext ⟨k1, x1⟩ ⟨k2, x2⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.conjTranspose_apply]
      simp only [UA, Matrix.one_apply, Prod.mk.injEq]
      by_cases hk : k1 = k2
      · subst hk; simp only [true_and]; rw [Finset.sum_eq_single k1]
        · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
            congr_fun (congr_fun (unitary_mul_conjTranspose (hAi k1).eigenvectorUnitary.2) x1) x2
        · intro k _ hk; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hk]
        · intro hk; exact absurd (Finset.mem_univ k1) hk
      · simp only [hk, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hk1 : k1 = k; · subst hk1; simp [Ne.symm hk]
        · simp [hk1]
    have hA_eq : A = UA * Matrix.diagonal (fun p => ((hAi p.1).eigenvalues p.2 : ℂ)) * UAᴴ := by
      ext ⟨k1, x1⟩ ⟨k2, x2⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.conjTranspose_apply]
      simp only [A]
      by_cases hk : k1 = k2
      · subst hk; simp only [↓reduceIte]
        conv_lhs => rw [herm_spectral (hAi k1)]
        rw [Matrix.mul_apply, Finset.sum_eq_single k1]
        · refine Finset.sum_congr rfl fun c _ => ?_
          have hright : ((hAi k1).eigenvectorUnitary : Matrix _ _ ℂ)ᴴ c x2 = star (UA (k1, x2) (k1, c)) := by
            simp [Matrix.conjTranspose_apply, UA]
          rw [hright]; congr 1
          rw [Matrix.mul_apply]
          conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
          symm
          rw [Finset.sum_eq_single k1]
          · exact Finset.sum_congr rfl fun e _ => by simp [UA, Matrix.diagonal_apply]
          · intro k _ hk; exact Finset.sum_eq_zero fun e _ => by simp [UA, Ne.symm hk]
          · intro hk; exact absurd (Finset.mem_univ k1) hk
        · intro k _ hk; exact Finset.sum_eq_zero fun c _ => by simp [UA, Ne.symm hk]
        · intro hk; exact absurd (Finset.mem_univ k1) hk
      · simp only [hk, ↓reduceIte]; symm
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
        by_cases hk2 : k2 = k
        · subst hk2
          have h0 : (UA * Matrix.diagonal (fun p : Fin d × (Fin d × α) => ((hAi p.1).eigenvalues p.2 : ℂ))) (k1, x1) (k2, c) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun e _ => ?_
            by_cases hk' : k1 = k'; · subst hk'; simp [UA, hk]
            · simp [UA, hk']
          rw [h0, zero_mul]
        · simp [UA, hk2]
    let f : ℝ → ℝ := fun x => x * Real.log x
    have hA_cfc : cfc f A = UA * Matrix.diagonal (fun p => (f ((hAi p.1).eigenvalues p.2) : ℂ)) * UAᴴ := by
      rw [hA_eq, cfc_conj_diag UA hUA_mem]
    have hA_cfc_blk : ∀ i j r r', cfc f A (i, r) (j, r') =
        if i = j then cfc f (V i * (V i)ᴴ) r r' else 0 := fun i j r r' => by
      rw [hA_cfc, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.conjTranspose_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hVi_cfc : cfc f (V i * (V i)ᴴ) = ((hAi i).eigenvectorUnitary : Matrix _ _ ℂ) *
            Matrix.diagonal (fun c => (f ((hAi i).eigenvalues c) : ℂ)) *
            ((hAi i).eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
          conv_lhs => rw [herm_spectral (hAi i)]
          exact cfc_conj_diag _ (hAi i).eigenvectorUnitary.2 _ _
        rw [hVi_cfc, Matrix.mul_apply, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun c _ => ?_
          have hright : ((hAi i).eigenvectorUnitary : Matrix _ _ ℂ)ᴴ c r' = star (UA (i, r') (i, c)) := by
            simp [Matrix.conjTranspose_apply, UA]
          rw [hright]; congr 1
          rw [Matrix.mul_apply]
          conv_lhs => rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i]
          · exact Finset.sum_congr rfl fun e _ => by simp [UA, Matrix.diagonal_apply]
          · intro k _ hk; exact Finset.sum_eq_zero fun e _ => by simp [UA, Ne.symm hk]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k _ hk; exact Finset.sum_eq_zero fun c _ => by simp [UA, Ne.symm hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
        by_cases hjk : j = k
        · subst hjk
          have h0 : (UA * Matrix.diagonal (fun p : Fin d × (Fin d × α) => (f ((hAi p.1).eigenvalues p.2) : ℂ))) (i, r) (j, c) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun e _ => ?_
            by_cases hik' : i = k'; · subst hik'; simp [UA, hij]
            · simp [UA, hik']
          rw [h0, zero_mul]
        · simp [UA, hjk]
    have htr_eq : Matrix.trace (cfc f A * B) = ∑ i : Fin d, Matrix.trace (cfc f (V i * (V i)ᴴ)) := by
      simp only [Matrix.trace, Matrix.diag]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [B, kron, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single r]; · simp [B0, hA_cfc_blk i i r r]
        · intro r' _ hr'; simp [hr']
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro j _ hj; exact Finset.sum_eq_zero fun r' _ => by rw [hA_cfc_blk i j r r', if_neg (Ne.symm hj), zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [htr_eq, Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hVi_ent : entropy (V i * (V i)ᴴ) = entropy (ρ2 i) := by rw [entropy_mul_conjTranspose, hVV i i]
    rw [← hVi_ent, entropy_hermitian_eq_shannon (hAi i)]
    unfold shannon Real.negMulLog
    conv_lhs => rw [herm_spectral (hAi i), cfc_conj_diag _ (hAi i).eigenvectorUnitary.2]
    rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul (hAi i).eigenvectorUnitary.2, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte, f, Complex.re_sum, Complex.ofReal_re]
    have hneg : ∑ x, -(hAi i).eigenvalues x * Real.log ((hAi i).eigenvalues x) =
        -(∑ x, (hAi i).eigenvalues x * Real.log ((hAi i).eigenvalues x)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hneg]; field_simp [hlog2.ne']
  -- Term 2: Tr(A * B * cfc Real.log B) = log 2 * (log₂ d - h1q)
  have hTerm2 : (Matrix.trace (A * B * cfc Real.log B)).re = Real.log 2 * (Real.logb 2 d - h1q) := by
    let μp : ℝ := (d : ℝ) * (1 - q) + q; let μm : ℝ := q
    let Pθ : Matrix (Fin d) (Fin d) ℂ := vecMulVec θ (star θ)
    have hPθ2 : Pθ * Pθ = Pθ := by
      ext i j; simp only [Pθ, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
      have h1 : ∑ k, (θ i * star (θ k)) * (θ k * star (θ j)) = (∑ k, star (θ k) * θ k) * (θ i * star (θ j)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      have hnorm : ∑ k, star (θ k) * θ k = 1 := by
        have : ∀ k, star (θ k) * θ k = ((‖θ k‖ ^ 2 : ℝ) : ℂ) := fun k => by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
        simp_rw [this, ← Complex.ofReal_sum, hθ_norm, Complex.ofReal_one]
      rw [h1, hnorm, one_mul]
    have hB0_log : B0 * cfc Real.log B0 =
        (((μp * Real.log μp - μm * Real.log μm : ℝ) : ℂ)) • Pθ + ((μm * Real.log μm : ℝ) : ℂ) • 1 := by
      have hB0_poly : (B0 - (μm : ℂ) • 1) * (B0 - (μp : ℂ) • 1) = 0 := by
        have h1 : B0 - (μm : ℂ) • 1 = (((d : ℝ) * (1 - q) : ℝ) : ℂ) • Pθ := by rw [hB0_eq]; simp [μm, Pθ]
        have h2 : B0 - (μp : ℂ) • 1 = (((d : ℝ) * (1 - q) : ℝ) : ℂ) • (Pθ - 1) := by
          rw [hB0_eq]; ext i j; simp only [μp, Pθ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring
        rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hPθ2, sub_self, smul_zero, smul_zero]
      have heig_dich : ∀ k : Fin d, hB0_pd.isHermitian.eigenvalues k = μm ∨ hB0_pd.isHermitian.eigenvalues k = μp := fun k => by
        have hev : B0 *ᵥ (hB0_pd.isHermitian.eigenvectorBasis k).ofLp =
            (hB0_pd.isHermitian.eigenvalues k : ℂ) • (hB0_pd.isHermitian.eigenvectorBasis k).ofLp := by
          simpa [RCLike.ofReal_eq_complex_ofReal] using hB0_pd.isHermitian.mulVec_eigenvectorBasis k
        have h0 : ((B0 - (μm : ℂ) • 1) * (B0 - (μp : ℂ) • 1)) *ᵥ (hB0_pd.isHermitian.eigenvectorBasis k).ofLp = 0 := by
          rw [hB0_poly, Matrix.zero_mulVec]
        have hstep : ∀ c : ℂ, (B0 - c • 1) *ᵥ (hB0_pd.isHermitian.eigenvectorBasis k).ofLp =
            ((hB0_pd.isHermitian.eigenvalues k : ℂ) - c) • (hB0_pd.isHermitian.eigenvectorBasis k).ofLp := fun c => by
          rw [Matrix.sub_mulVec, hev, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
        rw [← Matrix.mulVec_mulVec, hstep, Matrix.mulVec_smul, hstep, smul_smul] at h0
        have hne : (hB0_pd.isHermitian.eigenvectorBasis k).ofLp ≠ 0 := fun hz => by
          have hn := hB0_pd.isHermitian.eigenvectorBasis.orthonormal.1 k
          have : hB0_pd.isHermitian.eigenvectorBasis k = 0 := by ext x; exact congr_fun hz x
          rw [this, norm_zero] at hn; exact zero_ne_one hn
        rcases mul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne) with h1 | h2
        · right; exact Complex.ofReal_injective (sub_eq_zero.mp h1)
        · left; exact Complex.ofReal_injective (sub_eq_zero.mp h2)
      let a : ℝ := (μp * Real.log μp - μm * Real.log μm) / (μp - μm)
      let b : ℝ := μm * Real.log μm - a * μm
      have hdiff_ne : μp - μm ≠ 0 := by simp only [μp, μm]; nlinarith
      have hlin : ∀ k : Fin d, hB0_pd.isHermitian.eigenvalues k * Real.log (hB0_pd.isHermitian.eigenvalues k) =
          a * hB0_pd.isHermitian.eigenvalues k + b := fun k => by
        rcases heig_dich k with h | h <;> rw [h]
        · simp only [b]; ring
        · simp only [a, b]; field_simp [hdiff_ne]; ring
      have hLHS_diag : B0 * cfc Real.log B0 = (a : ℂ) • B0 + (b : ℂ) • 1 := by
        let UB : Matrix (Fin d) (Fin d) ℂ := hB0_pd.isHermitian.eigenvectorUnitary
        have hlogB0 : cfc Real.log B0 =
            UB * Matrix.diagonal (fun k => (Real.log (hB0_pd.isHermitian.eigenvalues k) : ℂ)) * UBᴴ := by
          conv_lhs => rw [herm_spectral hB0_pd.isHermitian]
          exact cfc_conj_diag UB hB0_pd.isHermitian.eigenvectorUnitary.2 _ _
        conv_lhs => arg 1; rw [herm_spectral hB0_pd.isHermitian]
        rw [hlogB0]
        calc UB * Matrix.diagonal (fun k => (hB0_pd.isHermitian.eigenvalues k : ℂ)) * UBᴴ *
                (UB * Matrix.diagonal (fun k => (Real.log (hB0_pd.isHermitian.eigenvalues k) : ℂ)) * UBᴴ)
            = UB * Matrix.diagonal (fun k => ((a * hB0_pd.isHermitian.eigenvalues k + b : ℝ) : ℂ)) * UBᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc UBᴴ UB, unitary_conjTranspose_mul hB0_pd.isHermitian.eigenvectorUnitary.2,
                Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
              congr 2; congr 1; funext k; rw [← Complex.ofReal_mul, hlin k]
          _ = (a : ℂ) • B0 + (b : ℂ) • 1 := by
              have hsplit : Matrix.diagonal (fun k => ((a * hB0_pd.isHermitian.eigenvalues k + b : ℝ) : ℂ)) =
                  (a : ℂ) • Matrix.diagonal (fun k => (hB0_pd.isHermitian.eigenvalues k : ℂ)) + (b : ℂ) • 1 := by
                ext i j; by_cases h : i = j <;> simp [h]
              rw [hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose hB0_pd.isHermitian.eigenvectorUnitary.2,
                ← herm_spectral hB0_pd.isHermitian]
      rw [hLHS_diag, hB0_eq]
      have hc1 : a * ((d : ℝ) * (1 - q)) = μp * Real.log μp - μm * Real.log μm := by
        have hdm : μp - μm = (d : ℝ) * (1 - q) := by simp only [μp, μm]; ring
        have hq1_ne : 1 - q ≠ 0 := by linarith
        simp only [a, hdm]; field_simp [hd_pos.ne', hq1_ne]
      have hc2 : a * q + b = μm * Real.log μm := by simp only [b, μm]; ring
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hc1C : (a : ℂ) * (((d : ℝ) * (1 - q) : ℝ) : ℂ) = (((μp * Real.log μp - μm * Real.log μm : ℝ) : ℂ)) := by
        exact_mod_cast hc1
      have hc2C : (a : ℂ) * (q : ℂ) + (b : ℂ) = ((μm * Real.log μm : ℝ) : ℂ) := by exact_mod_cast hc2
      calc (a : ℂ) * ((((d : ℝ) * (1 - q) : ℝ) : ℂ) * Pθ i j + (q : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) i j) +
            (b : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) i j
          = ((a : ℂ) * (((d : ℝ) * (1 - q) : ℝ) : ℂ)) * Pθ i j + ((a : ℂ) * (q : ℂ) + (b : ℂ)) * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by ring
        _ = _ := by rw [hc1C, hc2C]
    have hBlogB : B * cfc Real.log B = kron (B0 * cfc Real.log B0) (1 : Matrix (Fin d × α) (Fin d × α) ℂ) := by
      let UB : Matrix (Fin d) (Fin d) ℂ := hB0_pd.isHermitian.eigenvectorUnitary
      have hU_mem : kron UB (1 : Matrix (Fin d × α) (Fin d × α) ℂ) ∈ Matrix.unitaryGroup _ ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kron_conjTranspose]
        change kroneckerMap (· * ·) UB 1 * kroneckerMap (· * ·) UBᴴ 1ᴴ = 1
        rw [← Matrix.mul_kronecker_mul, unitary_mul_conjTranspose hB0_pd.isHermitian.eigenvectorUnitary.2,
          Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
      have hB_spec : B = kron UB 1 * Matrix.diagonal (fun p : Fin d × (Fin d × α) => (hB0_pd.isHermitian.eigenvalues p.1 : ℂ)) * (kron UB 1)ᴴ := by
        have hd1 : Matrix.diagonal (fun p : Fin d × (Fin d × α) => (hB0_pd.isHermitian.eigenvalues p.1 : ℂ)) =
            kron (Matrix.diagonal fun i => (hB0_pd.isHermitian.eigenvalues i : ℂ)) 1 := by
          ext ⟨i, x⟩ ⟨j, y⟩; by_cases hi : i = j <;> by_cases hx : x = y <;> simp [kron, hi, hx, Matrix.kroneckerMap_apply]
        rw [hd1, kron_conjTranspose]
        change kroneckerMap (· * ·) B0 1 = kroneckerMap (· * ·) UB 1 * kroneckerMap (· * ·) _ 1 * kroneckerMap (· * ·) UBᴴ 1ᴴ
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one]
        congr 1; exact herm_spectral hB0_pd.isHermitian
      have hlogB : cfc Real.log B = kron (cfc Real.log B0) (1 : Matrix (Fin d × α) (Fin d × α) ℂ) := by
        rw [hB_spec, cfc_conj_diag _ hU_mem]
        have hd2 : Matrix.diagonal (fun p : Fin d × (Fin d × α) => (Real.log (hB0_pd.isHermitian.eigenvalues p.1) : ℂ)) =
            kron (Matrix.diagonal fun i => (Real.log (hB0_pd.isHermitian.eigenvalues i) : ℂ)) 1 := by
          ext ⟨i, x⟩ ⟨j, y⟩; by_cases hi : i = j <;> by_cases hx : x = y <;> simp [kron, hi, hx, Matrix.kroneckerMap_apply]
        have hlogB0 : cfc Real.log B0 = UB * Matrix.diagonal (fun i => (Real.log (hB0_pd.isHermitian.eigenvalues i) : ℂ)) * UBᴴ := by
          conv_lhs => rw [herm_spectral hB0_pd.isHermitian]
          exact cfc_conj_diag UB hB0_pd.isHermitian.eigenvectorUnitary.2 _ _
        rw [hd2, kron_conjTranspose, hlogB0]
        change kroneckerMap (· * ·) UB 1 * kroneckerMap (· * ·) _ 1 * kroneckerMap (· * ·) UBᴴ 1ᴴ = _
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one]; rfl
      rw [hlogB]; simp only [B, kron]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, hBlogB]
    let c0 : ℝ := (μp * Real.log μp + ((d - 1 : ℕ) : ℝ) * (μm * Real.log μm)) / (d : ℝ)
    have hB0_diag : ∀ i : Fin d, (B0 * cfc Real.log B0) i i = (c0 : ℂ) := fun i => by
      rw [hB0_log]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, mul_one,
        Pθ, vecMulVec_apply, Pi.star_apply, θ, smul_eq_mul, hsqd]
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      simp only [c0, hsub]; push_cast; field_simp [hd0]; ring
    have htr_A : Matrix.trace A = 1 := by
      simp only [Matrix.trace, Matrix.diag]
      rw [Fintype.sum_prod_type]
      have hi : ∀ i : Fin d, ∑ r : Fin d × α, A (i, r) (i, r) = ∑ x : α, ρ (i, x) (i, x) := fun i => by
        simp only [A, ↓reduceIte]
        have hcyc := Matrix.trace_mul_comm (V i) (V i)ᴴ; rw [hVV i i] at hcyc
        simpa [Matrix.trace, Matrix.diag] using hcyc
      simp_rw [hi]
      rw [← Fintype.sum_prod_type (fun p : Fin d × α => ρ p p)]
      exact hρ.2
    have htr_AB : Matrix.trace (A * kron (B0 * cfc Real.log B0) (1 : Matrix (Fin d × α) (Fin d × α) ℂ)) = (c0 : ℂ) := by
      have hsum : Matrix.trace (A * kron (B0 * cfc Real.log B0) (1 : Matrix (Fin d × α) (Fin d × α) ℂ)) =
          (c0 : ℂ) * Matrix.trace A := by
        simp only [Matrix.trace, Matrix.diag]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [A, kron, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single r]; · simp [hB0_diag i, mul_comm]
          · intro r' _ hr'; simp [hr']
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · intro j _ hj; exact Finset.sum_eq_zero fun r' _ => by simp [Ne.symm hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, htr_A, mul_one]
    rw [htr_AB, Complex.ofReal_re]
    unfold Real.logb
    simp only [h1q, Real.negMulLog]
    have hμp_eq : μp = (d : ℝ) * (1 - q + q / (d : ℝ)) := by simp only [μp]; field_simp [hd_pos.ne']
    have hμm_eq : μm = (d : ℝ) * (q / (d : ℝ)) := by simp only [μm]; field_simp [hd_pos.ne']
    have h1q_pos : 0 < 1 - q + q / (d : ℝ) := by positivity
    have hlogp : Real.log μp = Real.log d + Real.log (1 - q + q / (d : ℝ)) := by
      rw [hμp_eq, Real.log_mul hd_pos.ne' h1q_pos.ne']
    have hlogm : Real.log μm = Real.log d + Real.log (q / (d : ℝ)) := by
      rw [hμm_eq, Real.log_mul hd_pos.ne' (div_pos hq0 hd_pos).ne']
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    simp only [c0]; rw [hlogp, hlogm, hμp_eq, hμm_eq, hsub]; field_simp [hd_pos.ne', hlog2.ne']; ring
  rw [hEnt_eq, entropy_hermitian_eq_shannon hX_psd.isHermitian]
  unfold shannon Real.negMulLog
  have hneg : ∑ j, -hX_psd.isHermitian.eigenvalues j * Real.log (hX_psd.isHermitian.eigenvalues j) =
      -(∑ j, hX_psd.isHermitian.eigenvalues j * Real.log (hX_psd.isHermitian.eigenvalues j)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hneg]
  have hcomb : ∑ i, hX_psd.isHermitian.eigenvalues i * Real.log (hX_psd.isHermitian.eigenvalues i) ≤
      -(Real.log 2 * ∑ i : Fin d, entropy (ρ2 i)) + Real.log 2 * (Real.logb 2 d - h1q) := by
    rw [← hTerm1, ← hTerm2]; exact hLT
  have hdiv := div_le_div_of_nonneg_right (neg_le_neg hcomb) hlog2.le
  have hrhs : -(-(Real.log 2 * ∑ i : Fin d, entropy (ρ2 i)) + Real.log 2 * (Real.logb 2 d - h1q)) / Real.log 2 =
      h1q - Real.logb 2 d + ∑ i : Fin d, entropy (ρ2 i) := by field_simp [hlog2.ne']; ring
  linarith
