-- Prove2me | solution 1 for PrivCapNonAdd.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T18:20:22.407439+00:00
-- url     : https://prove2.me/submissions/fc12c08e-baed-490b-88ee-4931ad6c95e6

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget
import Theorems.hex_39.hex_27.Thm_PrivCapNonAdd_ic_identity

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

open PrivCapNonAdd

/-! ## General entropy and positivity helpers -/

private lemma posSemidef_sum {ι α : Type} [Fintype α] [DecidableEq α] (s : Finset ι)
    (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_mul_conjTranspose_self {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) : (A * Aᴴ).PosSemidef := by
  have h : A * Aᴴ = A * (1 : Matrix β β ℂ) * Aᴴ := by simp
  rw [h]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same A

private lemma entropy_submatrix {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (X : Matrix β β ℂ) :
    entropy (X.submatrix e e) = entropy X := by
  let φ : Matrix β β ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => M.submatrix e e
      invFun := fun M => M.submatrix e.symm e.symm
      left_inv := fun M => by ext i j; simp
      right_inv := fun M => by ext i j; simp
      map_mul' := fun A B => by
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact (Equiv.sum_comp e fun k => A (e i) k * B k (e j)).symm
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r M => by ext i j; simp
      map_star' := fun M => by
        ext i j
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 =
    (Matrix.trace (cfc Real.negMulLog X)).re / Real.log 2
  rw [hcfc]
  congr 2
  exact Equiv.sum_comp e (fun k => (cfc Real.negMulLog X) k k)

private lemma entropy_map_star {α : Type} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) :
    entropy (X.map star) = entropy X := by
  let φ : Matrix α α ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => M.map star
      invFun := fun M => M.map star
      left_inv := fun M => by ext i j; simp
      right_inv := fun M => by ext i j; simp
      map_mul' := fun A B => by
        ext i j
        simp [Matrix.mul_apply]
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r M => by ext i j; simp [Complex.conj_ofReal]
      map_star' := fun M => by
        ext i j
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 =
    (Matrix.trace (cfc Real.negMulLog X)).re / Real.log 2
  rw [hcfc]
  congr 1
  simp [Matrix.trace, Matrix.diag, φ, Complex.re_sum]

private lemma entropy_hermitian_eq_shannon {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.IsHermitian) :
    entropy X = shannon hX.eigenvalues := by
  unfold entropy shannon
  have hUhU : (hX.eigenvectorUnitary : Matrix α α ℂ)ᴴ *
      (hX.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose, hUhU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma entropy_bounds_of_density {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensity ρ) :
    0 ≤ entropy ρ ∧ entropy ρ ≤ Real.logb 2 (Fintype.card α) := by
  have hH := hρ.1.isHermitian
  rw [entropy_hermitian_eq_shannon hH]
  unfold shannon
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : ∑ i : α, hH.eigenvalues i = 1 := by
    have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at this
    simpa [Complex.re_sum] using this.symm
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hρ.1.eigenvalues_nonneg
  have hle1 : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  constructor
  · apply div_nonneg _ hlog2.le
    refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hnn i) (hle1 i)
  · have hcard_pos : 0 < Fintype.card α := by
      by_contra h
      have : Fintype.card α = 0 := Nat.eq_zero_of_not_pos h
      haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp this
      simp at hsum
    have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hcard_pos
    have hjensen := Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ)
      (w := fun _ : α => (Fintype.card α : ℝ)⁻¹)
      (p := hH.eigenvalues)
      (fun _ _ => inv_nonneg.mpr hN.le)
      (by simp [hN.ne'])
      (fun i _ => hnn i)
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hjensen
    have hmul : ∑ i : α, Real.negMulLog (hH.eigenvalues i) ≤ Real.log (Fintype.card α) := by
      have h1 := mul_le_mul_of_nonneg_left hjensen hN.le
      rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h1
      have hrhs : (Fintype.card α : ℝ) * Real.negMulLog ((Fintype.card α : ℝ)⁻¹) =
          Real.log (Fintype.card α) := by
        simp only [Real.negMulLog, Real.log_inv]
        field_simp [hN.ne']
      linarith
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hmul hlog2.le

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
    let V1 : Submodule ℂ (EuclideanSpace ℂ γ) :=
      Submodule.span ℂ (Set.range fun i : S1 => h1.eigenvectorBasis i.1)
    let V2 : Submodule ℂ (EuclideanSpace ℂ δ) :=
      Submodule.span ℂ (Set.range fun j : S2 => h2.eigenvectorBasis j.1)
    have hli1 : LinearIndependent ℂ (fun i : S1 => h1.eigenvectorBasis i.1) :=
      h1.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hli2 : LinearIndependent ℂ (fun j : S2 => h2.eigenvectorBasis j.1) :=
      h2.eigenvectorBasis.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hdim1 : Module.finrank ℂ V1 = S1.card := by
      rw [finrank_span_eq_card hli1, Fintype.card_coe]
    have hdim2 : Module.finrank ℂ V2 = S2.card := by
      rw [finrank_span_eq_card hli2, Fintype.card_coe]
    let f : EuclideanSpace ℂ γ →ₗ[ℂ] EuclideanSpace ℂ δ :=
      { toFun := fun v => WithLp.toLp 2 (Mᴴ *ᵥ v.ofLp)
        map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
    let g : EuclideanSpace ℂ δ →ₗ[ℂ] EuclideanSpace ℂ γ :=
      { toFun := fun w => WithLp.toLp 2 (M *ᵥ w.ofLp)
        map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
    have hfg : ∀ v ∈ V1, g (f v) = (μ : ℂ) • v := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨i, hi⟩, rfl⟩
        have hμi : h1.eigenvalues i = μ := (Finset.mem_filter.mp hi).2
        have heig := h1.mulVec_eigenvectorBasis i
        ext x
        change (M *ᵥ (Mᴴ *ᵥ (h1.eigenvectorBasis i).ofLp)) x = (μ : ℂ) * (h1.eigenvectorBasis i).ofLp x
        rw [Matrix.mulVec_mulVec]
        have := congr_fun heig x
        simpa [hμi, RCLike.ofReal_eq_complex_ofReal] using this
      · simp only [map_zero, smul_zero]
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, smul_add]
      · intro c x _ hx; rw [map_smul, map_smul, hx, smul_comm]
    have hmaps : ∀ v ∈ V1, f v ∈ V2 := by
      intro v hv
      have h1' : (M * Mᴴ) *ᵥ v.ofLp = (μ : ℂ) • v.ofLp := by
        have := hfg v hv
        ext x
        have hx := congr_fun (congr_arg WithLp.ofLp this) x
        simpa [f, g, Matrix.mulVec_mulVec] using hx
      have hfv_eig : (Mᴴ * M) *ᵥ (f v).ofLp = (μ : ℂ) • (f v).ofLp := by
        change (Mᴴ * M) *ᵥ (Mᴴ *ᵥ v.ofLp) = (μ : ℂ) • (Mᴴ *ᵥ v.ofLp)
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h1', Matrix.mulVec_smul]
      rw [← h2.eigenvectorBasis.sum_repr (f v)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j ∈ S2
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · have hne : h2.eigenvalues j ≠ μ := by simpa [S2] using hj
        have hcoeff : h2.eigenvectorBasis.repr (f v) j = 0 := by
          rw [OrthonormalBasis.repr_apply_apply]
          have hL : inner ℂ (h2.eigenvectorBasis j) (WithLp.toLp 2 ((Mᴴ * M) *ᵥ (f v).ofLp)) =
              (μ : ℂ) * inner ℂ (h2.eigenvectorBasis j) (f v) := by
            rw [hfv_eig]
            have hsmul : WithLp.toLp 2 ((μ : ℂ) • (f v).ofLp) = (μ : ℂ) • f v := rfl
            rw [hsmul, inner_smul_right]
          have hself : inner ℂ (h2.eigenvectorBasis j) (WithLp.toLp 2 ((Mᴴ * M) *ᵥ (f v).ofLp)) =
              inner ℂ (WithLp.toLp 2 ((Mᴴ * M) *ᵥ (h2.eigenvectorBasis j).ofLp)) (f v) := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct]
            change ((Mᴴ * M) *ᵥ (f v).ofLp) ⬝ᵥ star (h2.eigenvectorBasis j).ofLp =
              (f v).ofLp ⬝ᵥ star ((Mᴴ * M) *ᵥ (h2.eigenvectorBasis j).ofLp)
            have hstar : star ((Mᴴ * M) *ᵥ (h2.eigenvectorBasis j).ofLp) =
                star (h2.eigenvectorBasis j).ofLp ᵥ* (Mᴴ * M) := by
              ext x
              simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hhy := congr_fun (congr_fun h2.eq y) x
              simp only [Matrix.conjTranspose_apply] at hhy
              rw [hhy, mul_comm]
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hstar, dotProduct_comm]
          have hR : inner ℂ (h2.eigenvectorBasis j) (WithLp.toLp 2 ((Mᴴ * M) *ᵥ (f v).ofLp)) =
              (h2.eigenvalues j : ℂ) * inner ℂ (h2.eigenvectorBasis j) (f v) := by
            rw [hself]
            have heig := h2.mulVec_eigenvectorBasis j
            have heq : WithLp.toLp 2 ((Mᴴ * M) *ᵥ (h2.eigenvectorBasis j).ofLp) =
                (h2.eigenvalues j : ℂ) • h2.eigenvectorBasis j := by
              ext x
              simpa [RCLike.ofReal_eq_complex_ofReal] using congr_fun heig x
            rw [heq, inner_smul_left]
            simp
          have hsub : inner ℂ (h2.eigenvectorBasis j) (f v) *
              ((h2.eigenvalues j : ℂ) - (μ : ℂ)) = 0 := by linear_combination hR.symm.trans hL
          have hneC : (h2.eigenvalues j : ℂ) - (μ : ℂ) ≠ 0 := by
            intro hc; apply hne; exact Complex.ofReal_injective (sub_eq_zero.mp hc)
          exact (mul_eq_zero.mp hsub).resolve_right hneC
        rw [hcoeff, zero_smul]
        exact Submodule.zero_mem _
    let f' : V1 →ₗ[ℂ] V2 := f.restrict hmaps
    have hinj : Function.Injective f' := by
      intro x y hxy
      have h0 : g (f (x.1 - y.1)) = 0 := by
        have : f x.1 = f y.1 := congr_arg Subtype.val hxy
        simp [map_sub, this]
      rw [hfg (x.1 - y.1) (Submodule.sub_mem _ x.2 y.2)] at h0
      have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
      have : x.1 - y.1 = 0 := (smul_eq_zero.mp h0).resolve_left hμC
      exact Subtype.ext (sub_eq_zero.mp this)
    rw [← hdim1, ← hdim2]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  exact le_antisymm (le_card A) (by simpa [Matrix.conjTranspose_conjTranspose] using le_card Aᴴ)

private lemma entropy_mul_conjTranspose {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) :
    entropy (A * Aᴴ) = entropy (Aᴴ * A) := by
  let h1 := (posSemidef_mul_conjTranspose_self A).isHermitian
  let h2 := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  rw [entropy_hermitian_eq_shannon h1, entropy_hermitian_eq_shannon h2]
  unfold shannon
  congr 1
  let S : Finset ℝ := (Finset.univ.image h1.eigenvalues) ∪ (Finset.univ.image h2.eigenvalues)
  have hsum1 : ∑ i : α, Real.negMulLog (h1.eigenvalues i) =
      ∑ μ ∈ S, ((Finset.univ.filter fun i => h1.eigenvalues i = μ).card : ℝ) * Real.negMulLog μ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := h1.eigenvalues)
      (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    calc ∑ i ∈ Finset.univ.filter (fun i => h1.eigenvalues i = μ), Real.negMulLog (h1.eigenvalues i)
        = ∑ _i ∈ Finset.univ.filter (fun i => h1.eigenvalues i = μ), Real.negMulLog μ :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp
  have hsum2 : ∑ j : β, Real.negMulLog (h2.eigenvalues j) =
      ∑ μ ∈ S, ((Finset.univ.filter fun j => h2.eigenvalues j = μ).card : ℝ) * Real.negMulLog μ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := h2.eigenvalues)
      (fun j _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    calc ∑ j ∈ Finset.univ.filter (fun j => h2.eigenvalues j = μ), Real.negMulLog (h2.eigenvalues j)
        = ∑ _j ∈ Finset.univ.filter (fun j => h2.eigenvalues j = μ), Real.negMulLog μ :=
          Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by simp
  rw [hsum1, hsum2]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [card_eigenvalues_mul_conjTranspose A μ hμ]

private lemma entropy_pure_out_eq_comp {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (v : a → ℂ) :
    entropy (channelOf V (vecMulVec v (star v))) =
      entropy (complOf V (vecMulVec v (star v))) := by
  let A : Matrix b e ℂ := fun b1 ε => (V *ᵥ v) (b1, ε)
  have hAAh : A * Aᴴ = channelOf V (vecMulVec v (star v)) := by
    ext b1 b2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, channelOf, ptrace2,
      vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun ε _ => ?_
    change (∑ x : a, V (b1, ε) x * v x) * star (∑ y : a, V (b2, ε) y * v y) =
      ∑ y : a, (∑ x : a, V (b1, ε) x * (v x * star (v y))) * star (V (b2, ε) y)
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hAhA : Aᴴ * A = (complOf V (vecMulVec v (star v))).map star := by
    ext ε1 ε2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, complOf, ptrace1,
      vecMulVec_apply, Pi.star_apply]
    rw [star_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    change star (∑ x : a, V (b1, ε1) x * v x) * (∑ y : a, V (b1, ε2) y * v y) =
      star (∑ y : a, (∑ x : a, V (b1, ε1) x * (v x * star (v y))) * star (V (b1, ε2) y))
    simp only [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [← hAAh, entropy_mul_conjTranspose, hAhA, entropy_map_star]

private lemma isDensity_channelOf {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (hV : IsIsometry V) {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) :
    IsDensity (channelOf V ρ) := by
  constructor
  · let M : e → Matrix b a ℂ := fun ε b1 x => V (b1, ε) x
    have hsum : channelOf V ρ = ∑ ε : e, M ε * ρ * (M ε)ᴴ := by
      ext b1 b2
      simp only [channelOf, ptrace2, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rfl
    rw [hsum]
    exact posSemidef_sum _ _ fun ε _ => hρ.1.mul_mul_conjTranspose_same _
  · have h1 : Matrix.trace (channelOf V ρ) = Matrix.trace (V * ρ * Vᴴ) := by
      simp [channelOf, ptrace2, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    rw [h1, Matrix.trace_mul_cycle, hV, Matrix.one_mul, hρ.2]

private lemma isDensity_complOf {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (hV : IsIsometry V) {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) :
    IsDensity (complOf V ρ) := by
  constructor
  · let M : b → Matrix e a ℂ := fun b1 ε x => V (b1, ε) x
    have hsum : complOf V ρ = ∑ b1 : b, M b1 * ρ * (M b1)ᴴ := by
      ext ε1 ε2
      simp only [complOf, ptrace1, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rfl
    rw [hsum]
    exact posSemidef_sum _ _ fun b1 _ => hρ.1.mul_mul_conjTranspose_same _
  · have h1 : Matrix.trace (complOf V ρ) = Matrix.trace (V * ρ * Vᴴ) := by
      simp only [complOf, ptrace1, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [h1, Matrix.trace_mul_cycle, hV, Matrix.one_mul, hρ.2]

private lemma isDensity_ensemble_avg {a : Type} [Fintype a] [DecidableEq a] {n : ℕ}
    {p : Fin n → ℝ} {ρ : Fin n → Matrix a a ℂ} (he : IsEnsemble p ρ) :
    IsDensity (∑ i, (p i : ℂ) • ρ i) := by
  constructor
  · exact posSemidef_sum _ _ fun i _ =>
      (he.2.2 i).1.smul (a := (p i : ℂ)) (by exact_mod_cast he.1 i)
  · rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, (he.2.2 _).2, smul_eq_mul, mul_one]
    exact_mod_cast he.2.1

private lemma isDensity_maxEntInput {a1 a2 : Type} [Fintype a1] [DecidableEq a1]
    [Fintype a2] [DecidableEq a2] [Nonempty a1] {ρ : Matrix a2 a2 ℂ} (hρ : IsDensity ρ) :
    IsDensity (maxEntInput (a1 := a1) ρ) := by
  constructor
  · let v : a1 × a1 → ℂ := fun p => if p.1 = p.2 then ((Real.sqrt (Fintype.card a1) : ℝ) : ℂ)⁻¹ else 0
    have hΦ : (vecMulVec v (star v)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
    have hprod := hΦ.kronecker hρ.1
    let eIn : ((a1 × a2) × a1) ≃ ((a1 × a1) × a2) :=
      { toFun := fun p => ((p.1.1, p.2), p.1.2)
        invFun := fun q => ((q.1.1, q.2), q.1.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hsub : maxEntInput ρ = (kroneckerMap (· * ·) (vecMulVec v (star v)) ρ).submatrix eIn eIn := by
      ext ⟨⟨x1, x2⟩, cx⟩ ⟨⟨y1, y2⟩, cy⟩
      simp only [maxEntInput, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        vecMulVec_apply, Pi.star_apply, eIn, v]
      have hsq : (((Real.sqrt (Fintype.card a1) : ℝ) : ℂ)⁻¹) *
          (((Real.sqrt (Fintype.card a1) : ℝ) : ℂ)⁻¹) = (Fintype.card a1 : ℂ)⁻¹ := by
        have : (Real.sqrt (Fintype.card a1) : ℂ) * (Real.sqrt (Fintype.card a1) : ℂ) =
            (Fintype.card a1 : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
        rw [← mul_inv, this]
      by_cases h1 : x1 = cx <;> by_cases h2 : y1 = cy <;> simp [h1, h2, hsq]
    rw [hsub]
    exact hprod.submatrix eIn
  · simp only [Matrix.trace, Matrix.diag, maxEntInput, Fintype.sum_prod_type, and_self]
    have hrow : ∀ x1 : a1, ∑ x2 : a2, ∑ cx : a1,
        (if x1 = cx then (Fintype.card a1 : ℂ)⁻¹ else 0) * ρ x2 x2 =
        (Fintype.card a1 : ℂ)⁻¹ := fun x1 => by
      have hcx : ∀ x2 : a2, ∑ cx : a1,
          (if x1 = cx then (Fintype.card a1 : ℂ)⁻¹ else 0) * ρ x2 x2 =
          (Fintype.card a1 : ℂ)⁻¹ * ρ x2 x2 := fun x2 => by
        rw [Finset.sum_eq_single x1]
        · simp
        · intro cx _ hcx; simp [Ne.symm hcx]
        · intro hx; exact absurd (Finset.mem_univ x1) hx
      simp_rw [hcx, ← Finset.mul_sum]
      have htr : ∑ x2 : a2, ρ x2 x2 = 1 := hρ.2
      rw [htr, mul_one]
    simp_rw [hrow]
    have hne : (Fintype.card a1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [hne]

/-! ## Isometry and continuity for `gadget`, `erasure`, `tensor`, `pow` -/

private lemma weyl_unitary {e : Type} [Fintype e] [DecidableEq e] (pq : e × e) :
    (weyl e pq)ᴴ * weyl e pq = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weyl, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    let i0 : e := (Fintype.equivFin e).symm (Fintype.equivFin e a + Fintype.equivFin e pq.1)
    rw [Finset.sum_eq_single i0]
    · have hi0 : Fintype.equivFin e i0 = Fintype.equivFin e a + Fintype.equivFin e pq.1 := by
        simp [i0]
      simp only [hi0, ↓reduceIte, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have harg : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I *
            ↑((Fintype.equivFin e pq.2 : ℕ) * (Fintype.equivFin e a : ℕ)) / ↑(Fintype.card e)) +
          2 * ↑Real.pi * Complex.I *
            ↑((Fintype.equivFin e pq.2 : ℕ) * (Fintype.equivFin e a : ℕ)) / ↑(Fintype.card e) = 0 := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [harg, Complex.exp_zero]
    · intro i _ hi
      have hne : Fintype.equivFin e i ≠ Fintype.equivFin e a + Fintype.equivFin e pq.1 := by
        intro hc; apply hi; exact (Fintype.equivFin e).injective (by simpa [i0] using hc)
      simp [hne]
    · intro hi0; exact absurd (Finset.mem_univ i0) hi0
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : Fintype.equivFin e i = Fintype.equivFin e a + Fintype.equivFin e pq.1
    · have h2 : Fintype.equivFin e i ≠ Fintype.equivFin e b + Fintype.equivFin e pq.1 := by
        intro hc; apply hab; exact (Fintype.equivFin e).injective (add_right_cancel (h1.symm.trans hc))
      simp [h2]
    · simp [h1]

private lemma isIsometry_gadgetIso {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+) (U : Ud (CtrlReg k e)) :
    IsIsometry (gadgetIso V k U) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gadgetIso, Matrix.one_apply,
    Fintype.sum_prod_type, Prod.mk.injEq]
  have hL : ∀ r : CtrlReg k e,
      ∑ ε_out : e, ∑ b_out : b,
        star (∑ ε : e, weyl e (r ⟨0, k.pos⟩) ε_out ε * V (b_out, ε) x2) *
          (∑ ε' : e, weyl e (r ⟨0, k.pos⟩) ε_out ε' * V (b_out, ε') y2) =
      if x2 = y2 then 1 else 0 := fun r => by
    calc ∑ ε_out : e, ∑ b_out : b,
            star (∑ ε : e, weyl e (r ⟨0, k.pos⟩) ε_out ε * V (b_out, ε) x2) *
              (∑ ε' : e, weyl e (r ⟨0, k.pos⟩) ε_out ε' * V (b_out, ε') y2)
        = ∑ b_out : b, ∑ ε : e, ∑ ε' : e,
            (∑ ε_out : e, star (weyl e (r ⟨0, k.pos⟩) ε_out ε) * weyl e (r ⟨0, k.pos⟩) ε_out ε') *
              star (V (b_out, ε) x2) * V (b_out, ε') y2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b_out _ => ?_
          simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ε' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ε _ => ?_
          refine Finset.sum_congr rfl fun ε_out _ => by ring
      _ = ∑ b_out : b, ∑ ε : e, star (V (b_out, ε) x2) * V (b_out, ε) y2 := by
          refine Finset.sum_congr rfl fun b_out _ => Finset.sum_congr rfl fun ε _ => ?_
          have hW : ∀ ε', ∑ ε_out : e, star (weyl e (r ⟨0, k.pos⟩) ε_out ε) *
              weyl e (r ⟨0, k.pos⟩) ε_out ε' = if ε = ε' then 1 else 0 := fun ε' => by
            have := congr_fun (congr_fun (weyl_unitary (r ⟨0, k.pos⟩)) ε) ε'
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
          simp_rw [hW]
          simp
      _ = if x2 = y2 then 1 else 0 := by
          have := congr_fun (congr_fun hV x2) y2
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
            Matrix.one_apply] using this
  trans ∑ r : CtrlReg k e, ∑ ε_out : e, ∑ b_out : b,
    star ((U : Matrix _ _ ℂ) r x1 * ∑ ε : e, weyl e (r ⟨0, k.pos⟩) ε_out ε * V (b_out, ε) x2) *
      ((U : Matrix _ _ ℂ) r y1 * ∑ ε' : e, weyl e (r ⟨0, k.pos⟩) ε_out ε' * V (b_out, ε') y2)
  · trans ∑ ε_out : e, ∑ r : CtrlReg k e, ∑ b_out : b,
      star ((U : Matrix _ _ ℂ) r x1 * ∑ ε : e, weyl e (r ⟨0, k.pos⟩) ε_out ε * V (b_out, ε) x2) *
        ((U : Matrix _ _ ℂ) r y1 * ∑ ε' : e, weyl e (r ⟨0, k.pos⟩) ε_out ε' * V (b_out, ε') y2)
    · refine Finset.sum_congr rfl fun ε_out _ => Finset.sum_comm
    exact Finset.sum_comm
  have hr : ∀ r : CtrlReg k e,
      ∑ ε_out : e, ∑ b_out : b,
        star ((U : Matrix _ _ ℂ) r x1 * ∑ ε : e, weyl e (r ⟨0, k.pos⟩) ε_out ε * V (b_out, ε) x2) *
          ((U : Matrix _ _ ℂ) r y1 * ∑ ε' : e, weyl e (r ⟨0, k.pos⟩) ε_out ε' * V (b_out, ε') y2) =
      star ((U : Matrix _ _ ℂ) r x1) * (U : Matrix _ _ ℂ) r y1 * (if x2 = y2 then 1 else 0) := fun r => by
    rw [← hL r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε_out _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b_out _ => by simp only [star_mul]; ring
  simp_rw [hr, ← Finset.sum_mul]
  have hU : ∑ r : CtrlReg k e, star ((U : Matrix _ _ ℂ) r x1) * (U : Matrix _ _ ℂ) r y1 =
      if x1 = y1 then 1 else 0 := by
    have := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp U.2) x1) y1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  rw [hU]
  by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2 <;> simp [h1, h2]

private lemma isIsometry_erasureIso (c : Type) [Fintype c] [DecidableEq c] (c₀ : c) :
    IsIsometry (erasureIso c c₀) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, erasureIso, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hsqrt2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    rw [← mul_inv, this]
  have hterm : ∀ co : c, ∑ fo : Fin 2, ∑ fe : Fin 2, ∑ ce : c,
      star (((Real.sqrt 2 : ℂ)⁻¹) *
        ((if co = x ∧ fo = 0 ∧ fe = 0 ∧ ce = c₀ then 1 else 0) +
         (if co = c₀ ∧ fo = 1 ∧ fe = 1 ∧ ce = x then 1 else 0))) *
      (((Real.sqrt 2 : ℂ)⁻¹) *
        ((if co = y ∧ fo = 0 ∧ fe = 0 ∧ ce = c₀ then 1 else 0) +
         (if co = c₀ ∧ fo = 1 ∧ fe = 1 ∧ ce = y then 1 else 0))) =
      (2 : ℂ)⁻¹ * ((if co = x ∧ co = y then 1 else 0) +
        (if co = c₀ ∧ x = y then 1 else 0)) := fun co => by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, zero_ne_one, one_ne_zero, false_and, and_false, ↓reduceIte,
      add_zero, zero_add, true_and, mul_zero, Finset.sum_const_zero]
    have h0 : ∑ ce : c,
        star ((Real.sqrt 2 : ℂ)⁻¹ * (if co = x ∧ ce = c₀ then 1 else 0)) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (if co = y ∧ ce = c₀ then 1 else 0)) =
        (2 : ℂ)⁻¹ * (if co = x ∧ co = y then 1 else 0) := by
      rw [Finset.sum_eq_single c₀]
      · by_cases hx : co = x <;> by_cases hy : co = y
        · subst hx hy; simp [hsqrt2]
        · subst hx; simp [hy]
        · subst hy; simp [hx]
        · simp [hx, hy]
      · intro ce _ hce; simp [hce]
      · intro hc; exact absurd (Finset.mem_univ c₀) hc
    have h1 : ∑ ce : c,
        star ((Real.sqrt 2 : ℂ)⁻¹ * (if co = c₀ ∧ ce = x then 1 else 0)) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (if co = c₀ ∧ ce = y then 1 else 0)) =
        (2 : ℂ)⁻¹ * (if co = c₀ ∧ x = y then 1 else 0) := by
      rw [Finset.sum_eq_single x]
      · by_cases hc : co = c₀ <;> by_cases hxy : x = y
        · subst hc hxy; simp [hsqrt2]
        · simp [hc, hxy]
        · simp [hc, hxy]
        · simp [hc, hxy]
      · intro ce _ hce; simp [hce]
      · intro hc; exact absurd (Finset.mem_univ x) hc
    rw [h0, h1, ← mul_add]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 : ∑ co : c, (if co = x ∧ co = y then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y <;> simp [hxy]
    · intro co _ hco; simp [hco]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hs2 : ∑ co : c, (if co = c₀ ∧ x = y then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
    rw [Finset.sum_eq_single c₀]
    · by_cases hxy : x = y <;> simp [hxy]
    · intro co _ hco; simp [hco]
    · intro hc; exact absurd (Finset.mem_univ c₀) hc
  rw [hs1, hs2]
  by_cases hxy : x = y <;> simp [hxy] <;> ring

private lemma isIsometry_isoTensor {a1 a2 b1 b2 e1 e2 : Type}
    [Fintype a1] [DecidableEq a1] [Fintype a2] [DecidableEq a2]
    [Fintype b1] [DecidableEq b1] [Fintype b2] [DecidableEq b2]
    [Fintype e1] [DecidableEq e1] [Fintype e2] [DecidableEq e2]
    {V1 : Matrix (b1 × e1) a1 ℂ} {V2 : Matrix (b2 × e2) a2 ℂ}
    (h1 : IsIsometry V1) (h2 : IsIsometry V2) :
    IsIsometry (isoTensor V1 V2) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoTensor, Matrix.one_apply,
    Fintype.sum_prod_type, Prod.mk.injEq]
  calc ∑ b1' : b1, ∑ b2' : b2, ∑ e1' : e1, ∑ e2' : e2,
          star (V1 (b1', e1') x1 * V2 (b2', e2') x2) * (V1 (b1', e1') y1 * V2 (b2', e2') y2)
      = (∑ b1' : b1, ∑ e1' : e1, star (V1 (b1', e1') x1) * V1 (b1', e1') y1) *
        (∑ b2' : b2, ∑ e2' : e2, star (V2 (b2', e2') x2) * V2 (b2', e2') y2) := by
        trans ∑ b1' : b1, ∑ e1' : e1, ∑ b2' : b2, ∑ e2' : e2,
          (star (V1 (b1', e1') x1) * V1 (b1', e1') y1) * (star (V2 (b2', e2') x2) * V2 (b2', e2') y2)
        · refine Finset.sum_congr rfl fun b1' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e1' _ => Finset.sum_congr rfl fun b2' _ =>
            Finset.sum_congr rfl fun e2' _ => by simp only [star_mul]; ring
        · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (if x1 = y1 then 1 else 0) * (if x2 = y2 then 1 else 0) := by
        have hv1 := congr_fun (congr_fun h1 x1) y1
        have hv2 := congr_fun (congr_fun h2 x2) y2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Fintype.sum_prod_type] at hv1 hv2
        rw [hv1, hv2]
    _ = if x1 = y1 ∧ x2 = y2 then 1 else 0 := by
        by_cases hx1 : x1 = y1 <;> by_cases hx2 : x2 = y2 <;> simp [hx1, hx2]

private lemma isIsometry_isoPi {n : ℕ} {a b e : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    {V : Fin n → Matrix (b × e) a ℂ} (hV : ∀ i, IsIsometry (V i)) :
    IsIsometry (isoPi V) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hprod : ∑ p : Fin n → b, ∑ q : Fin n → e,
      star (∏ i, V i (p i, q i) (x i)) * (∏ i, V i (p i, q i) (y i)) =
      ∏ i : Fin n, ∑ p : b, ∑ q : e, star (V i (p, q) (x i)) * V i (p, q) (y i) := by
    have h1 : ∀ (p : Fin n → b) (q : Fin n → e),
        star (∏ i, V i (p i, q i) (x i)) * (∏ i, V i (p i, q i) (y i)) =
        ∏ i, (star (V i (p i, q i) (x i)) * V i (p i, q i) (y i)) := fun p q => by
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type']
    let e_pi : ((Fin n → b) × (Fin n → e)) ≃ (Fin n → b × e) :=
      { toFun := fun pq i => (pq.1 i, pq.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e_pi.symm]
    simp only [e_pi, Equiv.coe_fn_symm_mk]
    rw [(Fintype.prod_sum fun i (p : b × e) => star (V i p (x i)) * V i p (y i)).symm]
    refine Finset.prod_congr rfl fun i _ => Fintype.sum_prod_type _
  rw [hprod]
  have hi : ∀ i : Fin n, ∑ p : b, ∑ q : e, star (V i (p, q) (x i)) * V i (p, q) (y i) =
      if x i = y i then 1 else 0 := fun i => by
    have := congr_fun (congr_fun (hV i) (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] using this
  simp_rw [hi]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i, x i ≠ y i := by
      by_contra h; push_neg at h; exact hxy (funext h)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

private lemma measurable_matPow {Ω α : Type} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] {f : Ω → Matrix α α ℂ} (hf : ∀ i j, Measurable fun ω => f ω i j)
    (k : ℕ) : ∀ i j, Measurable fun ω => ((f ω) ^ k) i j := by
  induction k with
  | zero => intro i j; simpa using measurable_const
  | succ k ih =>
    intro i j
    simp_rw [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun r _ => (ih i r).mul (hf r j)

private lemma trace_pow_hermitian {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hH : X.IsHermitian) (k : ℕ) :
    Matrix.trace (X ^ k) = ∑ i : α, (hH.eigenvalues i : ℂ) ^ k := by
  let U : Matrix α α ℂ := hH.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : X = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hpow : ∀ m : ℕ, X ^ m = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ m) * Uᴴ := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero]
      have hd1 : Matrix.diagonal (fun _ : α => (1 : ℂ)) = 1 := by
        ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
      rw [hd1, Matrix.mul_one, hUUh]
    | succ m ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [hspec]
      calc U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ m) * Uᴴ *
              (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ m) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ m) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ (m + 1)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp_rw [pow_succ]
  rw [hpow k, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma integrable_entropy_of_isDensity {Ω α : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype α] [DecidableEq α] {f : Ω → Matrix α α ℂ}
    (hf : ∀ i j, Measurable fun ω => f ω i j) (hρ : ∀ ω, IsDensity (f ω)) :
    Integrable (fun ω => entropy (f ω)) μ := by
  by_cases hne : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hne
    have hconst : (fun ω => entropy (f ω)) = fun _ => (0 : ℝ) := funext fun ω => by
      rw [entropy_hermitian_eq_shannon (hρ ω).1.isHermitian]
      simp [shannon]
    rw [hconst]
    exact integrable_const 0
  · have hN_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have haemeas : AEMeasurable (fun ω => entropy (f ω)) μ := by
      refine aemeasurable_of_unif_approx fun ε hε => ?_
      let δ : ℝ := ε * Real.log 2 / (Fintype.card α)
      have hδ : 0 < δ := by positivity
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 Real.negMulLog
        Real.continuous_negMulLog.continuousOn δ hδ
      let g : Ω → ℝ := fun ω =>
        (∑ k ∈ p.support, (p.coeff k : ℂ) * Matrix.trace ((f ω) ^ k)).re / Real.log 2
      have hg_meas : Measurable g := by
        refine (Complex.measurable_re.comp ?_).div_const _
        refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
        exact Finset.measurable_sum _ fun i _ => measurable_matPow hf k i i
      refine ⟨g, hg_meas.aemeasurable, Filter.Eventually.of_forall fun ω => ?_⟩
      rw [Real.dist_eq]
      have hH := (hρ ω).1.isHermitian
      have hsum_eig : ∑ i : α, hH.eigenvalues i = 1 := by
        have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
        rw [(hρ ω).2] at this
        simpa [Complex.re_sum] using this.symm
      have heig_mem : ∀ i : α, hH.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
        ⟨(hρ ω).1.eigenvalues_nonneg i, by
          rw [← hsum_eig]
          exact Finset.single_le_sum (fun j _ => (hρ ω).1.eigenvalues_nonneg j) (Finset.mem_univ i)⟩
      have hg_eq : g ω = (∑ i : α, p.eval (hH.eigenvalues i)) / Real.log 2 := by
        unfold g
        congr 1
        have htr_sum : ∑ k ∈ p.support, (p.coeff k : ℂ) * Matrix.trace ((f ω) ^ k) =
            ∑ i : α, ((p.eval (hH.eigenvalues i) : ℝ) : ℂ) := by
          simp_rw [trace_pow_hermitian hH, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
          push_cast
          rfl
        rw [htr_sum]
        simp [Complex.re_sum]
      rw [hg_eq, entropy_hermitian_eq_shannon hH]
      unfold shannon
      rw [← sub_div, abs_div, abs_of_pos hlog2, ← Finset.sum_sub_distrib]
      have htri : |∑ i : α, (p.eval (hH.eigenvalues i) - Real.negMulLog (hH.eigenvalues i))| ≤
          (Fintype.card α : ℝ) * δ := by
        calc |∑ i : α, (p.eval (hH.eigenvalues i) - Real.negMulLog (hH.eigenvalues i))|
            ≤ ∑ i : α, |p.eval (hH.eigenvalues i) - Real.negMulLog (hH.eigenvalues i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : α, δ := Finset.sum_le_sum fun i _ => (hp (hH.eigenvalues i) (heig_mem i)).le
          _ = (Fintype.card α : ℝ) * δ := by simp
      have hdiv : ((Fintype.card α : ℝ) * δ) / Real.log 2 = ε := by
        simp only [δ]
        field_simp [hN_pos.ne', hlog2.ne']
      calc |∑ i : α, (p.eval (hH.eigenvalues i) - Real.negMulLog (hH.eigenvalues i))| / Real.log 2
          ≤ ((Fintype.card α : ℝ) * δ) / Real.log 2 := div_le_div_of_nonneg_right htri hlog2.le
        _ = ε := hdiv
    refine Integrable.of_bound haemeas.aestronglyMeasurable (Real.logb 2 (Fintype.card α))
      (Filter.Eventually.of_forall fun ω => ?_)
    have hb := entropy_bounds_of_density (hρ ω)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2

private lemma measurable_ud_entry {α : Type} [Fintype α] [DecidableEq α] (i j : α) :
    Measurable fun U : Ud α => (U : Matrix α α ℂ) i j := by
  have hcont : Continuous fun U : Ud α => (U : Matrix α α ℂ) i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact hcont.measurable

private lemma measurable_gadget_tensor_erasure_iso {a2 b e : Type}
    [Fintype a2] [DecidableEq a2] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (k : ℕ+) (c₀ : CtrlReg k e) :
    ∀ p q, Measurable fun ω : ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).Ω =>
      ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).iso ω p q := by
  intro p q
  change Measurable fun ω : Ud (CtrlReg k e) × Unit =>
    isoTensor (gadgetIso V k ω.1) (erasureIso (CtrlReg k e) c₀) p q
  unfold isoTensor gadgetIso
  exact (((measurable_ud_entry _ _).comp measurable_fst).mul measurable_const).mul measurable_const

private lemma measurable_gadget_tensor_erasure_pow_iso {a2 b e : Type}
    [Fintype a2] [DecidableEq a2] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (k : ℕ+) (c₀ : CtrlReg k e) (n : ℕ) :
    ∀ p q, Measurable fun ω : (((gadget V k).tensor (erasure (CtrlReg k e) c₀)).pow n).Ω =>
      (((gadget V k).tensor (erasure (CtrlReg k e) c₀)).pow n).iso ω p q := by
  intro p q
  change Measurable fun ω : Fin n → Ud (CtrlReg k e) × Unit =>
    ∏ i : Fin n, isoTensor (gadgetIso V k (ω i).1) (erasureIso (CtrlReg k e) c₀) (p.1 i, p.2 i) (q i)
  exact Finset.measurable_prod _ fun i _ =>
    (measurable_gadget_tensor_erasure_iso V k c₀ (p.1 i, p.2 i) (q i)).comp (measurable_pi_apply i)

private lemma measurable_channelOf_of_measurable {Ω a b e : Type} [MeasurableSpace Ω]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    {V : Ω → Matrix (b × e) a ℂ} (hV : ∀ p q, Measurable fun ω => V ω p q) (ρ : Matrix a a ℂ) :
    ∀ i j, Measurable fun ω => channelOf (V ω) ρ i j := by
  intro i j
  change Measurable fun ω => ∑ k : e, (V ω * ρ * (V ω)ᴴ) (i, k) (j, k)
  refine Finset.measurable_sum _ fun k _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.measurable_sum _ fun y _ => Measurable.mul ?_ ?_
  · exact Finset.measurable_sum _ fun x _ => (hV (i, k) x).mul measurable_const
  · exact continuous_star.measurable.comp (hV (j, k) y)

private lemma measurable_complOf_of_measurable {Ω a b e : Type} [MeasurableSpace Ω]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    {V : Ω → Matrix (b × e) a ℂ} (hV : ∀ p q, Measurable fun ω => V ω p q) (ρ : Matrix a a ℂ) :
    ∀ i j, Measurable fun ω => complOf (V ω) ρ i j := by
  intro i j
  change Measurable fun ω => ∑ k : b, (V ω * ρ * (V ω)ᴴ) (k, i) (k, j)
  refine Finset.measurable_sum _ fun k _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.measurable_sum _ fun y _ => Measurable.mul ?_ ?_
  · exact Finset.measurable_sum _ fun x _ => (hV (k, i) x).mul measurable_const
  · exact continuous_star.measurable.comp (hV (k, j) y)

/-! ## `Q1 ≤ P1`, `BddAbove`, and `pow 1` equivalence -/

private lemma spectral_ensemble {a : Type} [Fintype a] [DecidableEq a]
    {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (v : Fin m → (a → ℂ)),
      IsEnsemble p (fun j => vecMulVec (v j) (star (v j))) ∧
      ∑ j, (p j : ℂ) • vecMulVec (v j) (star (v j)) = ρ := by
  let hH := hρ.1.isHermitian
  let e := Fintype.equivFin a
  refine ⟨Fintype.card a, fun j => hH.eigenvalues (e.symm j),
    fun j => (hH.eigenvectorBasis (e.symm j)).ofLp, ?_, ?_⟩
  · refine ⟨fun j => hρ.1.eigenvalues_nonneg (e.symm j), ?_, fun j => ?_⟩
    · rw [Equiv.sum_comp e.symm hH.eigenvalues]
      have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
      rw [hρ.2] at this
      simpa [Complex.re_sum] using this.symm
    · refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
      have hnorm : ‖hH.eigenvectorBasis (e.symm j)‖ = 1 :=
        hH.eigenvectorBasis.orthonormal.1 (e.symm j)
      have hinner : inner ℂ (hH.eigenvectorBasis (e.symm j)) (hH.eigenvectorBasis (e.symm j)) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
      simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa [dotProduct, mul_comm] using hinner
  · ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    rw [Equiv.sum_comp e.symm (fun i =>
      (hH.eigenvalues i : ℂ) * ((hH.eigenvectorBasis i).ofLp x * star ((hH.eigenvectorBasis i).ofLp y)))]
    have hspec := congr_fun (congr_fun hH.spectral_theorem x) y
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] at hspec
    rw [hspec]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum : ∑ k : a, (hH.eigenvectorUnitary : Matrix a a ℂ) x k *
        (if k = i then (hH.eigenvalues k : ℂ) else 0) =
        (hH.eigenvectorUnitary : Matrix a a ℂ) x i * (hH.eigenvalues i : ℂ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    have hcol : ∀ z, (hH.eigenvectorUnitary : Matrix a a ℂ) z i = (hH.eigenvectorBasis i).ofLp z :=
      fun z => rfl
    rw [hcol x, hcol y]
    ring

private lemma pow_Q1_le_P1_and_bdd {a2 b e : Type} [Fintype a2] [DecidableEq a2]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+) (c₀ : CtrlReg k e) (n : ℕ) :
    (((gadget V k).tensor (erasure (CtrlReg k e) c₀)).pow n).Q1 ≤
      (((gadget V k).tensor (erasure (CtrlReg k e) c₀)).pow n).P1 ∧
    (((gadget V k).tensor (erasure (CtrlReg k e) c₀)).pow n).P1 ≤
      (n : ℝ) * (Real.logb 2 (Fintype.card ((e × b) × (CtrlReg k e × Fin 2))) +
        Real.logb 2 (Fintype.card (CtrlReg k e × (Fin 2 × CtrlReg k e)))) := by
  let A1 := CtrlReg k e
  letI : DecidableEq (Fin n → (CtrlReg k e × a2) × A1) := Fintype.decidablePiFintype
  let T := (gadget V k).tensor (erasure A1 c₀)
  let Tn := T.pow n
  have hIso : ∀ ω : Tn.Ω, IsIsometry (Tn.iso ω) := fun ω =>
    isIsometry_isoPi fun i =>
      isIsometry_isoTensor (isIsometry_gadgetIso V hV k (ω i).1) (isIsometry_erasureIso A1 c₀)
  have hMeasIso : ∀ p q, Measurable fun ω : Tn.Ω => Tn.iso ω p q :=
    measurable_gadget_tensor_erasure_pow_iso V k c₀ n
  let B := (n : ℝ) * (Real.logb 2 (Fintype.card ((e × b) × (A1 × Fin 2))) +
      Real.logb 2 (Fintype.card (A1 × (Fin 2 × A1))))
  have hB_nonneg : 0 ≤ B := by
    have : Nonempty A1 := ⟨c₀⟩
    have : Nonempty (A1 × (Fin 2 × A1)) := ⟨(c₀, (0, c₀))⟩
    have h1 : 0 ≤ Real.logb 2 (Fintype.card ((e × b) × (A1 × Fin 2))) := by
      by_cases hb : Nonempty b
      · have : Nonempty e := ⟨(c₀ ⟨0, k.pos⟩).1⟩
        have : Nonempty ((e × b) × (A1 × Fin 2)) := ⟨((Classical.arbitrary e, Classical.arbitrary b), (c₀, 0))⟩
        exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
      · have : IsEmpty b := not_nonempty_iff.mp hb
        have : Fintype.card ((e × b) × (A1 × Fin 2)) = 0 := Fintype.card_eq_zero
        simp
    have h2 : 0 ≤ Real.logb 2 (Fintype.card (A1 × (Fin 2 × A1))) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
    exact mul_nonneg (Nat.cast_nonneg n) (add_nonneg h1 h2)
  have hIntOut : ∀ ρ, IsDensity ρ → Integrable (fun ω : Tn.Ω => entropy (Tn.out ω ρ)) Tn.μ :=
    fun ρ hρ =>
      integrable_entropy_of_isDensity (measurable_channelOf_of_measurable hMeasIso ρ)
        (fun ω => isDensity_channelOf (Tn.iso ω) (hIso ω) hρ)
  have hIntComp : ∀ ρ, IsDensity ρ → Integrable (fun ω : Tn.Ω => entropy (Tn.comp ω ρ)) Tn.μ :=
    fun ρ hρ =>
      integrable_entropy_of_isDensity (measurable_complOf_of_measurable hMeasIso ρ)
        (fun ω => isDensity_complOf (Tn.iso ω) (hIso ω) hρ)
  have hBound_ens : ∀ (m : ℕ) (p : Fin m → ℝ)
      (ρ : Fin m → Matrix (Fin n → (A1 × a2) × A1) (Fin n → (A1 × a2) × A1) ℂ),
      IsEnsemble p ρ → Tn.holevo p ρ - Tn.holevoComp p ρ ≤ B := by
    intro m p ρ he
    have havg := isDensity_ensemble_avg he
    have hpt_out : ∀ ω : Tn.Ω, holevoOp (Tn.out ω) p ρ ≤
        (n : ℝ) * Real.logb 2 (Fintype.card ((e × b) × (A1 × Fin 2))) := fun ω => by
      change entropy (channelOf (Tn.iso ω) (∑ i, (p i : ℂ) • ρ i)) -
          ∑ i, p i * entropy (channelOf (Tn.iso ω) (ρ i)) ≤ _
      have h1 := (entropy_bounds_of_density (isDensity_channelOf (Tn.iso ω) (hIso ω) havg)).2
      have h2 : 0 ≤ ∑ i, p i * entropy (channelOf (Tn.iso ω) (ρ i)) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (he.1 i)
          (entropy_bounds_of_density (isDensity_channelOf (Tn.iso ω) (hIso ω) (he.2.2 i))).1
      have hcard : Real.logb 2 (Fintype.card (Fin n → (e × b) × (A1 × Fin 2))) =
          (n : ℝ) * Real.logb 2 (Fintype.card ((e × b) × (A1 × Fin 2))) := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
      linarith
    have hpt_comp : ∀ ω : Tn.Ω,
        -((n : ℝ) * Real.logb 2 (Fintype.card (A1 × (Fin 2 × A1)))) ≤ holevoOp (Tn.comp ω) p ρ := fun ω => by
      change _ ≤ entropy (complOf (Tn.iso ω) (∑ i, (p i : ℂ) • ρ i)) -
          ∑ i, p i * entropy (complOf (Tn.iso ω) (ρ i))
      have h1 := (entropy_bounds_of_density (isDensity_complOf (Tn.iso ω) (hIso ω) havg)).1
      have hcard : Real.logb 2 (Fintype.card (Fin n → A1 × (Fin 2 × A1))) =
          (n : ℝ) * Real.logb 2 (Fintype.card (A1 × (Fin 2 × A1))) := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
      have h2 : ∑ i, p i * entropy (complOf (Tn.iso ω) (ρ i)) ≤
          (n : ℝ) * Real.logb 2 (Fintype.card (A1 × (Fin 2 × A1))) := by
        calc ∑ i, p i * entropy (complOf (Tn.iso ω) (ρ i))
            ≤ ∑ i, p i * ((n : ℝ) * Real.logb 2 (Fintype.card (A1 × (Fin 2 × A1)))) := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (he.1 i)
              rw [← hcard]
              exact (entropy_bounds_of_density (isDensity_complOf (Tn.iso ω) (hIso ω) (he.2.2 i))).2
          _ = (n : ℝ) * Real.logb 2 (Fintype.card (A1 × (Fin 2 × A1))) := by
              rw [← Finset.sum_mul, he.2.1, one_mul]
      linarith
    have hIntHOut : Integrable (fun ω : Tn.Ω => holevoOp (Tn.out ω) p ρ) Tn.μ :=
      (hIntOut _ havg).sub (integrable_finset_sum _ fun i _ => (hIntOut _ (he.2.2 i)).const_mul (p i))
    have hIntHComp : Integrable (fun ω : Tn.Ω => holevoOp (Tn.comp ω) p ρ) Tn.μ :=
      (hIntComp _ havg).sub (integrable_finset_sum _ fun i _ => (hIntComp _ (he.2.2 i)).const_mul (p i))
    have hprob : Tn.μ.real Set.univ = 1 := by rw [Measure.real, measure_univ]; simp
    have hO : Tn.holevo p ρ ≤ (n : ℝ) * Real.logb 2 (Fintype.card ((e × b) × (A1 × Fin 2))) := by
      unfold LChannel.holevo
      have := integral_mono hIntHOut (integrable_const _) hpt_out
      rwa [integral_const, smul_eq_mul, hprob, one_mul] at this
    have hC : -((n : ℝ) * Real.logb 2 (Fintype.card (A1 × (Fin 2 × A1)))) ≤ Tn.holevoComp p ρ := by
      unfold LChannel.holevoComp
      have := integral_mono (integrable_const _) hIntHComp hpt_comp
      rwa [integral_const, smul_eq_mul, hprob, one_mul] at this
    linarith
  have hBddP : BddAbove {v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ)
      (ρ : Fin m → Matrix (Fin n → (A1 × a2) × A1) (Fin n → (A1 × a2) × A1) ℂ),
      IsEnsemble p ρ ∧ v = Tn.holevo p ρ - Tn.holevoComp p ρ} := by
    refine ⟨B, ?_⟩
    rintro v ⟨m, p, ρ, he, rfl⟩
    exact hBound_ens m p ρ he
  have hP1_le : Tn.P1 ≤ B := by
    unfold LChannel.P1
    by_cases hne : ({v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ)
        (ρ : Fin m → Matrix (Fin n → (A1 × a2) × A1) (Fin n → (A1 × a2) × A1) ℂ),
        IsEnsemble p ρ ∧ v = Tn.holevo p ρ - Tn.holevoComp p ρ}).Nonempty
    · exact csSup_le hne fun v ⟨m, p, ρ, he, hv⟩ => hv ▸ hBound_ens m p ρ he
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact hB_nonneg
  have hQ1_le_P1 : Tn.Q1 ≤ Tn.P1 := by
    unfold LChannel.Q1 LChannel.P1
    by_cases hne : ({v : ℝ | ∃ ρ : Matrix (Fin n → (A1 × a2) × A1) (Fin n → (A1 × a2) × A1) ℂ,
        IsDensity ρ ∧ v = Tn.cohInfo ρ}).Nonempty
    · refine csSup_le hne ?_
      rintro v ⟨ρ, hρ, rfl⟩
      obtain ⟨m, p, v', he, havg⟩ := @spectral_ensemble _ _ (Classical.decEq _) _ hρ
      have hIntHOut : Integrable (fun ω : Tn.Ω => holevoOp (Tn.out ω) p (fun j => vecMulVec (v' j) (star (v' j)))) Tn.μ :=
        (hIntOut _ (isDensity_ensemble_avg he)).sub
          (integrable_finset_sum _ fun i _ => (hIntOut _ (he.2.2 i)).const_mul (p i))
      have hIntHComp : Integrable (fun ω : Tn.Ω => holevoOp (Tn.comp ω) p (fun j => vecMulVec (v' j) (star (v' j)))) Tn.μ :=
        (hIntComp _ (isDensity_ensemble_avg he)).sub
          (integrable_finset_sum _ fun i _ => (hIntComp _ (he.2.2 i)).const_mul (p i))
      have heq : Tn.cohInfo ρ = Tn.holevo p (fun j => vecMulVec (v' j) (star (v' j))) -
          Tn.holevoComp p (fun j => vecMulVec (v' j) (star (v' j))) := by
        unfold LChannel.cohInfo LChannel.holevo LChannel.holevoComp
        rw [← integral_sub hIntHOut hIntHComp]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        unfold holevoOp
        rw [havg]
        have hpure : ∀ j, entropy (Tn.out ω (vecMulVec (v' j) (star (v' j)))) =
            entropy (Tn.comp ω (vecMulVec (v' j) (star (v' j)))) := fun j =>
          entropy_pure_out_eq_comp (Tn.iso ω) (v' j)
        simp_rw [hpure]
        ring
      rw [heq]
      exact le_csSup hBddP ⟨m, p, fun j => vecMulVec (v' j) (star (v' j)), he, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      -- If no density exists on Fin n → (A1 × a2) × A1, P1 set is also empty
      have hPempty : {v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ)
          (ρ : Fin m → Matrix (Fin n → (A1 × a2) × A1) (Fin n → (A1 × a2) × A1) ℂ),
          IsEnsemble p ρ ∧ v = Tn.holevo p ρ - Tn.holevoComp p ρ} = ∅ := by
        ext v; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨m, p, ρ, he, _⟩
        exact hne ⟨Tn.cohInfo (∑ i, (p i : ℂ) • ρ i), _, isDensity_ensemble_avg he, rfl⟩
      rw [hPempty, Real.sSup_empty]
  exact ⟨hQ1_le_P1, hP1_le⟩

private lemma Q1_pow_one {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (T : LChannel a b) : (T.pow 1).Q1 = T.Q1 := by
  let ea : (Fin 1 → a) ≃ a := Equiv.funUnique (Fin 1) a
  let eb : (Fin 1 → b) ≃ b := Equiv.funUnique (Fin 1) b
  let eE : (Fin 1 → T.E) ≃ T.E := Equiv.funUnique (Fin 1) T.E
  have hcoh : ∀ (ρ : Matrix a a ℂ),
      (T.pow 1).cohInfo (ρ.submatrix ea ea) = T.cohInfo ρ := fun ρ => by
    unfold LChannel.cohInfo
    have hmp := MeasureTheory.measurePreserving_funUnique T.μ (Fin 1)
    have hpt : ∀ ω : (T.pow 1).Ω,
        entropy ((T.pow 1).out ω (ρ.submatrix ea ea)) -
          entropy ((T.pow 1).comp ω (ρ.submatrix ea ea)) =
        entropy (T.out (MeasurableEquiv.funUnique (Fin 1) T.Ω ω) ρ) -
          entropy (T.comp (MeasurableEquiv.funUnique (Fin 1) T.Ω ω) ρ) := fun ω => by
      have hout : (T.pow 1).out ω (ρ.submatrix ea ea) =
          (T.out (ω 0) ρ).submatrix eb eb := by
        ext i j
        change ∑ k : Fin 1 → T.E,
            ((isoPi fun m : Fin 1 => T.iso (ω m)) * ρ.submatrix ea ea *
              (isoPi fun m : Fin 1 => T.iso (ω m))ᴴ) (i, k) (j, k) =
          ∑ k : T.E, (T.iso (ω 0) * ρ * (T.iso (ω 0))ᴴ) (i 0, k) (j 0, k)
        rw [← Equiv.sum_comp eE.symm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi, Matrix.submatrix_apply,
          Fin.prod_univ_one]
        rw [← Equiv.sum_comp ea.symm]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [← Equiv.sum_comp ea.symm]
        refine Finset.sum_congr rfl fun x _ => by simp [ea, eE]
      have hcomp : (T.pow 1).comp ω (ρ.submatrix ea ea) =
          (T.comp (ω 0) ρ).submatrix eE eE := by
        ext i j
        change ∑ k : Fin 1 → b,
            ((isoPi fun m : Fin 1 => T.iso (ω m)) * ρ.submatrix ea ea *
              (isoPi fun m : Fin 1 => T.iso (ω m))ᴴ) (k, i) (k, j) =
          ∑ k : b, (T.iso (ω 0) * ρ * (T.iso (ω 0))ᴴ) (k, i 0) (k, j 0)
        rw [← Equiv.sum_comp eb.symm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi, Matrix.submatrix_apply,
          Fin.prod_univ_one]
        rw [← Equiv.sum_comp ea.symm]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [← Equiv.sum_comp ea.symm]
        refine Finset.sum_congr rfl fun x _ => by simp [ea, eb]
      have h1 : entropy ((T.pow 1).out ω (ρ.submatrix ea ea)) = entropy (T.out (ω 0) ρ) :=
        (congr_arg entropy hout).trans (entropy_submatrix eb (T.out (ω 0) ρ))
      have h2 : entropy ((T.pow 1).comp ω (ρ.submatrix ea ea)) = entropy (T.comp (ω 0) ρ) :=
        (congr_arg entropy hcomp).trans (entropy_submatrix eE (T.comp (ω 0) ρ))
      exact congrArg₂ (· - ·) h1 h2
    simp_rw [hpt]
    exact hmp.integral_comp' (g := fun ω => entropy (T.out ω ρ) - entropy (T.comp ω ρ))
  unfold LChannel.Q1
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ρ', hρ', rfl⟩
    let ρ := ρ'.submatrix ea.symm ea.symm
    have hρ : IsDensity ρ := by
      refine ⟨hρ'.1.submatrix ea.symm, ?_⟩
      change ∑ i : a, ρ' (ea.symm i) (ea.symm i) = 1
      rw [Equiv.sum_comp ea.symm fun k => ρ' k k]
      exact hρ'.2
    have hback : ρ.submatrix ea ea = ρ' := by ext i j; simp [ρ]
    exact ⟨ρ, hρ, by rw [← hcoh ρ, hback]⟩
  · rintro ⟨ρ, hρ, rfl⟩
    have hρ' : IsDensity (ρ.submatrix ea ea) := by
      refine ⟨hρ.1.submatrix ea, ?_⟩
      change ∑ i : Fin 1 → a, ρ (ea i) (ea i) = 1
      rw [Equiv.sum_comp ea fun k => ρ k k]
      exact hρ.2
    exact ⟨ρ.submatrix ea ea, hρ', (hcoh ρ).symm⟩

/-! ## Main theorem `eq_9` -/

theorem solution {a2 b e : Type} [Fintype a2] [DecidableEq a2] [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e] (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+)
    (c₀ : CtrlReg k e) :
    ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).capQ ≤
        ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).capP ∧
      QE (channelOf V) ≤ ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).capQ := by
  let A1 := CtrlReg k e
  have : Nonempty A1 := ⟨c₀⟩
  let T := (gadget V k).tensor (erasure A1 c₀)
  let B0 := Real.logb 2 (Fintype.card ((e × b) × (A1 × Fin 2))) +
      Real.logb 2 (Fintype.card (A1 × (Fin 2 × A1)))
  have hBddP : BddAbove {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = (T.pow n).P1 / n} := by
    refine ⟨B0, ?_⟩
    rintro v ⟨n, hn, rfl⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hle := (pow_Q1_le_P1_and_bdd V hV k c₀ n).2
    rw [div_le_iff₀ hn']
    linarith
  have hBddQ : BddAbove {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = (T.pow n).Q1 / n} := by
    refine ⟨B0, ?_⟩
    rintro v ⟨n, hn, rfl⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 := (pow_Q1_le_P1_and_bdd V hV k c₀ n).1
    have h2 := (pow_Q1_le_P1_and_bdd V hV k c₀ n).2
    rw [div_le_iff₀ hn']
    linarith
  constructor
  · -- T.capQ ≤ T.capP
    unfold LChannel.capQ LChannel.capP
    refine csSup_le ⟨(T.pow 1).Q1 / (1 : ℕ), 1, le_rfl, rfl⟩ ?_
    rintro v ⟨n, hn, rfl⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hle : (T.pow n).Q1 / n ≤ (T.pow n).P1 / n :=
      div_le_div_of_nonneg_right (pow_Q1_le_P1_and_bdd V hV k c₀ n).1 hn'.le
    exact hle.trans (le_csSup hBddP ⟨n, hn, rfl⟩)
  · -- QE (channelOf V) ≤ T.capQ
    unfold QE
    by_cases hne : ({v : ℝ | ∃ ρ : Matrix a2 a2 ℂ,
        IsDensity ρ ∧ v = mutualInfoChannel (channelOf V) ρ / 2}).Nonempty
    · refine csSup_le hne ?_
      rintro v ⟨ρ, hρ, rfl⟩
      have hic := (PrivCapNonAdd.ic_identity V hV k c₀ ρ hρ).2.2.2
      have hσ : IsDensity (maxEntInput (a1 := A1) ρ) := isDensity_maxEntInput hρ
      have hBddQ1 : BddAbove {v : ℝ | ∃ σ : Matrix ((A1 × a2) × A1) ((A1 × a2) × A1) ℂ,
          IsDensity σ ∧ v = T.cohInfo σ} := by
        refine ⟨B0, ?_⟩
        rintro w ⟨σ, hσ', rfl⟩
        have hIsoT : ∀ ω : T.Ω, IsIsometry (T.iso ω) := fun ω =>
          isIsometry_isoTensor (isIsometry_gadgetIso V hV k ω.1) (isIsometry_erasureIso A1 c₀)
        have hMeasT : ∀ p q, Measurable fun ω : T.Ω => T.iso ω p q :=
          measurable_gadget_tensor_erasure_iso V k c₀
        have hIntOut : Integrable (fun ω : T.Ω => entropy (T.out ω σ)) T.μ :=
          integrable_entropy_of_isDensity (measurable_channelOf_of_measurable hMeasT σ)
            (fun ω => isDensity_channelOf (T.iso ω) (hIsoT ω) hσ')
        have hIntComp : Integrable (fun ω : T.Ω => entropy (T.comp ω σ)) T.μ :=
          integrable_entropy_of_isDensity (measurable_complOf_of_measurable hMeasT σ)
            (fun ω => isDensity_complOf (T.iso ω) (hIsoT ω) hσ')
        have hpt : ∀ ω : T.Ω, entropy (T.out ω σ) - entropy (T.comp ω σ) ≤ B0 := fun ω => by
          change entropy (channelOf (T.iso ω) σ) - entropy (complOf (T.iso ω) σ) ≤ B0
          have ho := (entropy_bounds_of_density (isDensity_channelOf (T.iso ω) (hIsoT ω) hσ')).2
          have hc := (entropy_bounds_of_density (isDensity_complOf (T.iso ω) (hIsoT ω) hσ')).1
          have h2nn : 0 ≤ Real.logb 2 (Fintype.card (A1 × (Fin 2 × A1))) := by
            have : Nonempty (A1 × (Fin 2 × A1)) := ⟨(c₀, (0, c₀))⟩
            exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
          linarith
        have hprob : T.μ.real Set.univ = 1 := by rw [Measure.real, measure_univ]; simp
        have hle := integral_mono (hIntOut.sub hIntComp) (integrable_const B0) hpt
        rwa [integral_const, smul_eq_mul, hprob, one_mul] at hle
      have hleQ1 : mutualInfoChannel (channelOf V) ρ / 2 ≤ T.Q1 := by
        rw [← hic]
        exact le_csSup hBddQ1 ⟨maxEntInput ρ, hσ, rfl⟩
      have hQ1_le_capQ : T.Q1 ≤ T.capQ := by
        have h1 : T.Q1 = (T.pow 1).Q1 / (1 : ℕ) := by rw [Q1_pow_one]; simp
        rw [h1]
        exact le_csSup hBddQ ⟨1, le_rfl, rfl⟩
      exact hleQ1.trans hQ1_le_capQ
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      -- If a2 is empty, every (T.pow n).Q1 = 0, so T.capQ = 0
      have hQ1_0 : ∀ n : ℕ, 1 ≤ n → (T.pow n).Q1 = 0 := fun n hn => by
        unfold LChannel.Q1
        have hemp : {v : ℝ | ∃ σ : Matrix (Fin n → (A1 × a2) × A1) (Fin n → (A1 × a2) × A1) ℂ,
            IsDensity σ ∧ v = (T.pow n).cohInfo σ} = ∅ := by
          ext w; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨σ, hσ, _⟩
          have hne_idx : Nonempty (Fin n → (A1 × a2) × A1) := by
            by_contra hem
            haveI : IsEmpty (Fin n → (A1 × a2) × A1) := not_nonempty_iff.mp hem
            have htr := hσ.2
            simp [Matrix.trace] at htr
          obtain ⟨f⟩ := hne_idx
          let x0 : a2 := (f ⟨0, by omega⟩).1.2
          let v0 : a2 → ℂ := fun x => if x = x0 then 1 else 0
          have hρ0 : IsDensity (vecMulVec v0 (star v0)) :=
            ⟨Matrix.posSemidef_vecMulVec_self_star v0, by simp [Matrix.trace, Matrix.diag, vecMulVec, v0]⟩
          exact hne ⟨mutualInfoChannel (channelOf V) (vecMulVec v0 (star v0)) / 2, _, hρ0, rfl⟩
        rw [hemp, Real.sSup_empty]
      have hset : {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = (T.pow n).Q1 / n} = {0} := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, hn, rfl⟩; rw [hQ1_0 n hn, zero_div]
        · rintro rfl; exact ⟨1, le_rfl, by rw [hQ1_0 1 le_rfl, zero_div]⟩
      unfold LChannel.capQ
      rw [hset, csSup_singleton]
