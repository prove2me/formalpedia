-- Prove2me | solution 1 for EquivMapsEnt.Detect.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:07:26.640629+00:00
-- url     : https://prove2.me/submissions/4ec4ac08-30eb-4496-896b-217ad1fcdb44

import Definitions.hex_b7.hex_f7.Def_EquivMapsEnt_Detect_Lift
open MeasureTheory
open scoped Matrix ComplexOrder Kronecker Pointwise
namespace EquivMapsEnt.Detect


theorem unitary_entry_le (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ) (i j : Fin n) :
    ‖(U : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  have := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at this
  have h2 : ‖(U : Matrix (Fin n) (Fin n) ℂ) i j‖^2 ≤ 1 := by
    have : (∑ k, Complex.normSq ((U : Matrix (Fin n) (Fin n) ℂ) k j) : ℝ) = 1 := by
      have := congrArg Complex.re this
      simpa [Complex.normSq_apply, mul_comm, sq] using this
    have hle : Complex.normSq ((U : Matrix (Fin n) (Fin n) ℂ) i j) ≤ ∑ k, Complex.normSq ((U : Matrix (Fin n) (Fin n) ℂ) k j) :=
      Finset.single_le_sum (f := fun k => Complex.normSq ((U : Matrix (Fin n) (Fin n) ℂ) k j))
        (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [Complex.normSq_eq_norm_sq] at hle
    linarith
  nlinarith [norm_nonneg ((U : Matrix (Fin n) (Fin n) ℂ) i j)]

instance unitaryCompact (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  rw [← isCompact_univ_iff]
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have hc : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0:ℂ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  refine hc.of_isClosed_subset ?_ ?_
  · have : (Subtype.val '' (Set.univ : Set (Matrix.unitaryGroup (Fin n) ℂ))) = {A : Matrix (Fin n) (Fin n) ℂ | star A * A = 1} := by
      ext A; simp [Matrix.mem_unitaryGroup_iff']
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const
  · rintro _ ⟨U, -, rfl⟩
    intro i _ j _
    simpa using unitary_entry_le n U i j


abbrev Gp (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ
abbrev EE (N : ℕ) := EuclideanSpace ℂ (Fin N)

section pairing
variable {n N : ℕ} (μ : Measure (Gp n)) [IsFiniteMeasure μ]

/-- generic pairing -/
noncomputable def pair (A : Gp n → EE N →L[ℂ] EE N) (ψ χ : LiftSpace n N μ) : ℂ :=
  ∫ U, inner ℂ (ψ.1 U) (A U (χ.1 U)) ∂μ

variable {μ}

lemma pair_integrable {A : Gp n → EE N →L[ℂ] EE N} (hA : Continuous A) {C : ℝ}
    (hC : ∀ U, ‖A U‖ ≤ C) (ψ χ : LiftSpace n N μ) :
    Integrable (fun U => inner ℂ (ψ.1 U) (A U (χ.1 U))) μ := by
  have h1 : MemLp (fun U => ‖ψ.1 U‖) 2 μ := (Lp.memLp ψ).norm
  have h2 : MemLp (fun U => ‖χ.1 U‖) 2 μ := (Lp.memLp χ).norm
  have h3 : Integrable (fun U => C * (‖ψ.1 U‖ * ‖χ.1 U‖)) μ :=
    (MemLp.integrable_mul h1 h2).const_mul C
  refine h3.mono' ?_ ?_
  · exact (Lp.aestronglyMeasurable ψ).inner
      (Continuous.comp_aestronglyMeasurable₂ (g := fun (T : EE N →L[ℂ] EE N) (x : EE N) => T x) (continuous_fst.clm_apply continuous_snd) hA.aestronglyMeasurable (Lp.aestronglyMeasurable χ))
  · refine Filter.Eventually.of_forall fun U => ?_
    calc ‖inner ℂ (ψ.1 U) (A U (χ.1 U))‖ ≤ ‖ψ.1 U‖ * ‖A U (χ.1 U)‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ.1 U‖ * (‖A U‖ * ‖χ.1 U‖) := by gcongr; exact (A U).le_opNorm _
      _ ≤ ‖ψ.1 U‖ * (C * ‖χ.1 U‖) := by gcongr; exact hC U
      _ = C * (‖ψ.1 U‖ * ‖χ.1 U‖) := by ring

lemma pair_add_left {A : Gp n → EE N →L[ℂ] EE N} (hA : Continuous A) {C : ℝ}
    (hC : ∀ U, ‖A U‖ ≤ C) (ψ₁ ψ₂ χ : LiftSpace n N μ) :
    pair μ A (ψ₁ + ψ₂) χ = pair μ A ψ₁ χ + pair μ A ψ₂ χ := by
  unfold pair
  rw [← integral_add (pair_integrable hA hC ψ₁ χ) (pair_integrable hA hC ψ₂ χ)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with U hU
  simp only [hU, Pi.add_apply, inner_add_left]

lemma pair_smul_left (A : Gp n → EE N →L[ℂ] EE N) (c : ℂ) (ψ χ : LiftSpace n N μ) :
    pair μ A (c • ψ) χ = (starRingEnd ℂ) c * pair μ A ψ χ := by
  unfold pair
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c ψ] with U hU
  simp only [hU, Pi.smul_apply, inner_smul_left]

lemma pair_add_right {A : Gp n → EE N →L[ℂ] EE N} (hA : Continuous A) {C : ℝ}
    (hC : ∀ U, ‖A U‖ ≤ C) (ψ χ₁ χ₂ : LiftSpace n N μ) :
    pair μ A ψ (χ₁ + χ₂) = pair μ A ψ χ₁ + pair μ A ψ χ₂ := by
  unfold pair
  rw [← integral_add (pair_integrable hA hC ψ χ₁) (pair_integrable hA hC ψ χ₂)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add χ₁ χ₂] with U hU
  simp only [hU, Pi.add_apply, map_add, inner_add_right]

lemma pair_smul_right (A : Gp n → EE N →L[ℂ] EE N) (c : ℂ) (ψ χ : LiftSpace n N μ) :
    pair μ A ψ (c • χ) = c * pair μ A ψ χ := by
  unfold pair
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c χ] with U hU
  simp only [hU, Pi.smul_apply, map_smul, inner_smul_right]

lemma pair_bound {A : Gp n → EE N →L[ℂ] EE N} (hA : Continuous A) {C : ℝ}
    (hC : ∀ U, ‖A U‖ ≤ C) (ψ χ : LiftSpace n N μ) :
    ‖pair μ A ψ χ‖ ≤ C * (‖ψ‖ * ‖χ‖) := by
  have h1 : MemLp (fun U => ‖ψ U‖) 2 μ := (Lp.memLp ψ).norm
  have h2 : MemLp (fun U => ‖χ U‖) 2 μ := (Lp.memLp χ).norm
  have hint := h1.integrable_mul h2
  have hn : ‖pair μ A ψ χ‖ ≤ ∫ U, C * (‖ψ U‖ * ‖χ U‖) ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono (pair_integrable hA hC ψ χ).norm (hint.const_mul C) fun U => ?_
    calc ‖inner ℂ (ψ U) (A U (χ U))‖ ≤ ‖ψ U‖ * ‖A U (χ U)‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ U‖ * (‖A U‖ * ‖χ U‖) := by gcongr; exact (A U).le_opNorm _
      _ ≤ ‖ψ U‖ * (C * ‖χ U‖) := by gcongr; exact hC U
      _ = C * (‖ψ U‖ * ‖χ U‖) := by ring
  refine hn.trans ?_
  rw [integral_const_mul]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  gcongr
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2) (by
      constructor <;> norm_num) (f := fun U => ‖ψ U‖) (g := fun U => ‖χ U‖)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall fun _ => norm_nonneg _) (by simpa using h1) (by simpa using h2)
  have e1 : (∫ U, ‖ψ U‖ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) = ‖ψ‖ := by
    rw [Lp.norm_def, (Lp.memLp ψ).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    rw [ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have e2 : (∫ U, ‖χ U‖ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) = ‖χ‖ := by
    rw [Lp.norm_def, (Lp.memLp χ).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    rw [ENNReal.toReal_ofReal (by positivity)]
    norm_num
  rw [e1, e2] at hh
  exact hh
end pairing

lemma posSemidef_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : ∀ x : ι → ℂ, 0 ≤ star x ⬝ᵥ (M *ᵥ x)) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ h
  rw [Matrix.isHermitian_iff_isSymmetric, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have key : inner ℂ v (Matrix.toEuclideanLin M v) = star (WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v) := by
    simp [Matrix.toEuclideanLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [← inner_conj_symm (Matrix.toEuclideanLin M v) v, key]
  obtain ⟨h1, h2⟩ := (Complex.nonneg_iff.mp (h (WithLp.ofLp v)))
  apply Complex.ext <;> simp [← h2]

section lift
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)

noncomputable def Aop (X : Matrix (Fin n) (Fin n) ℂ) (U : Gp n) : EE N →L[ℂ] EE N :=
  LinearMap.toContinuousLinearMap
    ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin)

lemma Aop_cont (X : Matrix (Fin n) (Fin n) ℂ) : Continuous (Aop φ X) := by
  let P : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (EE N →L[ℂ] EE N) :=
    (LinearMap.toContinuousLinearMap.toLinearMap) ∘ₗ
      ((Matrix.toEuclideanLin (n := Fin N) (m := Fin N)).toLinearMap) ∘ₗ φ
  have hP : Continuous P := LinearMap.continuous_of_finiteDimensional P
  have : Aop φ X = fun U : Gp n => P (star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ)) := rfl
  rw [this]
  refine hP.comp ?_
  have h1 : Continuous (fun U : Gp n => (U : Matrix (Fin n) (Fin n) ℂ)) := continuous_subtype_val
  exact ((h1.star).mul continuous_const).mul h1

lemma Aop_bound (X : Matrix (Fin n) (Fin n) ℂ) : ∃ C : ℝ, ∀ U, ‖Aop φ X U‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := Aop φ X)
    (Aop_cont φ X).continuousOn
  exact ⟨C, fun U => hC U (Set.mem_univ _)⟩

lemma liftForm_eq_pair (μ : Measure (Gp n)) [IsFiniteMeasure μ] (X : Matrix (Fin n) (Fin n) ℂ)
    (ψ χ : LiftSpace n N μ) : liftForm φ μ X ψ χ = pair μ (Aop φ X) ψ χ := rfl

variable (μ : Measure (Gp n)) [IsFiniteMeasure μ]


section forms
variable (μ : Measure (Gp n)) [IsFiniteMeasure μ]

lemma liftForm_add_left (X : Matrix (Fin n) (Fin n) ℂ) (ψ₁ ψ₂ χ : LiftSpace n N μ) :
    liftForm φ μ X (ψ₁ + ψ₂) χ = liftForm φ μ X ψ₁ χ + liftForm φ μ X ψ₂ χ :=
  pair_add_left (Aop_cont φ X) (Classical.choose_spec (Aop_bound φ X)) ψ₁ ψ₂ χ

lemma liftForm_smul_left (X : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (ψ χ : LiftSpace n N μ) :
    liftForm φ μ X (c • ψ) χ = (starRingEnd ℂ) c * liftForm φ μ X ψ χ :=
  pair_smul_left (Aop φ X) c ψ χ

lemma liftForm_add_right (X : Matrix (Fin n) (Fin n) ℂ) (ψ χ₁ χ₂ : LiftSpace n N μ) :
    liftForm φ μ X ψ (χ₁ + χ₂) = liftForm φ μ X ψ χ₁ + liftForm φ μ X ψ χ₂ :=
  pair_add_right (Aop_cont φ X) (Classical.choose_spec (Aop_bound φ X)) ψ χ₁ χ₂

lemma liftForm_smul_right (X : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (ψ χ : LiftSpace n N μ) :
    liftForm φ μ X ψ (c • χ) = c * liftForm φ μ X ψ χ :=
  pair_smul_right (Aop φ X) c ψ χ

lemma liftForm_zero_left (X : Matrix (Fin n) (Fin n) ℂ) (χ : LiftSpace n N μ) :
    liftForm φ μ X 0 χ = 0 := by
  have := liftForm_smul_left φ μ X 0 (0 : LiftSpace n N μ) χ
  simpa using this

lemma liftForm_zero_right (X : Matrix (Fin n) (Fin n) ℂ) (χ : LiftSpace n N μ) :
    liftForm φ μ X χ 0 = 0 := by
  have := liftForm_smul_right φ μ X 0 χ (0 : LiftSpace n N μ)
  simpa using this

lemma liftForm_sum_left {κ : Type*} (s : Finset κ) (X : Matrix (Fin n) (Fin n) ℂ)
    (c : κ → ℂ) (u : κ → LiftSpace n N μ) (χ : LiftSpace n N μ) :
    liftForm φ μ X (∑ k ∈ s, c k • u k) χ = ∑ k ∈ s, (starRingEnd ℂ) (c k) * liftForm φ μ X (u k) χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftForm_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, liftForm_add_left, ih, liftForm_smul_left]

lemma liftForm_sum_right {κ : Type*} (s : Finset κ) (X : Matrix (Fin n) (Fin n) ℂ)
    (c : κ → ℂ) (u : κ → LiftSpace n N μ) (ψ : LiftSpace n N μ) :
    liftForm φ μ X ψ (∑ k ∈ s, c k • u k) = ∑ k ∈ s, c k * liftForm φ μ X ψ (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftForm_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, liftForm_add_right, ih, liftForm_smul_right]

end forms

lemma liftForm_bound (X : Matrix (Fin n) (Fin n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ χ : LiftSpace n N μ, ‖liftForm φ μ X ψ χ‖ ≤ C * (‖ψ‖ * ‖χ‖) := by
  obtain ⟨C, hC⟩ := Aop_bound φ X
  exact ⟨C, (norm_nonneg _).trans (hC 1), fun ψ χ => pair_bound (Aop_cont φ X) hC ψ χ⟩


section charK
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Gp n)) [IsFiniteMeasure μ] (m : ℕ)

noncomputable def formSum (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (ξ : Fin m → LiftSpace n N μ) : ℂ :=
  ∑ i, ∑ j, liftForm φ μ (block ρ i j) (ξ i) (ξ j)

def QK (K : Submodule ℂ (LiftSpace n N μ)) (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Prop :=
  ∀ ξ : Fin m → LiftSpace n N μ, (∀ i, ξ i ∈ K) → 0 ≤ formSum φ μ m ρ ξ

variable {m} {d : ℕ}

lemma formSum_expand (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (e : Fin d → LiftSpace n N μ)
    (c : Fin m × Fin d → ℂ) :
    formSum φ μ m ρ (fun i => ∑ k, c (i, k) • e k) =
      star c ⬝ᵥ ((Matrix.of fun p q : Fin m × Fin d =>
        liftForm φ μ (block ρ p.1 q.1) (e p.2) (e q.2)) *ᵥ c) := by
  unfold formSum
  simp only [liftForm_sum_left, liftForm_sum_right, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Complex.star_def]
  ring

lemma char_QK (K : Submodule ℂ (LiftSpace n N μ)) (b : OrthonormalBasis (Fin d) ℂ K)
    (Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hΨ : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin d),
        Ψ X i j = liftForm φ μ X (b i : LiftSpace n N μ) (b j : LiftSpace n N μ))
    (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    (QAlgorithms.idTensorSuperop (R := Fin m) (⇑Ψ) ρ).PosSemidef ↔ QK φ μ m K ρ := by
  have hM : QAlgorithms.idTensorSuperop (R := Fin m) (⇑Ψ) ρ =
      (Matrix.of fun p q : Fin m × Fin d =>
        liftForm φ μ (block ρ p.1 q.1) ((b p.2 : K) : LiftSpace n N μ) ((b q.2 : K) : LiftSpace n N μ)) := by
    ext p q
    simp only [QAlgorithms.idTensorSuperop, Matrix.of_apply]
    exact hΨ _ _ _
  rw [hM]
  constructor
  · intro hP ξ hξ
    let c : Fin m × Fin d → ℂ := fun p => b.repr ⟨ξ p.1, hξ p.1⟩ p.2
    have : ξ = fun i => ∑ k, c (i, k) • ((b k : K) : LiftSpace n N μ) := by
      funext i
      have := congrArg (fun x : K => (x : LiftSpace n N μ)) (b.sum_repr ⟨ξ i, hξ i⟩)
      simpa [c] using this.symm
    rw [this]
    unfold QK at *
    show 0 ≤ formSum φ μ m ρ (fun i => ∑ k, c (i, k) • ((b k : K) : LiftSpace n N μ))
    rw [formSum_expand]
    exact hP.dotProduct_mulVec_nonneg c
  · intro hQ
    classical
    refine posSemidef_of_forall _ fun c => ?_
    have := hQ (fun i => ∑ k, c (i, k) • ((b k : K) : LiftSpace n N μ)) (fun i =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (b k).2)
    rwa [formSum_expand] at this
end charK
end lift



section pad
variable {n : ℕ} (d p : ℕ)

def padP (d p : ℕ) : Matrix (Fin (d + p)) (Fin d) ℂ :=
  Matrix.of fun i a => if i = Fin.castAdd p a then 1 else 0

lemma padP_conjTranspose_mul : (padP d p)ᴴ * padP d p = 1 := by
  ext a b
  simp [padP, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.castAdd_inj, eq_comm]

noncomputable def padMap {d : ℕ} (p : ℕ) (Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin (d + p)) (Fin (d + p)) ℂ where
  toFun X := padP d p * Ψ X * (padP d p)ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

lemma padMap_apply {d : ℕ} (p : ℕ) (Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) (X) :
    padMap p Ψ X = padP d p * Ψ X * (padP d p)ᴴ := rfl

/-- the complementary projector -/
noncomputable def padQ (d p : ℕ) : Matrix (Fin (d + p)) (Fin (d + p)) ℂ := 1 - padP d p * (padP d p)ᴴ

lemma padQ_P : padQ d p * padP d p = 0 := by
  unfold padQ
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, padP_conjTranspose_mul, Matrix.mul_one, sub_self]

lemma P_padQ : (padP d p)ᴴ * padQ d p = 0 := by
  unfold padQ
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, padP_conjTranspose_mul, Matrix.one_mul, sub_self]

lemma padQ_herm : (padQ d p)ᴴ = padQ d p := by
  unfold padQ
  simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma padQ_sq : padQ d p * padQ d p = padQ d p := by
  have : padQ d p * padQ d p = padQ d p * (1 - padP d p * (padP d p)ᴴ) := rfl
  rw [this, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, padQ_P, Matrix.zero_mul, sub_zero]

lemma pad_equiv {d : ℕ} (p : ℕ) (Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ V ∈ Matrix.unitaryGroup (Fin d) ℂ,
      ∀ X, Ψ (U * X * star U) = V * Ψ X * star V) :
    ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ V ∈ Matrix.unitaryGroup (Fin (d + p)) ℂ,
      ∀ X, padMap p Ψ (U * X * star U) = V * padMap p Ψ X * star V := by
  intro U hU
  obtain ⟨V, hV, hVX⟩ := h U hU
  refine ⟨padP d p * V * (padP d p)ᴴ + padQ d p, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    have hV' := Matrix.mem_unitaryGroup_iff'.mp hV
    have hstar : star (padP d p * V * (padP d p)ᴴ + padQ d p) =
        padP d p * Vᴴ * (padP d p)ᴴ + padQ d p := by
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, padQ_herm, Matrix.mul_assoc]
    rw [hstar]
    rw [Matrix.star_eq_conjTranspose] at hV'
    have e1 : padP d p * Vᴴ * (padP d p)ᴴ * (padP d p * V * (padP d p)ᴴ) =
        padP d p * (Vᴴ * V) * (padP d p)ᴴ := by
      calc _ = padP d p * Vᴴ * ((padP d p)ᴴ * padP d p) * V * (padP d p)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [padP_conjTranspose_mul]; simp [Matrix.mul_assoc]
    have e2 : padP d p * Vᴴ * (padP d p)ᴴ * padQ d p = 0 := by
      rw [Matrix.mul_assoc, P_padQ, Matrix.mul_zero]
    have e3 : padQ d p * (padP d p * V * (padP d p)ᴴ) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, padQ_P, Matrix.zero_mul, Matrix.zero_mul]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e1, e2, e3, padQ_sq, hV', Matrix.mul_one, padQ]
    abel
  · intro X
    simp only [padMap_apply, hVX]
    have hVP : (padP d p * V * (padP d p)ᴴ + padQ d p) * padP d p = padP d p * V := by
      rw [Matrix.add_mul, padQ_P, add_zero, Matrix.mul_assoc, Matrix.mul_assoc, padP_conjTranspose_mul, Matrix.mul_one]
    have hPV : (padP d p)ᴴ * star (padP d p * V * (padP d p)ᴴ + padQ d p) = Vᴴ * (padP d p)ᴴ := by
      rw [Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_mul, hVP, Matrix.conjTranspose_mul]
    calc padP d p * (V * Ψ X * star V) * (padP d p)ᴴ
        = (padP d p * V) * Ψ X * (Vᴴ * (padP d p)ᴴ) := by
          simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = ((padP d p * V * (padP d p)ᴴ + padQ d p) * padP d p) * Ψ X *
            ((padP d p)ᴴ * star (padP d p * V * (padP d p)ᴴ + padQ d p)) := by rw [hVP, hPV]
      _ = _ := by simp only [Matrix.mul_assoc]

noncomputable def padR (m d p : ℕ) : Matrix (Fin m × Fin (d + p)) (Fin m × Fin d) ℂ :=
  (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ padP d p

lemma padR_mul (m : ℕ) : (padR m d p)ᴴ * padR m d p = 1 := by
  unfold padR
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, padP_conjTranspose_mul]
  simp

lemma idTensor_pad (Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (m : ℕ) (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    QAlgorithms.idTensorSuperop (R := Fin m) (⇑(padMap p Ψ)) ρ =
      padR m d p * QAlgorithms.idTensorSuperop (R := Fin m) (⇑Ψ) ρ * (padR m d p)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [QAlgorithms.idTensorSuperop, padMap_apply, Matrix.of_apply, Matrix.mul_apply, padR,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp [Finset.sum_mul, mul_assoc, apply_ite, ite_mul]

lemma pad_psd_iff (Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (m : ℕ) (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    (QAlgorithms.idTensorSuperop (R := Fin m) (⇑(padMap p Ψ)) ρ).PosSemidef ↔
      (QAlgorithms.idTensorSuperop (R := Fin m) (⇑Ψ) ρ).PosSemidef := by
  rw [idTensor_pad]
  set M := QAlgorithms.idTensorSuperop (R := Fin m) (⇑Ψ) ρ
  constructor
  · intro h
    have h2 := h.conjTranspose_mul_mul_same (padR m d p)
    have e : (padR m d p)ᴴ * (padR m d p * M * (padR m d p)ᴴ) * padR m d p = M := by
      calc _ = ((padR m d p)ᴴ * padR m d p) * M * ((padR m d p)ᴴ * padR m d p) := by
            simp only [Matrix.mul_assoc]
        _ = M := by rw [padR_mul]; simp
    rwa [e] at h2
  · intro h
    have h2 := h.conjTranspose_mul_mul_same (padR m d p)ᴴ
    simpa using h2
end pad



section poly
variable (n : ℕ)

/-- coordinate functions -/
def zf (i j : Fin n) : C(Gp n, ℂ) :=
  ⟨fun U => (U : Matrix (Fin n) (Fin n) ℂ) i j,
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)⟩

def genSet : Set C(Gp n, ℂ) := insert 1 (Set.range (fun p : Fin n × Fin n => zf n p.1 p.2) ∪
  star (Set.range (fun p : Fin n × Fin n => zf n p.1 p.2)))

lemma genSet_finite : (genSet n).Finite :=
  Set.Finite.insert _ ((Set.finite_range _).union ((Set.finite_range _).preimage (star_injective.injOn)) )

noncomputable def Sm : Submodule ℂ C(Gp n, ℂ) := Submodule.span ℂ (genSet n)

noncomputable def Vp (a : ℕ) : Submodule ℂ C(Gp n, ℂ) := Sm n ^ a

lemma set_pow_finite {α : Type*} [Monoid α] {s : Set α} (hs : s.Finite) (a : ℕ) : (s ^ a).Finite := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; exact ih.mul hs

lemma span_pow_eq {A : Type*} [CommRing A] [Algebra ℂ A] (s : Set A) (a : ℕ) :
    (Submodule.span ℂ s) ^ a = Submodule.span ℂ (s ^ a) := by
  induction a with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span, Set.singleton_one.symm]
  | succ a ih => rw [Submodule.pow_succ, ih, Submodule.span_mul_span, pow_succ]

instance Vp_fd (a : ℕ) : FiniteDimensional ℂ (Vp n a) := by
  unfold Vp Sm
  rw [span_pow_eq]
  exact FiniteDimensional.span_of_finite ℂ (set_pow_finite (genSet_finite n) a)

lemma one_le_Sm : (1 : Submodule ℂ C(Gp n, ℂ)) ≤ Sm n := by
  rw [Submodule.one_eq_span, Submodule.span_le]
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact Submodule.subset_span (Set.mem_insert _ _)

lemma Vp_mono : Monotone (Vp n) := by
  refine monotone_nat_of_le_succ fun a => ?_
  unfold Vp
  rw [Submodule.pow_succ]
  calc Sm n ^ a = Sm n ^ a * 1 := (Submodule.mul_one _).symm
    _ ≤ Sm n ^ a * Sm n := mul_le_mul' le_rfl (one_le_Sm n)


/-- translation by `W⁻¹` on continuous functions -/
noncomputable def tau (W : Gp n) : C(Gp n, ℂ) →ₐ[ℂ] C(Gp n, ℂ) :=
  ContinuousMap.compRightAlgHom ℂ ℂ ⟨fun U : Gp n => W⁻¹ * U, continuous_const.mul continuous_id⟩

lemma tau_apply (W : Gp n) (f : C(Gp n, ℂ)) (U : Gp n) : tau n W f U = f (W⁻¹ * U) := rfl

lemma one_mem_gen : (1 : C(Gp n, ℂ)) ∈ genSet n := Set.mem_insert _ _
lemma zf_mem_gen (i j : Fin n) : zf n i j ∈ genSet n :=
  Set.mem_insert_of_mem _ (Or.inl ⟨(i, j), rfl⟩)
lemma star_zf_mem_gen (i j : Fin n) : star (zf n i j) ∈ genSet n :=
  Set.mem_insert_of_mem _ (Or.inr (by rw [Set.mem_star, star_star]; exact ⟨(i, j), rfl⟩))

lemma tau_Sm (W : Gp n) : (Sm n).map (tau n W).toLinearMap ≤ Sm n := by
  rw [Sm, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have hmem : ∀ g ∈ genSet n, g ∈ Sm n := fun g hg => Submodule.subset_span hg
  rcases hf with rfl | hf | hf
  · simp only [AlgHom.toLinearMap_apply, map_one]; exact hmem 1 (one_mem_gen n)
  · obtain ⟨⟨i, j⟩, rfl⟩ := hf
    have : tau n W (zf n i j) = ∑ k, ((W⁻¹ : Gp n) : Matrix (Fin n) (Fin n) ℂ) i k • zf n k j := by
      ext U
      simp [tau_apply, zf, Matrix.mul_apply]
    simp only [AlgHom.toLinearMap_apply, this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmem _ (zf_mem_gen n k j))
  · have hs : star f ∈ Set.range (fun p : Fin n × Fin n => zf n p.1 p.2) := hf
    obtain ⟨⟨i, j⟩, hij⟩ := hs
    have hf' : f = star (zf n i j) := by
      have : star (star f) = star (zf n i j) := by rw [← hij]
      simpa using this
    subst hf'
    have : tau n W (star (zf n i j)) =
        ∑ k, star (((W⁻¹ : Gp n) : Matrix (Fin n) (Fin n) ℂ) i k) • star (zf n k j) := by
      ext U
      simp [tau_apply, zf, Matrix.mul_apply]
    simp only [AlgHom.toLinearMap_apply, this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmem _ (star_zf_mem_gen n k j))

lemma tau_Vp (W : Gp n) (a : ℕ) : (Vp n a).map (tau n W).toLinearMap ≤ Vp n a := by
  unfold Vp
  rw [Submodule.map_pow]
  exact pow_le_pow_left' (tau_Sm n W) a


lemma poly_dense (f : C(Gp n, ℂ)) :
    f ∈ closure ((⨆ a, Vp n a : Submodule ℂ C(Gp n, ℂ)) : Set C(Gp n, ℂ)) := by
  set Z : Set C(Gp n, ℂ) := Set.range (fun p : Fin n × Fin n => zf n p.1 p.2) with hZ
  let A : StarSubalgebra ℂ C(Gp n, ℂ) := StarAlgebra.adjoin ℂ Z
  have hsep : A.SeparatesPoints := by
    intro U V hUV
    have : ∃ i j, (U : Matrix (Fin n) (Fin n) ℂ) i j ≠ (V : Matrix (Fin n) (Fin n) ℂ) i j := by
      by_contra h
      push_neg at h
      exact hUV (Subtype.ext (Matrix.ext fun i j => h i j))
    obtain ⟨i, j, h⟩ := this
    exact ⟨⇑(zf n i j), ⟨zf n i j, StarAlgebra.subset_adjoin ℂ Z ⟨(i, j), rfl⟩, rfl⟩, h⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hf : f ∈ closure (A : Set C(Gp n, ℂ)) := by
    have : f ∈ A.topologicalClosure := by rw [htop]; trivial
    exact this
  refine closure_mono ?_ hf
  intro x hx
  have hx' : x ∈ Algebra.adjoin ℂ (Z ∪ star Z) := by
    rw [← StarAlgebra.adjoin_toSubalgebra]; exact hx
  have hdir : Directed (· ≤ ·) (fun a => Vp n a) := (Vp_mono n).directed_le
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx =>
    have : x ∈ genSet n := Set.mem_insert_of_mem _ hx
    have h1 : x ∈ Vp n 1 := by
      unfold Vp; rw [Submodule.pow_one]; exact Submodule.subset_span this
    exact (le_iSup (fun a => Vp n a) 1) h1
  | algebraMap r =>
    have : algebraMap ℂ C(Gp n, ℂ) r ∈ Vp n 0 := by
      unfold Vp; rw [Submodule.pow_zero]; exact Submodule.mem_one.mpr ⟨r, rfl⟩
    exact (le_iSup (fun a => Vp n a) 0) this
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hx
    obtain ⟨b, hb⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hy
    have : x * y ∈ Vp n (a + b) := by
      unfold Vp at *
      rcases Nat.eq_zero_or_pos b with rfl | hb0
      · rw [Submodule.pow_zero] at hb
        obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hb
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        exact Submodule.smul_mem _ _ ha
      · rw [Submodule.pow_add _ hb0.ne']
        exact Submodule.mul_mem_mul ha hb
    exact (le_iSup (fun a => Vp n a) (a + b)) this

end poly


section lp
variable {n N : ℕ} (μ : Measure (Gp n)) [IsFiniteMeasure μ]

noncomputable def Fk (k : Fin N) : C(Gp n, ℂ) →L[ℂ] LiftSpace n N μ :=
  (ContinuousMap.toLp (E := EE N) 2 μ ℂ).comp
    (ContinuousLinearMap.compLeftContinuous ℂ (Gp n)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (EuclideanSpace.single k (1 : ℂ))))

lemma Fk_coe (k : Fin N) (f : C(Gp n, ℂ)) :
    (⇑(Fk μ k f) : Gp n → EE N) =ᵐ[μ] fun U => f U • EuclideanSpace.single k (1 : ℂ) := by
  have := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
    (ContinuousLinearMap.compLeftContinuous ℂ (Gp n)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (EuclideanSpace.single k (1 : ℂ))) f)
  refine this.trans (Filter.Eventually.of_forall fun U => ?_)
  simp [ContinuousLinearMap.compLeftContinuous]

variable [μ.IsMulLeftInvariant]

lemma regRep_Fk (W : Gp n) (k : Fin N) (f : C(Gp n, ℂ)) :
    regRep (N := N) μ W (Fk μ k f) = Fk μ k (tau n W f) := by
  refine Lp.ext ?_
  have hmp : MeasurePreserving (fun U : Gp n => W⁻¹ * U) μ μ :=
    ⟨(continuous_const_mul (W⁻¹)).measurable, map_mul_left_eq_self μ W⁻¹⟩
  have h1 : ⇑(regRep (N := N) μ W (Fk μ k f)) =ᵐ[μ] ⇑(Fk μ k f) ∘ (fun U : Gp n => W⁻¹ * U) :=
    Lp.coeFn_compMeasurePreserving (Fk μ k f) hmp
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp (Fk_coe μ k f)
  have h3 := Fk_coe μ k (tau n W f)
  filter_upwards [h1, h2, h3] with U hU1 hU2 hU3
  rw [hU1, hU3]
  simpa [tau_apply] using hU2

noncomputable def Kp (a : ℕ) : Submodule ℂ (LiftSpace n N μ) :=
  ⨆ k : Fin N, (Vp n a).map (Fk μ k : C(Gp n, ℂ) →ₗ[ℂ] LiftSpace n N μ)

instance Kp_fd (a : ℕ) : FiniteDimensional ℂ (Kp (N := N) μ a) := by
  unfold Kp
  infer_instance

lemma Kp_mono : Monotone (Kp (N := N) μ) := by
  intro a b hab
  exact iSup_mono fun k => Submodule.map_mono (Vp_mono n hab)

lemma Kp_invariant (a : ℕ) (W : Gp n) (ψ : LiftSpace n N μ) (hψ : ψ ∈ Kp μ a) :
    regRep (N := N) μ W ψ ∈ Kp μ a := by
  have : Kp (N := N) μ a ≤ (Kp μ a).comap (regRep (N := N) μ W).toLinearMap := by
    unfold Kp
    refine iSup_le fun k => ?_
    rw [Submodule.map_le_iff_le_comap]
    intro f hf
    rw [Submodule.mem_comap, Submodule.mem_comap]
    show regRep (N := N) μ W (Fk μ k f) ∈ Kp μ a
    rw [regRep_Fk]
    exact Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem (tau_Vp n W a ⟨f, hf, rfl⟩))
  exact this hψ


lemma Kp_dense [μ.WeaklyRegular] :
    Dense ((⨆ a, Kp (N := N) μ a : Submodule ℂ (LiftSpace n N μ)) : Set (LiftSpace n N μ)) := by
  set D : Submodule ℂ (LiftSpace n N μ) := ⨆ a, Kp (N := N) μ a with hD
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  set Dc := D.topologicalClosure with hDc
  have hdirV : Directed (· ≤ ·) (fun a => Vp n a) := (Vp_mono n).directed_le
  have step1 : ∀ (k : Fin N) (f : C(Gp n, ℂ)), Fk μ k f ∈ Dc := by
    intro k f
    have hf := poly_dense n f
    have : Fk μ k f ∈ closure (D : Set (LiftSpace n N μ)) := by
      refine map_mem_closure (Fk μ k).continuous hf (fun x hx => ?_)
      obtain ⟨a, ha⟩ := (Submodule.mem_iSup_of_directed _ hdirV).mp hx
      have : Fk μ k x ∈ Kp (N := N) μ a :=
        Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem ha)
      exact (le_iSup (fun a => Kp (N := N) μ a) a) this
    exact this
  have step2 : ∀ g : C(Gp n, EE N), ContinuousMap.toLp (E := EE N) 2 μ ℂ g ∈ Dc := by
    intro g
    have hg : g = ∑ k : Fin N, ContinuousLinearMap.compLeftContinuous ℂ (Gp n)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (EuclideanSpace.single k (1 : ℂ)))
        (ContinuousLinearMap.compLeftContinuous ℂ (Gp n) (EuclideanSpace.proj k : EE N →L[ℂ] ℂ) g) := by
      ext U
      simp [ContinuousLinearMap.compLeftContinuous]
      simp [AddMonoidHom.compLeftContinuous, Pi.single_apply]
    rw [hg, map_sum]
    exact Submodule.sum_mem _ fun k _ => step1 k _
  have hrange : DenseRange (ContinuousMap.toLp (E := EE N) 2 μ ℂ) :=
    ContinuousMap.toLp_denseRange (EE N) μ ℂ (by norm_num)
  have hdense : Dense (Dc : Set (LiftSpace n N μ)) :=
    hrange.mono (by rintro _ ⟨g, rfl⟩; exact step2 g)
  have h1 := hdense.closure_eq
  have h2 : closure (Dc : Set (LiftSpace n N μ)) = Dc := D.isClosed_topologicalClosure.closure_eq
  rw [Submodule.eq_top_iff']
  intro x
  have : x ∈ (Set.univ : Set (LiftSpace n N μ)) := trivial
  rw [← h1, h2] at this
  exact this

end lp

section fin
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Gp n)) [IsFiniteMeasure μ]

lemma liftForm_sub_left (X : Matrix (Fin n) (Fin n) ℂ) (ψ₁ ψ₂ χ : LiftSpace n N μ) :
    liftForm φ μ X (ψ₁ - ψ₂) χ = liftForm φ μ X ψ₁ χ - liftForm φ μ X ψ₂ χ := by
  have h := liftForm_add_left φ μ X (ψ₁ - ψ₂) ψ₂ χ
  rw [sub_add_cancel] at h
  rw [h]; ring

lemma liftForm_sub_right (X : Matrix (Fin n) (Fin n) ℂ) (ψ χ₁ χ₂ : LiftSpace n N μ) :
    liftForm φ μ X ψ (χ₁ - χ₂) = liftForm φ μ X ψ χ₁ - liftForm φ μ X ψ χ₂ := by
  have h := liftForm_add_right φ μ X ψ (χ₁ - χ₂) χ₂
  rw [sub_add_cancel] at h
  rw [h]; ring

lemma liftForm_continuous (X : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun p : LiftSpace n N μ × LiftSpace n N μ => liftForm φ μ X p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p0
  obtain ⟨C, hC0, hC⟩ := liftForm_bound φ μ X
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ p : LiftSpace n N μ × LiftSpace n N μ,
      ‖liftForm φ μ X p.1 p.2 - liftForm φ μ X p0.1 p0.2‖ ≤
        C * (‖p.1 - p0.1‖ * ‖p.2‖ + ‖p0.1‖ * ‖p.2 - p0.2‖) := by
    intro p
    have : liftForm φ μ X p.1 p.2 - liftForm φ μ X p0.1 p0.2 =
        liftForm φ μ X (p.1 - p0.1) p.2 + liftForm φ μ X p0.1 (p.2 - p0.2) := by
      rw [liftForm_sub_left, liftForm_sub_right]; ring
    rw [this]
    calc _ ≤ ‖liftForm φ μ X (p.1 - p0.1) p.2‖ + ‖liftForm φ μ X p0.1 (p.2 - p0.2)‖ := norm_add_le _ _
      _ ≤ C * (‖p.1 - p0.1‖ * ‖p.2‖) + C * (‖p0.1‖ * ‖p.2 - p0.2‖) :=
        add_le_add (hC _ _) (hC _ _)
      _ = _ := by ring
  have hcont : Continuous (fun p : LiftSpace n N μ × LiftSpace n N μ =>
      C * (‖p.1 - p0.1‖ * ‖p.2‖ + ‖p0.1‖ * ‖p.2 - p0.2‖)) := by fun_prop
  have h0 := hcont.tendsto p0
  simp only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] at h0
  exact squeeze_zero (fun p => norm_nonneg _) hb h0

lemma formSum_continuous (m : ℕ) (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Continuous (fun ξ : Fin m → LiftSpace n N μ => formSum φ μ m ρ ξ) := by
  unfold formSum
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hc : Continuous (fun ξ : Fin m → LiftSpace n N μ => (ξ i, ξ j)) :=
    Continuous.prodMk (continuous_apply i) (continuous_apply j)
  have key : Continuous ((fun p : LiftSpace n N μ × LiftSpace n N μ => liftForm φ μ (block ρ i j) p.1 p.2) ∘ (fun ξ : Fin m → LiftSpace n N μ => (ξ i, ξ j))) :=
    (liftForm_continuous φ μ (block ρ i j)).comp hc
  exact key

end fin

section fin2
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Gp n)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.WeaklyRegular]

lemma formSum_nonneg_of_QK (m : ℕ) (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (h : ∀ a, QK φ μ m (Kp μ a) ρ) (ξ : Fin m → LiftSpace n N μ) :
    0 ≤ formSum φ μ m ρ ξ := by
  have hcl : IsClosed {ξ : Fin m → LiftSpace n N μ | 0 ≤ formSum φ μ m ρ ξ} :=
    isClosed_le continuous_const (formSum_continuous φ μ m ρ)
  have hdense : Dense (Set.pi Set.univ fun _ : Fin m =>
      ((⨆ a, Kp (N := N) μ a : Submodule ℂ (LiftSpace n N μ)) : Set (LiftSpace n N μ))) :=
    dense_pi _ (fun _ _ => Kp_dense μ)
  have hdir : Directed (· ≤ ·) (fun a => Kp (N := N) μ a) := (Kp_mono μ).directed_le
  have hsub : (Set.pi Set.univ fun _ : Fin m =>
      ((⨆ a, Kp (N := N) μ a : Submodule ℂ (LiftSpace n N μ)) : Set (LiftSpace n N μ))) ⊆
      {ξ : Fin m → LiftSpace n N μ | 0 ≤ formSum φ μ m ρ ξ} := by
    intro ξ hξ
    have : ∀ i, ∃ a, ξ i ∈ Kp (N := N) μ a := fun i =>
      (Submodule.mem_iSup_of_directed _ hdir).mp (hξ i (Set.mem_univ i))
    choose a ha using this
    refine h (Finset.univ.sup a) ξ fun i => ?_
    exact Kp_mono μ (Finset.le_sup (Finset.mem_univ i)) (ha i)
  have := closure_minimal hsub hcl
  rw [hdense.closure_eq] at this
  exact this (Set.mem_univ ξ)

end fin2


lemma form_pointwise {n N t : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (hφ : IsTPositive t φ) (X : Matrix (Fin t × Fin n) (Fin t × Fin n) ℂ) (hX : X.PosSemidef)
    (U : Matrix (Fin n) (Fin n) ℂ) (v : Fin t → EuclideanSpace ℂ (Fin N)) :
    0 ≤ ∑ i, ∑ j, inner ℂ (v i)
      ((φ (Uᴴ * block X i j * U)).toEuclideanLin (v j)) := by
  classical
  set R : Matrix (Fin t × Fin n) (Fin t × Fin n) ℂ := (1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U with hR
  have hY : (Rᴴ * X * R).PosSemidef := hX.conjTranspose_mul_mul_same R
  have hM := hφ _ hY
  have key := hM.dotProduct_mulVec_nonneg (fun p : Fin t × Fin N => (v p.1).ofLp p.2)
  convert key using 1
  simp only [QAlgorithms.idTensorSuperop, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Matrix.of_apply, Pi.star_apply]
  have hb : ∀ i j, (Matrix.of fun i' i'' => (Rᴴ * X * R) (i, i') (j, i'')) = Uᴴ * block X i j * U := by
    intro i j
    ext k l
    simp [hR, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      block, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, apply_ite, ite_mul]
  simp only [hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    RCLike.inner_apply, Complex.star_def]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x x_1 => ∑ i_1, _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma int_nonneg_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℂ)
    (h : ∀ x, 0 ≤ g x) : 0 ≤ ∫ x, g x ∂μ := by
  by_cases hg : Integrable g μ
  · rw [Complex.nonneg_iff]
    have hre : (∫ x, g x ∂μ).re = ∫ x, (g x).re ∂μ := (Complex.reCLM.integral_comp_comm hg).symm
    have him : (∫ x, g x ∂μ).im = ∫ x, (g x).im ∂μ := (Complex.imCLM.integral_comp_comm hg).symm
    constructor
    · rw [hre]
      exact integral_nonneg fun x => (Complex.nonneg_iff.mp (h x)).1
    · rw [him]
      have : ∀ x, (g x).im = 0 := fun x => ((Complex.nonneg_iff.mp (h x)).2).symm
      simp [this]
  · rw [integral_undef hg]

section tpos
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Gp n)) [IsFiniteMeasure μ]

lemma sum_liftForm_eq_integral (m : ℕ) (Y : Fin m → Fin m → Matrix (Fin n) (Fin n) ℂ)
    (ξ : Fin m → LiftSpace n N μ) :
    ∑ i, ∑ j, liftForm φ μ (Y i j) (ξ i) (ξ j) =
      ∫ U, ∑ i, ∑ j, inner ℂ (ξ i U) (Aop φ (Y i j) U (ξ j U)) ∂μ := by
  have hint : ∀ i j, Integrable (fun U => inner ℂ (ξ i U) (Aop φ (Y i j) U (ξ j U))) μ := fun i j =>
    pair_integrable (Aop_cont φ (Y i j)) (Classical.choose_spec (Aop_bound φ (Y i j))) _ _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  rfl

lemma lift_tpos {t : ℕ} (hφ : IsTPositive t φ) : IsTPositiveLift t φ μ := by
  intro X hX ξ
  rw [sum_liftForm_eq_integral φ μ t (fun i j => block X i j) ξ]
  refine int_nonneg_complex _ fun U => ?_
  have := form_pointwise φ hφ X hX (U : Matrix (Fin n) (Fin n) ℂ) (fun i => ξ i U)
  simpa [Aop, Matrix.star_eq_conjTranspose] using this

end tpos

section cov
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Gp n)) [IsFiniteMeasure μ]

lemma liftForm_add_X (X Y : Matrix (Fin n) (Fin n) ℂ) (ψ χ : LiftSpace n N μ) :
    liftForm φ μ (X + Y) ψ χ = liftForm φ μ X ψ χ + liftForm φ μ Y ψ χ := by
  have hX := pair_integrable (Aop_cont φ X) (Classical.choose_spec (Aop_bound φ X)) ψ χ
  have hY := pair_integrable (Aop_cont φ Y) (Classical.choose_spec (Aop_bound φ Y)) ψ χ
  change pair μ (Aop φ (X + Y)) ψ χ = pair μ (Aop φ X) ψ χ + pair μ (Aop φ Y) ψ χ
  unfold pair
  rw [← integral_add hX hY]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp [Aop, mul_add, add_mul, inner_add_right]

lemma liftForm_smul_X (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) (ψ χ : LiftSpace n N μ) :
    liftForm φ μ (c • X) ψ χ = c * liftForm φ μ X ψ χ := by
  change pair μ (Aop φ (c • X)) ψ χ = c * pair μ (Aop φ X) ψ χ
  unfold pair
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp [Aop, inner_smul_right]

variable [μ.IsMulLeftInvariant]

lemma liftForm_cov (W : Gp n) (X : Matrix (Fin n) (Fin n) ℂ) (ψ χ : LiftSpace n N μ) :
    liftForm φ μ ((W : Matrix (Fin n) (Fin n) ℂ) * X * star (W : Matrix (Fin n) (Fin n) ℂ))
      (regRep μ W ψ) (regRep μ W χ) = liftForm φ μ X ψ χ := by
  have hmp : MeasurePreserving (fun U : Gp n => W⁻¹ * U) μ μ :=
    ⟨(continuous_const_mul (W⁻¹)).measurable, map_mul_left_eq_self μ W⁻¹⟩
  have h1 : ⇑(regRep (N := N) μ W ψ) =ᵐ[μ] ⇑ψ ∘ (fun U : Gp n => W⁻¹ * U) :=
    Lp.coeFn_compMeasurePreserving ψ hmp
  have h2 : ⇑(regRep (N := N) μ W χ) =ᵐ[μ] ⇑χ ∘ (fun U : Gp n => W⁻¹ * U) :=
    Lp.coeFn_compMeasurePreserving χ hmp
  unfold liftForm
  have hA : ∀ U : Gp n, (φ (star (U : Matrix (Fin n) (Fin n) ℂ) *
      ((W : Matrix (Fin n) (Fin n) ℂ) * X * star (W : Matrix (Fin n) (Fin n) ℂ)) *
        (U : Matrix (Fin n) (Fin n) ℂ))) =
      φ (star ((W⁻¹ * U : Gp n) : Matrix (Fin n) (Fin n) ℂ) * X *
        ((W⁻¹ * U : Gp n) : Matrix (Fin n) (Fin n) ℂ)) := by
    intro U
    congr 1
    simp [Matrix.mul_assoc]
  have : ∫ U, inner ℂ ((regRep (N := N) μ W ψ).1 U)
      ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) *
        ((W : Matrix (Fin n) (Fin n) ℂ) * X * star (W : Matrix (Fin n) (Fin n) ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin ((regRep (N := N) μ W χ).1 U)) ∂μ =
      ∫ U, (fun V : Gp n => inner ℂ (ψ.1 V)
        ((φ (star (V : Matrix (Fin n) (Fin n) ℂ) * X * (V : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin
          (χ.1 V))) (W⁻¹ * U) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with U hU1 hU2
    show inner ℂ (⇑(regRep (N := N) μ W ψ) U) _ = _
    rw [hU1, hA U]
    show _ = inner ℂ (ψ.1 (W⁻¹ * U)) _
    rw [hU2]
    rfl
  rw [this]
  exact integral_mul_left_eq_self (fun V : Gp n => inner ℂ (ψ.1 V)
        ((φ (star (V : Matrix (Fin n) (Fin n) ℂ) * X * (V : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin
          (χ.1 V))) W⁻¹

end cov

section compress
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Gp n)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]

set_option maxHeartbeats 1000000 in
lemma compress_exists {d : ℕ} (K : Submodule ℂ (LiftSpace n N μ))
    (hK : ∀ (W : Gp n) (ψ : LiftSpace n N μ), ψ ∈ K → regRep μ W ψ ∈ K)
    (b : OrthonormalBasis (Fin d) ℂ K) :
    ∃ Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      (∀ (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin d),
        Ψ X i j = liftForm φ μ X (b i : LiftSpace n N μ) (b j : LiftSpace n N μ)) ∧
      IsUnitarilyEquivariant Ψ := by
  classical
  let Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun X => Matrix.of fun i j => liftForm φ μ X (b i : LiftSpace n N μ) (b j : LiftSpace n N μ)
      map_add' := fun X Y => by
        ext i j; simp [liftForm_add_X]
      map_smul' := fun c X => by
        ext i j; simp [liftForm_smul_X] }
  refine ⟨Ψ, fun X i j => rfl, ?_⟩
  intro U hU
  let Wm : Gp n := ⟨U, hU⟩
  let S := regRep (N := N) μ Wm⁻¹
  have hSK : ∀ i, S (b i : LiftSpace n N μ) ∈ K := fun i => hK Wm⁻¹ _ (b i).2
  let c : Fin d → Fin d → ℂ := fun i k => b.repr ⟨S (b i : LiftSpace n N μ), hSK i⟩ k
  have hexp : ∀ i, S (b i : LiftSpace n N μ) = ∑ k, c i k • (b k : LiftSpace n N μ) := by
    intro i
    have := congrArg (fun x : K => (x : LiftSpace n N μ)) (b.sum_repr ⟨S (b i : LiftSpace n N μ), hSK i⟩)
    simpa [c] using this.symm
  have hcov : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin d),
      liftForm φ μ (U * X * star U) (b i : LiftSpace n N μ) (b j : LiftSpace n N μ) =
        liftForm φ μ X (S (b i : LiftSpace n N μ)) (S (b j : LiftSpace n N μ)) := by
    intro X i j
    have h := liftForm_cov φ μ Wm⁻¹ (U * X * star U) (b i : LiftSpace n N μ) (b j : LiftSpace n N μ)
    have hX : ((Wm⁻¹ : Gp n) : Matrix (Fin n) (Fin n) ℂ) * (U * X * star U) *
        star ((Wm⁻¹ : Gp n) : Matrix (Fin n) (Fin n) ℂ) = X := by
      have h1 : star U * U = 1 := by simpa [Wm] using Matrix.mem_unitaryGroup_iff'.mp hU
      have h2 : U * star U = 1 := by simpa [Wm] using Matrix.mem_unitaryGroup_iff.mp hU
      have e1 : ((Wm⁻¹ : Gp n) : Matrix (Fin n) (Fin n) ℂ) = star U := by simp [Wm]
      have e2 : star ((Wm⁻¹ : Gp n) : Matrix (Fin n) (Fin n) ℂ) = U := by simp [Wm]
      rw [e2, e1]
      calc star U * (U * X * star U) * U = (star U * U) * X * (star U * U) := by
            simp only [Matrix.mul_assoc]
        _ = X := by rw [h1]; simp
    rw [hX] at h
    exact h.symm
  refine ⟨Matrix.of fun i k => (starRingEnd ℂ) (c i k), ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have hP := b.sum_inner_mul_inner (⟨S (b i : LiftSpace n N μ), hSK i⟩ : K)
      (⟨S (b j : LiftSpace n N μ), hSK j⟩ : K)
    have hI : inner ℂ (⟨S (b i : LiftSpace n N μ), hSK i⟩ : K) (⟨S (b j : LiftSpace n N μ), hSK j⟩ : K) =
        if i = j then 1 else 0 := by
      have : inner ℂ (⟨S (b i : LiftSpace n N μ), hSK i⟩ : K) (⟨S (b j : LiftSpace n N μ), hSK j⟩ : K) =
          inner ℂ (S (b i : LiftSpace n N μ)) (S (b j : LiftSpace n N μ)) := rfl
      rw [this, LinearIsometry.inner_map_map]
      have := (orthonormal_iff_ite.mp b.orthonormal) i j
      simpa using this
    rw [hI] at hP
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply]
    rw [← hP]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : star ((starRingEnd ℂ) (c j k)) = c j k := by simp
    have e3 : inner ℂ (b k) (⟨S (b j : LiftSpace n N μ), hSK j⟩ : K) = c j k := by
      simp [c, OrthonormalBasis.repr_apply_apply]
    have e2 : inner ℂ (⟨S (b i : LiftSpace n N μ), hSK i⟩ : K) (b k) = (starRingEnd ℂ) (c i k) := by
      rw [(inner_conj_symm (⟨S (b i : LiftSpace n N μ), hSK i⟩ : K) (b k)).symm]
      simp [c, OrthonormalBasis.repr_apply_apply]
    show (starRingEnd ℂ) (c i k) * star ((starRingEnd ℂ) (c j k)) =
      inner ℂ (⟨S (b i : LiftSpace n N μ), hSK i⟩ : K) (b k) * inner ℂ (b k) (⟨S (b j : LiftSpace n N μ), hSK j⟩ : K)
    rw [e1, e2, e3]
  · intro X
    ext i j
    show liftForm φ μ (U * X * star U) (b i : LiftSpace n N μ) (b j : LiftSpace n N μ) = _
    rw [hcov, hexp, hexp, liftForm_sum_left]
    simp only [liftForm_sum_right]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Complex.star_def, Complex.conj_conj]
    have hF : Ψ X k l = liftForm φ μ X (b k : LiftSpace n N μ) (b l : LiftSpace n N μ) := rfl
    rw [hF]
    ring
end compress

section detect
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Gp n)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

lemma le_zero_of_open_integrals (f : Gp n → ℝ) (hf : Continuous f)
    (h : ∀ O : Set (Gp n), IsOpen O → ∫ U in O, f U ∂μ ≤ 0) (U0 : Gp n) : f U0 ≤ 0 := by
  by_contra hcon
  push_neg at hcon
  have hO : IsOpen (f ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hf
  have hint : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hnn : 0 ≤ᵐ[μ.restrict (f ⁻¹' Set.Ioi 0)] f :=
    ae_restrict_of_forall_mem hO.measurableSet (fun x hx => le_of_lt hx)
  have hpos := (setIntegral_pos_iff_support_of_nonneg_ae hnn hint.integrableOn).mpr (by
    have : Function.support f ∩ f ⁻¹' Set.Ioi 0 = f ⁻¹' Set.Ioi 0 := by
      ext x; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_preimage, Set.mem_Ioi]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
    rw [this]
    exact pos_iff_ne_zero.mpr (Measure.IsOpenPosMeasure.open_pos _ hO ⟨U0, hcon⟩))
  exact absurd (h _ hO) (not_le.mpr hpos)


lemma g_identity (m : ℕ) (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (v : Fin m × Fin N → ℂ) :
    ∑ i, ∑ j, inner ℂ (WithLp.toLp 2 (fun k => v (i, k)) : EE N)
      ((φ (block ρ i j)).toEuclideanLin (WithLp.toLp 2 (fun k => v (j, k)) : EE N)) =
    star v ⬝ᵥ (QAlgorithms.idTensorSuperop (R := Fin m) (⇑φ) ρ *ᵥ v) := by
  simp only [QAlgorithms.idTensorSuperop, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Matrix.of_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    RCLike.inner_apply, Complex.star_def]
  unfold block
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x x_1 => (∑ i_1, _) * _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma lift_detect (m : ℕ) (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hρ : ρ ∈ detectionSetLift m φ μ) : ρ ∈ detectionSet m φ := by
  classical
  refine ⟨hρ.1, ?_⟩
  refine posSemidef_of_forall _ fun v => ?_
  set w : Fin m → EE N := fun i => WithLp.toLp 2 (fun k => v (i, k)) with hw
  set g : Gp n → ℂ := fun U => ∑ i, ∑ j, inner ℂ (w i) (Aop φ (block ρ i j) U (w j)) with hg
  have hgc : Continuous g := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.inner ((Aop_cont φ (block ρ i j)).clm_apply continuous_const)
  have hgi : Integrable g μ := hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hO : ∀ O : Set (Gp n), IsOpen O → 0 ≤ ∫ U in O, g U ∂μ := by
    intro O hOO
    have hμO : μ O ≠ ⊤ := measure_ne_top μ O
    let ξ : Fin m → LiftSpace n N μ := fun i => indicatorConstLp 2 hOO.measurableSet hμO (w i)
    have h1 := hρ.2 ξ
    rw [sum_liftForm_eq_integral φ μ m (fun i j => block ρ i j) ξ] at h1
    have h2 : ∫ U, ∑ i, ∑ j, inner ℂ (ξ i U) (Aop φ (block ρ i j) U (ξ j U)) ∂μ =
        ∫ U, O.indicator g U ∂μ := by
      refine integral_congr_ae ?_
      have hξ : ∀ i, ∀ᵐ U ∂μ, ξ i U = O.indicator (fun _ => w i) U := fun i =>
        indicatorConstLp_coeFn
      rw [← ae_all_iff] at hξ
      filter_upwards [hξ] with U hU
      by_cases hUO : U ∈ O
      · simp [hU, Set.indicator_of_mem hUO, hg]
      · simp [hU, Set.indicator_of_notMem hUO]
    rw [h2, integral_indicator hOO.measurableSet] at h1
    exact h1
  have hre : ∀ O : Set (Gp n), (∫ U in O, g U ∂μ).re = ∫ U in O, (g U).re ∂μ := fun O =>
    (Complex.reCLM.integral_comp_comm hgi.integrableOn).symm
  have him : ∀ O : Set (Gp n), (∫ U in O, g U ∂μ).im = ∫ U in O, (g U).im ∂μ := fun O =>
    (Complex.imCLM.integral_comp_comm hgi.integrableOn).symm
  have c1 := le_zero_of_open_integrals μ (fun U => -(g U).re) (Complex.continuous_re.comp hgc).neg (by
    intro O hOO
    rw [integral_neg, ← hre]
    have := (Complex.nonneg_iff.mp (hO O hOO)).1
    linarith) 1
  have c2 := le_zero_of_open_integrals μ (fun U => (g U).im) (Complex.continuous_im.comp hgc) (by
    intro O hOO
    rw [← him]
    have := (Complex.nonneg_iff.mp (hO O hOO)).2
    linarith) 1
  have c3 := le_zero_of_open_integrals μ (fun U => -(g U).im) ((Complex.continuous_im.comp hgc).neg) (by
    intro O hOO
    rw [integral_neg, ← him]
    have := (Complex.nonneg_iff.mp (hO O hOO)).2
    linarith) 1
  have hg1 : 0 ≤ g 1 := Complex.nonneg_iff.mpr ⟨by simpa using c1, by simp at c2 c3; linarith⟩
  have hid : g 1 = star v ⬝ᵥ (QAlgorithms.idTensorSuperop (R := Fin m) (⇑φ) ρ *ᵥ v) := by
    rw [← g_identity φ m ρ v]
    simp [hg, Aop, hw]
  rw [← hid]
  exact hg1

end detect

section keysec
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Gp n)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]

lemma key_step (m t a : ℕ) :
    ∃ (d : ℕ) (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
      a ≤ d ∧ IsUnitarilyEquivariant Φ ∧ (IsTPositive t φ → IsTPositive t Φ) ∧
      ∀ ρ, ρ ∈ detectionSet m Φ ↔
        (ρ ∈ densityMatrices m n ∧ QK φ μ m (Kp μ a) ρ) := by
  classical
  let b := stdOrthonormalBasis ℂ (Kp (N := N) μ a)
  obtain ⟨Ψ, h1, h2⟩ := compress_exists φ μ (Kp (N := N) μ a)
    (fun W ψ h => Kp_invariant μ a W ψ h) b
  refine ⟨_, padMap a Ψ, Nat.le_add_left _ _, pad_equiv a Ψ h2, ?_, ?_⟩
  · intro hφ X hX
    refine (pad_psd_iff _ a Ψ t X).mpr ?_
    exact (char_QK φ μ (Kp (N := N) μ a) b Ψ h1 X).mpr (fun ξ _ => lift_tpos φ μ hφ X hX ξ)
  · intro ρ
    simp only [detectionSet, Set.mem_setOf_eq]
    refine and_congr_right fun _ => ?_
    rw [pad_psd_iff]
    exact char_QK φ μ (Kp (N := N) μ a) b Ψ h1 ρ

end keysec

end EquivMapsEnt.Detect

open EquivMapsEnt.Detect in
open scoped Matrix ComplexOrder in
theorem solution (m n N t : ℕ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ht : 1 ≤ t) (htm : t ≤ m) (htn : t ≤ n)
    (hφ : IsTPositive t φ) (hnotCP : ¬ QAlgorithms.Entanglement.IsCompletelyPositive φ) :
    ∃ (Na : ℕ → ℕ)
      (Φ : (a : ℕ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
        Matrix (Fin (Na a)) (Fin (Na a)) ℂ),
      (∀ a, IsUnitarilyEquivariant (Φ a)) ∧
      (∀ a, IsTPositive t (Φ a)) ∧
      Filter.Tendsto Na Filter.atTop Filter.atTop ∧
      (∀ a, detectionSet m (Φ (a + 1)) ⊆ detectionSet m (Φ a)) ∧
      (⋂ a, detectionSet m (Φ a)) ⊆ detectionSet m φ := by
  classical
  have ex : ∃ μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin n) ℂ),
      μ.IsMulLeftInvariant ∧ MeasureTheory.IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
        μ.WeaklyRegular :=
    ⟨MeasureTheory.Measure.haarMeasure ⊤, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨μ, h1, h2, h3, h4⟩ := ex
  choose Na Φ hNa hEq hPos hDet using fun a => key_step φ μ m t a
  refine ⟨Na, Φ, hEq, fun a => hPos a hφ, ?_, ?_, ?_⟩
  · exact Filter.tendsto_atTop_mono hNa Filter.tendsto_id
  · intro a ρ hρ
    rw [hDet] at hρ ⊢
    exact ⟨hρ.1, fun ξ hξ => hρ.2 ξ (fun i => Kp_mono μ (Nat.le_succ a) (hξ i))⟩
  · intro ρ hρ
    rw [Set.mem_iInter] at hρ
    have hall : ∀ a, QK φ μ m (Kp μ a) ρ := fun a => ((hDet a ρ).mp (hρ a)).2
    have hd : ρ ∈ densityMatrices m n := ((hDet 0 ρ).mp (hρ 0)).1
    have hlift : ρ ∈ detectionSetLift m φ μ :=
      ⟨hd, fun ξ => formSum_nonneg_of_QK φ μ m ρ hall ξ⟩
    exact lift_detect φ μ m ρ hlift
