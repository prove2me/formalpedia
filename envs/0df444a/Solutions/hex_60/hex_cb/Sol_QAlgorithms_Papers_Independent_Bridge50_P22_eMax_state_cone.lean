-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P22.eMax_state_cone
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:42:39.51721+00:00
-- url     : https://prove2.me/submissions/341e52f8-db61-4b68-81c9-1ed55f70da98

import Definitions.hex_1b.hex_69.Def_QAlgorithms_Papers_Independent_Bridge50_P22

noncomputable section

open QAlgorithms QAlgorithms.Entanglement Filter Topology

open scoped Matrix ComplexConjugate ComplexOrder

lemma p22_isClosed_posSemidef {n : Type} [Fintype n] [DecidableEq n] :
    IsClosed {A : Matrix n n ℂ | A.PosSemidef} := by
  have : {A : Matrix n n ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ x : n → ℂ, {A | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A; simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [this]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  · apply isClosed_iInter; intro x
    let _ := Complex.orderClosedTopology
    exact isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

lemma p22_density_le_one {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (h : IsDensityMatrix ρ) : (1 - ρ).PosSemidef := by
  have hH := h.1.isHermitian
  have hev := h.1.eigenvalues_nonneg
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [h.2] at this
    have := congrArg Complex.re this
    simpa using this.symm
  have hle : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hev j) (Finset.mem_univ i)
  have hs := hH.spectral_theorem
  have : 1 - ρ = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ))) := by
    conv_lhs => rw [hs]
    rw [← map_one (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary), ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  rw [this, Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  simp only [Pi.zero_apply]
  exact_mod_cast sub_nonneg.mpr (hle i)

lemma p22_density_entry {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (h : IsDensityMatrix A) (i j : n) : ‖A i j‖ ≤ 1 := by
  have h1 := p22_density_le_one h
  have dg : ∀ k, 0 ≤ (A k k).re ∧ (A k k).re ≤ 1 ∧ (A k k).im = 0 := by
    intro k
    have a := h.1.diag_nonneg (i := k)
    have b := h1.diag_nonneg (i := k)
    rw [Complex.nonneg_iff] at a b
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im] at b
    refine ⟨a.1, by linarith [b.1], by linarith [a.2]⟩
  have hd := (h.1.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  have hji : A j i = star (A i j) := by
    exact (h.1.isHermitian.apply j i).symm
  rw [hji, Complex.nonneg_iff] at hd
  obtain ⟨hi0, hi1, hii⟩ := dg i
  obtain ⟨hj0, hj1, hjj⟩ := dg j
  have hre := hd.1
  simp only [Complex.sub_re, Complex.mul_re, hii, hjj, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hre
  have hns : Complex.normSq (A i j) ≤ 1 := by
    rw [Complex.normSq_apply]
    nlinarith [mul_le_mul hi1 hj1 hj0 zero_le_one]
  have := Complex.normSq_eq_norm_sq (A i j)
  nlinarith [norm_nonneg (A i j)]

lemma p22_isCompact_density {n : Type} [Fintype n] [DecidableEq n] :
    IsCompact {A : Matrix n n ℂ | IsDensityMatrix A} := by
  have hbox : IsCompact (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ ?_
  · have : {A : Matrix n n ℂ | IsDensityMatrix A} =
        {A | A.PosSemidef} ∩ {A | A.trace = 1} := rfl
    rw [this]
    exact p22_isClosed_posSemidef.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  · intro A hA
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Metric.mem_closedBall, dist_zero_right]
    intro i j
    exact p22_density_entry hA i j

lemma p22_isCompact_convexHull {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  set N := Module.finrank ℝ E + 1
  have key : convexHull ℝ s = (fun wz : (Fin N → ℝ) × (Fin N → E) => ∑ k, wz.1 k • wz.2 k) ''
      (stdSimplex ℝ (Fin N) ×ˢ Set.univ.pi (fun _ => s)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hai, hw0, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ N := hai.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
      obtain ⟨e⟩ : Nonempty (ι ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
      classical
      refine ⟨(Function.extend e w 0, Function.extend e z (fun _ => p)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro k
        dsimp only
        by_cases hk : ∃ i, e i = k
        · obtain ⟨i, rfl⟩ := hk
          rw [e.injective.extend_apply]; exact (hw0 i).le
        · rw [Function.extend_apply' _ _ _ hk]; simp
      · dsimp only
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
        · rw [Finset.sum_map]
          simp only [e.injective.extend_apply]
          exact hw1
        · intro k _ hk
          have hk' : ¬ ∃ i, e i = k := by
            rintro ⟨i, rfl⟩; exact hk (Finset.mem_map_of_mem _ (Finset.mem_univ i))
          rw [Function.extend_apply' _ _ _ hk']; simp
      · simp only [Set.mem_pi, Set.mem_univ, forall_const]
        intro k
        show Function.extend e z (fun _ => p) k ∈ s
        by_cases hk : ∃ i, e i = k
        · obtain ⟨i, rfl⟩ := hk
          rw [e.injective.extend_apply]; exact hz ⟨i, rfl⟩
        · rw [Function.extend_apply' _ _ _ hk]; exact hp
      · show ∑ k, Function.extend e w 0 k • Function.extend e z (fun _ => p) k = x
        rw [← hx, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
        · rw [Finset.sum_map]
          simp only [e.injective.extend_apply]
        · intro k _ hk
          have hk' : ¬ ∃ i, e i = k := by
            rintro ⟨i, rfl⟩; exact hk (Finset.mem_map_of_mem _ (Finset.mem_univ i))
          rw [Function.extend_apply' _ _ _ hk']; simp
    · rintro x ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
      simp only [Set.mem_pi, Set.mem_univ, forall_const] at hz
      exact (convex_convexHull ℝ s).sum_mem (fun k _ => hw0 k) hw1
        (fun k _ => subset_convexHull ℝ s (hz k))
  rw [key]
  apply IsCompact.image (IsCompact.prod (isCompact_stdSimplex ℝ (Fin N)) (isCompact_univ_pi fun _ => hs))
  fun_prop

lemma p22_coe_smul {m : Type} (r : ℝ) (M : Matrix m m ℂ) : (r : ℂ) • M = r • M := by
  ext i j; simp [Complex.real_smul]

/-- product states -/
def p22P (I J : Type) [Fintype I] [Fintype J] : Set (Matrix (I × J) (I × J) ℂ) :=
  {X | ∃ a b, IsDensityMatrix a ∧ IsDensityMatrix b ∧ X = Matrix.kronecker a b}

lemma p22_isCompact_P {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    IsCompact (p22P I J) := by
  have : p22P I J = (fun ab : Matrix I I ℂ × Matrix J J ℂ => Matrix.kronecker ab.1 ab.2) ''
      ({a | IsDensityMatrix a} ×ˢ {b | IsDensityMatrix b}) := by
    ext X; constructor
    · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, b, ha, hb, rfl⟩
  rw [this]
  apply IsCompact.image (p22_isCompact_density.prod p22_isCompact_density)
  refine continuous_pi fun p => continuous_pi fun q => ?_
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  fun_prop

lemma p22_sepDensity_trace {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {σ : Matrix (I × J) (I × J) ℂ} (h : IsSeparableDensity σ) : σ.trace = 1 := by
  obtain ⟨q, w, A, B, _, hw1, hAB, rfl⟩ := h
  have hk : ∀ x, (Matrix.kronecker (A x) (B x)).trace = 1 := fun x => by
    rw [Matrix.kronecker, Matrix.trace_kronecker, (hAB x).1.2, (hAB x).2.2, mul_one]
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul, hk, smul_eq_mul, mul_one]
  exact_mod_cast hw1

lemma p22_sepDensity_smul {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {σ : Matrix (I × J) (I × J) ℂ} (h : IsSeparableDensity σ) {t : ℝ} (ht : 0 ≤ t) :
    IsSeparablePositive ((t : ℂ) • σ) := by
  obtain ⟨q, w, A, B, hw0, _, hAB, rfl⟩ := h
  refine ⟨q, fun j => t * w j, A, B, fun j => mul_nonneg ht (hw0 j), hAB, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul, Complex.ofReal_mul]

lemma p22_mem_K_sep {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {σ : Matrix (I × J) (I × J) ℂ} (h : σ ∈ convexHull ℝ (p22P I J)) : IsSeparableDensity σ := by
  rw [mem_convexHull_iff_exists_fintype] at h
  obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := h
  choose a b ha hb hab using hz
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => w (e.symm j), fun j => a (e.symm j), fun j => b (e.symm j),
    fun j => hw0 _, ?_, fun j => ⟨ha _, hb _⟩, ?_⟩
  · rw [e.symm.sum_comp w]; exact hw1
  · rw [← e.symm.sum_comp (fun i => w i • z i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hab, p22_coe_smul]

lemma p22_sepPos_decomp {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {σ0 : Matrix (I × J) (I × J) ℂ} (hσ0 : σ0 ∈ convexHull ℝ (p22P I J))
    {X : Matrix (I × J) (I × J) ℂ} (h : IsSeparablePositive X) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ σ ∈ convexHull ℝ (p22P I J), X = (t : ℂ) • σ := by
  obtain ⟨q, w, A, B, hw0, hAB, rfl⟩ := h
  set t := ∑ j, w j
  have ht : 0 ≤ t := Finset.sum_nonneg fun j _ => hw0 j
  rcases ht.lt_or_eq with htp | ht0
  · refine ⟨t, ht, ∑ j, (w j / t) • Matrix.kronecker (A j) (B j), ?_, ?_⟩
    · apply (convex_convexHull ℝ _).sum_mem (fun j _ => div_nonneg (hw0 j) ht)
      · rw [← Finset.sum_div]; exact div_self htp.ne'
      · intro j _; exact subset_convexHull ℝ _ ⟨A j, B j, (hAB j).1, (hAB j).2, rfl⟩
    · rw [p22_coe_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, p22_coe_smul, mul_div_cancel₀ _ htp.ne']
  · have hw : ∀ j, w j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw0 j)).mp ht0.symm j (Finset.mem_univ j)
    refine ⟨0, le_rfl, σ0, hσ0, ?_⟩
    simp [hw]

open QAlgorithms.Papers.Independent.Bridge50.P22
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P35 (tr elog maxRelative)
open QAlgorithms.Papers.Independent.Support50.P21 (Le eMax)

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Dependency50.P36 (pptPrime target)
open QAlgorithms.Papers.Independent.Dependency50.P09 (tensorAction)
open QAlgorithms.Papers.Independent.Information100.P04 (IsPPTChannel)
open QAlgorithms.Papers.Independent.Information100.P34 (choi)

theorem solution {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (rho : Mat (A × B)) (hrho : IsDensityMatrix rho) :
    eMax rho = elog (wSep rho) ∧ IsLeast (stateConeObjectives rho) (wSep rho) := by
  classical
  set K := convexHull ℝ (p22P A B) with hKdef
  have hK : IsCompact K := p22_isCompact_convexHull p22_isCompact_P
  -- a reference product state
  have hu : ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
      IsDensityMatrix ((((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
    intro n _ _ _
    refine ⟨?_, ?_⟩
    · rw [p22_coe_smul]
      exact Matrix.PosSemidef.one.smul (by positivity)
    · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      have : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      push_cast
      field_simp
  set σ0 := Matrix.kronecker ((((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix A A ℂ))
    ((((Fintype.card B : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix B B ℂ)) with hσ0def
  have hσ0 : σ0 ∈ K := subset_convexHull ℝ _ ⟨_, _, hu A, hu B, rfl⟩
  set c : ℝ := (Fintype.card A : ℝ) * Fintype.card B with hcdef
  have hcpos : 0 < c := by positivity
  have hX0 : (c : ℂ) • σ0 = 1 := by
    have hA0 : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hB0 : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [hσ0def, hcdef, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    push_cast
    by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2] <;> field_simp
  -- the compact feasible set
  let g : ℝ × Mat (A × B) → Mat (A × B) := fun p => (p.1 : ℂ) • p.2
  have hg : Continuous g := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [g, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  let T : Set (ℝ × Mat (A × B)) := (Set.Icc 0 c ×ˢ K) ∩ {p | Le rho (g p)}
  have hT : IsCompact T := by
    apply (isCompact_Icc.prod hK).inter_right
    have : {p : ℝ × Mat (A × B) | Le rho (g p)} =
        (fun p => g p - rho) ⁻¹' {M | M.PosSemidef} := rfl
    rw [this]
    exact p22_isClosed_posSemidef.preimage (hg.sub continuous_const)
  have hTne : (c, σ0) ∈ T := by
    refine ⟨⟨⟨hcpos.le, le_rfl⟩, hσ0⟩, ?_⟩
    show (g (c, σ0) - rho).PosSemidef
    simp only [g]
    rw [hX0]
    exact p22_density_le_one hrho
  have hS : IsCompact (g '' T) := hT.image hg
  have htrc : Continuous (fun X : Mat (A × B) => tr X) := by
    unfold tr
    exact Complex.continuous_re.comp (continuous_id.matrix_trace)
  obtain ⟨Xs, ⟨⟨ts, σs⟩, ⟨⟨hts, hσs⟩, hle⟩, rfl⟩, hmin⟩ :=
    hS.exists_isMinOn ⟨_, Set.mem_image_of_mem g hTne⟩ htrc.continuousOn
  have hσsep : IsSeparableDensity σs := p22_mem_K_sep hσs
  have htr_smul : ∀ (t : ℝ) (σ : Mat (A × B)), IsSeparableDensity σ →
      tr ((t : ℂ) • σ) = t := by
    intro t σ hσ
    unfold tr
    rw [Matrix.trace_smul, p22_sepDensity_trace hσ, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hts_tr : tr (g (ts, σs)) = ts := htr_smul ts σs hσsep
  -- the minimum
  have hleast : IsLeast (stateConeObjectives rho) ts := by
    refine ⟨⟨g (ts, σs), p22_sepDensity_smul hσsep hts.1, hle, hts_tr.symm⟩, ?_⟩
    rintro v ⟨X, hXsep, hXle, rfl⟩
    obtain ⟨t, ht0, σ, hσK, rfl⟩ := p22_sepPos_decomp hσ0 hXsep
    rw [htr_smul t σ (p22_mem_K_sep hσK)]
    by_cases htc : t ≤ c
    · have := hmin (Set.mem_image_of_mem g (show (t, σ) ∈ T from ⟨⟨⟨ht0, htc⟩, hσK⟩, hXle⟩))
      simp only [Set.mem_ofPred_eq] at this
      rw [hts_tr, htr_smul t σ (p22_mem_K_sep hσK)] at this
      exact this
    · exact hts.2.trans (le_of_not_ge htc)
  have hw : wSep rho = ts := hleast.csInf_eq
  refine ⟨?_, hw ▸ hleast⟩
  rw [hw]
  -- ts ≥ 1
  have hts1 : 1 ≤ ts := by
    have h1 := (show (g (ts, σs) - rho).PosSemidef from hle).trace_nonneg
    rw [Matrix.trace_sub, Complex.nonneg_iff] at h1
    have h2 := h1.1
    rw [Complex.sub_re, hrho.2, Complex.one_re] at h2
    have : (g (ts, σs)).trace.re = ts := hts_tr
    linarith
  have htspos : 0 < ts := by linarith
  have helog : elog ts = ((Real.logb 2 ts : ℝ) : EReal) := by
    simp [elog, htspos]
  rw [helog]
  unfold eMax
  apply le_antisymm
  · refine sInf_le_of_le (b := maxRelative rho σs) ⟨σs, hσsep, rfl⟩ ?_
    unfold maxRelative
    apply sInf_le
    refine ⟨Real.logb 2 ts, rfl, ?_⟩
    rw [Real.rpow_logb (by norm_num) (by norm_num) htspos]
    exact hle
  · apply le_sInf
    rintro v ⟨σ, hσ, rfl⟩
    unfold maxRelative
    apply le_sInf
    rintro v ⟨l, rfl, hl⟩
    rw [EReal.coe_le_coe_iff]
    rw [Real.logb_le_iff_le_rpow (by norm_num) htspos]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
    have := hleast.2 ⟨_, p22_sepDensity_smul hσ hpos, hl, rfl⟩
    rw [htr_smul _ σ hσ] at this
    exact this

end
