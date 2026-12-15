-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Frontier30.P13.valueDomain
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:45:01.659426+00:00
-- url     : https://prove2.me/submissions/e0395f95-b1b3-462c-97e4-1138cea4bbb6

import Definitions.hex_4b.hex_21.Def_QAlgorithms_Papers_Independent_Frontier30_P13

noncomputable section
open Filter Matrix
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify physicalCovariance)
open scoped ComplexOrder
attribute [local instance] Classical.decEq
attribute [local instance] Classical.propDecidable
namespace QAlgorithms.Papers.Independent.Frontier30.P13

lemma cmv {I : Type*} [Fintype I] (G : Matrix I I ℝ) (x : I → ℝ) :
    complexify G *ᵥ (fun i => (x i : ℂ)) = fun i => ((G *ᵥ x) i : ℂ) := by
  ext i; simp [complexify, Matrix.mulVec, dotProduct]

lemma pd_of_phys {I : Type*} [Fintype I] (G J : Matrix I I ℝ) (hJt : Jᵀ = -J)
    (hJi : ∀ v, J *ᵥ v = 0 → v = 0) (hG : physicalCovariance G J) : G.PosDef := by
  obtain ⟨hs, hP⟩ := hG
  have hsym : G.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x hx => ?_⟩
  have hxJ : x ⬝ᵥ J *ᵥ x = 0 := by
    have : x ⬝ᵥ J *ᵥ x = - (x ⬝ᵥ J *ᵥ x) := by
      calc x ⬝ᵥ J *ᵥ x = (Jᵀ *ᵥ x) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = - (x ⬝ᵥ J *ᵥ x) := by rw [hJt, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  set xc : I → ℂ := fun i => (x i : ℂ) with hxc
  have hform : star xc ⬝ᵥ ((complexify G - Complex.I • complexify J) *ᵥ xc)
      = ((x ⬝ᵥ G *ᵥ x : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, cmv, cmv]
    have h1 : star xc = fun i => (x i : ℂ) := by ext i; simp [hxc]
    rw [h1]
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : ∑ i, (x i : ℂ) * ((J *ᵥ x) i : ℂ) = 0 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) hxJ
      simpa [dotProduct] using this
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ Complex.I]
    rw [← Finset.mul_sum, h2]
    simp
  have hnn := hP.dotProduct_mulVec_nonneg xc
  rw [hform] at hnn
  have hge : 0 ≤ x ⬝ᵥ G *ᵥ x := by
    have := (Complex.zero_le_real).mp hnn
    exact this
  rcases hge.lt_or_eq with h | h
  · simpa using h
  · exfalso
    have h0 : star xc ⬝ᵥ ((complexify G - Complex.I • complexify J) *ᵥ xc) = 0 := by
      rw [hform, ← h]; simp
    rw [hP.dotProduct_mulVec_zero_iff] at h0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, cmv, cmv] at h0
    apply hx
    apply hJi
    ext i
    have := congrFun h0 i
    simp at this
    -- this : ↑(G x) i - I * ↑(J x) i = 0
    have hre := congrArg Complex.im this
    simpa using hre

lemma exists_le_smul_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (G : Matrix I I ℝ) (hG : G.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (G - c • (1 : Matrix I I ℝ)).PosSemidef := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ (fun i => hG.isHermitian.eigenvalues i)
    Finset.univ_nonempty
  refine ⟨hG.isHermitian.eigenvalues i0, hG.eigenvalues_pos i0, ?_⟩
  have hsp := hG.isHermitian.spectral_theorem
  set U := (hG.isHermitian.eigenvectorUnitary : Matrix I I ℝ) with hU
  have hUU : U * star U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hG.isHermitian.eigenvectorUnitary.2
    simpa [hU] using this
  have hD : (Matrix.diagonal (fun i => hG.isHermitian.eigenvalues i - hG.isHermitian.eigenvalues i0)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; simpa using hi0 i (Finset.mem_univ _)
  have := hD.mul_mul_conjTranspose_same U
  have hsp' : G = U * Matrix.diagonal (fun i => hG.isHermitian.eigenvalues i) * star U := by
    have h := hsp
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [hU, Function.comp_def] using h
  have e : Uᴴ = star U := rfl
  rw [e] at this
  have key : (G - hG.isHermitian.eigenvalues i0 • (1 : Matrix I I ℝ)) =
      U * Matrix.diagonal (fun i => hG.isHermitian.eigenvalues i - hG.isHermitian.eigenvalues i0) * star U := by
    have h1 : Matrix.diagonal (fun i => hG.isHermitian.eigenvalues i - hG.isHermitian.eigenvalues i0)
        = Matrix.diagonal (fun i => hG.isHermitian.eigenvalues i) - hG.isHermitian.eigenvalues i0 • (1 : Matrix I I ℝ) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU, ← hsp']
  rw [key]; exact this

lemma phaseJ_t (A : Type*) : (phaseJ A)ᵀ = -phaseJ A := by
  ext ⟨a, p⟩ ⟨b, q⟩
  by_cases h : a = b
  · subst h; cases p <;> cases q <;> simp [phaseJ]
  · simp [phaseJ, h, Ne.symm h]

lemma phaseJ_sq (A : Type*) [Fintype A] [DecidableEq (ModeQuadrature A)] : phaseJ A * phaseJ A = -1 := by
  ext ⟨a, p⟩ ⟨b, q⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases h : a = b
  · subst h; cases p <;> cases q <;> simp [phaseJ, Matrix.one_apply]
  · simp only [phaseJ, h, Matrix.one_apply]
    simp
    rw [Matrix.one_apply_ne (by simp [h]), neg_zero]
    apply Finset.sum_eq_zero; intro x _; by_cases hx : x = b <;> simp [hx, h]

lemma bipJ_t (A B : Type*) : (bipJ A B)ᵀ = -bipJ A B := by
  simp [bipJ, Matrix.fromBlocks_transpose, phaseJ_t, Matrix.fromBlocks_neg]

lemma bipJ_sq (A B : Type*) [Fintype A] [Fintype B] [DecidableEq (BipPhase A B)] : bipJ A B * bipJ A B = -1 := by
  simp only [bipJ, Matrix.fromBlocks_multiply, phaseJ_sq]
  ext (i|i) (j|j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]

lemma inj_of_sq {I : Type*} [Fintype I] [DecidableEq I] (J : Matrix I I ℝ) (h : J * J = -1) :
    ∀ v, J *ᵥ v = 0 → v = 0 := by
  intro v hv
  have : (J * J) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hv]; simp
  rw [h, Matrix.neg_mulVec, Matrix.one_mulVec, neg_eq_zero] at this
  exact this

lemma one_phys {I : Type*} [Fintype I] [DecidableEq I] (J : Matrix I I ℝ) (ht : Jᵀ = -J) (h : J * J = -1) :
    physicalCovariance (1 : Matrix I I ℝ) J := by
  refine ⟨by simp, ?_⟩
  set H : Matrix I I ℂ := Complex.I • complexify J with hH
  have hc : complexify (1 : Matrix I I ℝ) = 1 := by
    ext i j; by_cases e : i = j <;> simp [complexify, Matrix.one_apply, e]
  have hHh : Hᴴ = H := by
    ext i j
    simp [hH, complexify, Matrix.conjTranspose_apply]
    have := congrFun (congrFun ht j) i
    simp at this
    rw [this]; simp
  have hHH : H * H = 1 := by
    have : complexify (J * J) = complexify J * complexify J := by
      ext i j; simp [complexify, Matrix.mul_apply]
    have h2 : complexify (J * J) = -1 := by
      rw [h]; ext i j; by_cases e : i = j <;> simp [complexify, Matrix.one_apply, e]
    rw [hH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← this, h2]; simp
  rw [hc]
  have := Matrix.posSemidef_conjTranspose_mul_self (1 - H)
  have e : (1 - H)ᴴ * (1 - H) = (2 : ℂ) • (1 - H) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hHH]
    ext i j; simp; ring
  rw [e] at this
  have h3 := this.smul (show (0:ℂ) ≤ ((1/2:ℝ):ℂ) from Complex.zero_le_real.mpr (by norm_num))
  have h4 : ((1/2:ℝ):ℂ) • ((2:ℂ) • (1 - H)) = 1 - H := by
    rw [smul_smul]; norm_num
  rw [h4] at h3
  exact h3

lemma isClosed_psd {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R] [StarRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] [OrderClosedTopology R]
    [StarOrderedRing R] [T2Space R] :
    IsClosed {N : Matrix n n R | N.PosSemidef} := by
  have : {N : Matrix n n R | N.PosSemidef} =
      {N | N.IsHermitian} ∩ ⋂ x : n → R, {N | 0 ≤ star x ⬝ᵥ (N *ᵥ x)} := by
    ext N; simp [Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [this]
  refine IsClosed.inter ?_ (isClosed_iInter fun x => ?_)
  · have : {N : Matrix n n R | N.IsHermitian} = {N | Nᴴ = N} := rfl
    rw [this]
    exact isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id
  · refine isClosed_le continuous_const ?_
    simp only [dotProduct, Matrix.mulVec]
    fun_prop

lemma isClosed_phys {I : Type*} [Fintype I] (J : Matrix I I ℝ) :
    IsClosed {M : Matrix I I ℝ | physicalCovariance M J} := by
  have hc : Continuous (fun M : Matrix I I ℝ => complexify M) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [complexify]
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  refine IsClosed.inter (isClosed_eq (Continuous.matrix_transpose continuous_id) continuous_id) ?_
  exact isClosed_psd.preimage (hc.sub continuous_const)

lemma entry_bound {n : Type*} [Fintype n] (M : Matrix n n ℝ) (hM : M.PosSemidef) (C : ℝ)
    (h : ∀ i, M i i ≤ C) (i j : n) : |M i j| ≤ C := by
  have h2 := (hM.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at h2
  simp at h2
  have hs : M j i = M i j := by
    have := hM.isHermitian
    have := congrFun (congrFun this i) j
    simpa using this
  rw [hs] at h2
  have hi := hM.diag_nonneg (i := i)
  have hj := hM.diag_nonneg (i := j)
  have hC : 0 ≤ C := hi.trans (h i)
  have : M i j ^ 2 ≤ C ^ 2 := by
    have : M i i * M j j ≤ C * C := mul_le_mul (h i) (h j) hj hC
    nlinarith
  exact abs_le_of_sq_le_sq' this hC |> fun h => abs_le.mpr h

lemma diag_le_of {I : Type*} [Fintype I] (G N : Matrix I I ℝ) (p : ℝ) (hp : 0 < p)
    (hN : N.PosSemidef) (h : (G - p • N).PosSemidef) (i : I) : N i i ≤ G i i / p := by
  have := h.diag_nonneg (i := i)
  simp at this
  rw [le_div_iff₀ hp]; linarith

lemma phys_psd {X : Type*} [Fintype X] [DecidableEq X] (J : Matrix X X ℝ) (hJt : Jᵀ = -J) (hJ : J * J = -1)
    (M : Matrix X X ℝ) (hM : physicalCovariance M J) : M.PosSemidef :=
  (pd_of_phys M J hJt (inj_of_sq J hJ) hM).posSemidef

lemma box_compact {X : Type*} [Fintype X] (C : ℝ) :
    IsCompact {M : Matrix X X ℝ | ∀ i j, |M i j| ≤ C} := by
  have := (isCompact_univ_pi fun i : X => isCompact_univ_pi fun j : X =>
    (isCompact_Icc : IsCompact (Set.Icc (-C) C)))
  have h : {M : Matrix X X ℝ | ∀ i j, |M i j| ≤ C} =
      Set.univ.pi (fun i : X => Set.univ.pi fun j : X => Set.Icc (-C) C) := by
    ext M
    constructor
    · intro h i _ j _
      exact abs_le.mp (h i j)
    · intro h i j
      exact abs_le.mpr (h i (Set.mem_univ _) j (Set.mem_univ _))
  rw [h]; exact this

theorem solution_aux {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (G : Matrix (BipPhase A B) (BipPhase A B) ℝ)
    (hG : physicalCovariance G (bipJ A B)) :
    0 < valueV G ∧ valueV G ≤ 1 ∧
    IsGreatest {p | feasibleScale G p} (valueV G) := by
  classical
  have hPD := pd_of_phys G (bipJ A B) (bipJ_t A B) (inj_of_sq _ (bipJ_sq A B)) hG
  haveI : Nonempty (BipPhase A B) := ⟨Sum.inl (Classical.arbitrary A, true)⟩
  obtain ⟨c, hc, hcP⟩ := exists_le_smul_one G hPD
  set p0 : ℝ := min c 1 with hp0
  have hp0pos : 0 < p0 := lt_min hc one_pos
  have physA1 := one_phys (phaseJ A) (phaseJ_t A) (phaseJ_sq A)
  have physB1 := one_phys (phaseJ B) (phaseJ_t B) (phaseJ_sq B)
  have hp0F : feasibleScale G p0 := by
    refine ⟨hp0pos.le, min_le_right _ _, 1, 1, physA1, physB1, ?_⟩
    rw [Matrix.fromBlocks_one]
    have : G - p0 • (1 : Matrix (BipPhase A B) (BipPhase A B) ℝ)
        = (G - c • 1) + (c - p0) • 1 := by
      rw [sub_smul]; abel
    rw [this]
    exact hcP.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (min_le_left c 1)))
  set M0 : ℝ := ∑ i, |G i i| with hM0
  set C : ℝ := M0 / p0 with hC
  let K : Set (ℝ × Matrix (ModeQuadrature A) (ModeQuadrature A) ℝ ×
      Matrix (ModeQuadrature B) (ModeQuadrature B) ℝ) :=
    {q | p0 ≤ q.1 ∧ q.1 ≤ 1 ∧ physicalCovariance q.2.1 (phaseJ A) ∧
      physicalCovariance q.2.2 (phaseJ B) ∧
      (G - q.1 • Matrix.fromBlocks q.2.1 0 0 q.2.2).PosSemidef}
  have hKclosed : IsClosed K := by
    have h1 : IsClosed {q : ℝ × Matrix (ModeQuadrature A) (ModeQuadrature A) ℝ ×
      Matrix (ModeQuadrature B) (ModeQuadrature B) ℝ | p0 ≤ q.1} :=
      isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {q : ℝ × Matrix (ModeQuadrature A) (ModeQuadrature A) ℝ ×
      Matrix (ModeQuadrature B) (ModeQuadrature B) ℝ | q.1 ≤ 1} :=
      isClosed_le continuous_fst continuous_const
    have h3 : IsClosed {q : ℝ × Matrix (ModeQuadrature A) (ModeQuadrature A) ℝ ×
      Matrix (ModeQuadrature B) (ModeQuadrature B) ℝ | physicalCovariance q.2.1 (phaseJ A)} :=
      (isClosed_phys (phaseJ A)).preimage (continuous_fst.comp continuous_snd)
    have h4 : IsClosed {q : ℝ × Matrix (ModeQuadrature A) (ModeQuadrature A) ℝ ×
      Matrix (ModeQuadrature B) (ModeQuadrature B) ℝ | physicalCovariance q.2.2 (phaseJ B)} :=
      (isClosed_phys (phaseJ B)).preimage (continuous_snd.comp continuous_snd)
    have h5 : IsClosed {q : ℝ × Matrix (ModeQuadrature A) (ModeQuadrature A) ℝ ×
      Matrix (ModeQuadrature B) (ModeQuadrature B) ℝ |
        (G - q.1 • Matrix.fromBlocks q.2.1 0 0 q.2.2).PosSemidef} := by
      refine isClosed_psd.preimage ?_
      refine continuous_const.sub (continuous_fst.smul ?_)
      exact Continuous.matrix_fromBlocks (continuous_fst.comp continuous_snd) continuous_const
        continuous_const (continuous_snd.comp continuous_snd)
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hM0nn : 0 ≤ M0 := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hbd : ∀ q ∈ K, (∀ i j, |q.2.1 i j| ≤ C) ∧ (∀ i j, |q.2.2 i j| ≤ C) := by
    intro q hq
    obtain ⟨hq1, hq2, hqA, hqB, hqP⟩ := hq
    have hpA := phys_psd _ (phaseJ_t A) (phaseJ_sq A) _ hqA
    have hpB := phys_psd _ (phaseJ_t B) (phaseJ_sq B) _ hqB
    have hGi : ∀ i, G i i ≤ M0 := fun i =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |G i i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i))
    have gen : ∀ x : ℝ, 0 ≤ x → q.1 * x ≤ M0 → x ≤ C := by
      intro x hx h
      rw [hC, le_div_iff₀ hp0pos]
      nlinarith
    constructor
    · refine entry_bound _ hpA C (fun i => gen _ hpA.diag_nonneg ?_)
      have := hqP.diag_nonneg (i := Sum.inl i)
      simp at this
      linarith [hGi (Sum.inl i)]
    · refine entry_bound _ hpB C (fun i => gen _ hpB.diag_nonneg ?_)
      have := hqP.diag_nonneg (i := Sum.inr i)
      simp at this
      linarith [hGi (Sum.inr i)]
  have hKsub : K ⊆ Set.Icc p0 1 ×ˢ ({M | ∀ i j, |M i j| ≤ C} ×ˢ {M | ∀ i j, |M i j| ≤ C}) := by
    intro q hq
    exact ⟨⟨hq.1, hq.2.1⟩, hbd q hq⟩
  have hKc : IsCompact K :=
    (isCompact_Icc.prod ((box_compact C).prod (box_compact C))).of_isClosed_subset hKclosed hKsub
  have hF'c : IsCompact (Prod.fst '' K) := hKc.image continuous_fst
  have hp0K : p0 ∈ Prod.fst '' K := by
    obtain ⟨_, _, GA, GB, hA, hB, hP⟩ := hp0F
    exact ⟨(p0, GA, GB), ⟨le_rfl, min_le_right _ _, hA, hB, hP⟩, rfl⟩
  obtain ⟨m, hm⟩ := hF'c.exists_isGreatest ⟨p0, hp0K⟩
  have hmF : feasibleScale G m := by
    obtain ⟨q, ⟨hq1, hq2, hqA, hqB, hqP⟩, hqm⟩ := hm.1
    have hq : q.1 = m := hqm
    refine ⟨hp0pos.le.trans (hq ▸ hq1), hq ▸ hq2, q.2.1, q.2.2, hqA, hqB, ?_⟩
    rw [← hq]; exact hqP
  have hgr : IsGreatest {p | feasibleScale G p} m := by
    refine ⟨hmF, fun p hp => ?_⟩
    by_cases h : p0 ≤ p
    · obtain ⟨hp1, hp2, GA, GB, hA, hB, hP⟩ := hp
      exact hm.2 ⟨(p, GA, GB), ⟨h, hp2, hA, hB, hP⟩, rfl⟩
    · exact (not_le.mp h).le.trans (hm.2 hp0K)
  have hV : valueV G = m := hgr.csSup_eq
  rw [hV]
  exact ⟨lt_of_lt_of_le hp0pos (hm.2 hp0K), hmF.2.1, hgr⟩

end QAlgorithms.Papers.Independent.Frontier30.P13

open QAlgorithms.Papers.Independent.Frontier30.P13

theorem solution {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (G : Matrix (BipPhase A B) (BipPhase A B) ℝ)
    (hG : physicalCovariance G (bipJ A B)) :
    0 < valueV G ∧ valueV G ≤ 1 ∧
    IsGreatest {p | feasibleScale G p} (valueV G) :=
  solution_aux G hG

end
