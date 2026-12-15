-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P13.diamond_dominatesTrace
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:38:52.399302+00:00
-- url     : https://prove2.me/submissions/5c1c06d8-11d7-433f-b3de-bc3ca151bfbc

import Definitions.hex_18.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P13

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P13
open Polynomial Matrix

attribute [local instance] Classical.propDecidable Classical.decEq

section dd
variable {I : Type*} [Fintype I] [DecidableEq I]


noncomputable def ddTsum (φ : ℝ → ℝ) (q : ℂ[X]) : ℝ := (q.roots.map fun z => φ z.re).sum

lemma dd_trace_cfc_re (M : Matrix I I ℂ) (hM : M.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ M).trace).re = ddTsum φ M.charpoly := by
  rw [ddTsum, hM.roots_charpoly_eq_eigenvalues, hM.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Multiset.map_map, Function.comp_def, Matrix.trace_diagonal]

lemma dd_trace_cfc_conj (W : Matrix I I ℂ) (hW : star W * W = 1) (d : I → ℝ) (φ : ℝ → ℝ) :
    (W * diagonal (fun s => (d s : ℂ)) * star W).IsHermitian ∧
    ((cfc φ (W * diagonal (fun s => (d s : ℂ)) * star W)).trace).re = ∑ s, φ (d s) := by
  have hH : (W * diagonal (fun s => (d s : ℂ)) * star W).IsHermitian := by
    unfold Matrix.IsHermitian
    simp [Matrix.mul_assoc, Matrix.conjTranspose_mul, star_eq_conjTranspose]
    have : star (fun s => (d s : ℂ)) = fun s => (d s : ℂ) := by
      funext s; simp
    rw [this]
  refine ⟨hH, ?_⟩
  rw [dd_trace_cfc_re _ hH]
  have hcp : (W * diagonal (fun s => (d s : ℂ)) * star W).charpoly = ∏ s, (X - C (d s : ℂ)) := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    simp [Matrix.charpoly_diagonal]
  rw [hcp, ddTsum]
  have : (∏ s, (X - C (d s : ℂ))) = ((Finset.univ.val.map (fun s => (d s : ℂ))).map (fun a => X - C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  simp [Multiset.map_map, Function.comp_def]

lemma dd_spectral {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix I I ℂ) * diagonal (fun s => (hA.eigenvalues s : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix I I ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma dd_trace_cfc_eig {A : Matrix I I ℂ} (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ A).trace).re = ∑ s, φ (hA.eigenvalues s) := by
  have h := (dd_trace_cfc_conj (hA.eigenvectorUnitary : Matrix I I ℂ)
    (by simp [Unitary.coe_star_mul_self]) hA.eigenvalues φ).2
  rw [← dd_spectral hA] at h
  exact h


lemma dd_tsum_Xpow (n : ℕ) (q : ℂ[X]) (hq : q ≠ 0) :
    ddTsum Real.sqrt (X ^ n * q) = ddTsum Real.sqrt q := by
  unfold ddTsum
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hq), Polynomial.roots_X_pow]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul]

lemma dd_traceNorm_eq (M : Matrix I I ℂ) :
    traceNorm M = ddTsum Real.sqrt (Mᴴ * M).charpoly := by
  unfold traceNorm
  exact dd_trace_cfc_re _ (Matrix.isHermitian_conjTranspose_mul_self M) _

def ddJ : Matrix (Bool × Bool) Bool ℂ := fun p b => if p.1 = false ∧ p.2 = b then 1 else 0

def ddEmb (A : Matrix Bool Bool ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun p q => if p.1 = false ∧ q.1 = false then A p.2 q.2 else 0

lemma ddJ_conj_mul : ddJᴴ * ddJ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ddJ, Fintype.sum_prod_type, Matrix.one_apply]
  cases a <;> cases b <;> simp

lemma ddEmb_eq (A : Matrix Bool Bool ℂ) : ddEmb A = ddJ * A * ddJᴴ := by
  ext ⟨r, a⟩ ⟨s, b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ddJ, ddEmb, Fintype.sum_prod_type]
  cases r <;> cases s <;> simp [Fintype.sum_bool]

lemma ddEmb_conj_mul (A : Matrix Bool Bool ℂ) :
    (ddEmb A)ᴴ * ddEmb A = ddJ * (Aᴴ * A) * ddJᴴ := by
  rw [ddEmb_eq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ddJᴴ ddJ, ddJ_conj_mul, Matrix.one_mul]

lemma dd_traceNorm_emb (A : Matrix Bool Bool ℂ) : traceNorm (ddEmb A) = traceNorm A := by
  rw [dd_traceNorm_eq, dd_traceNorm_eq, ddEmb_conj_mul]
  have h := Matrix.charpoly_mul_comm' ddJ ((Aᴴ * A) * ddJᴴ)
  have e : (Aᴴ * A) * ddJᴴ * ddJ = Aᴴ * A := by
    rw [Matrix.mul_assoc, ddJ_conj_mul, Matrix.mul_one]
  rw [e, ← Matrix.mul_assoc] at h
  have h2 : (ddJ * (Aᴴ * A) * ddJᴴ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have h1 : (Aᴴ * A).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have := congrArg (ddTsum Real.sqrt) h
  rw [dd_tsum_Xpow _ _ h2, dd_tsum_Xpow _ _ h1] at this
  exact this



lemma dd_traceNorm_le (M : Matrix I I ℂ) :
    traceNorm M ≤ (Fintype.card I + ∑ i, ∑ j, ‖M i j‖ ^ 2) / 2 := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self M
  have hpos := (Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  have h1 : traceNorm M = ∑ s, Real.sqrt (hA.eigenvalues s) := by
    unfold traceNorm; exact dd_trace_cfc_eig hA _
  have h2 : ∑ s, hA.eigenvalues s = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    have := congrArg Complex.re hA.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum] at this
    simp at this
    rw [← this]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, ← h2]
  have : ∀ s, Real.sqrt (hA.eigenvalues s) ≤ (1 + hA.eigenvalues s) / 2 := by
    intro s
    have := hpos s
    nlinarith [Real.sq_sqrt this, sq_nonneg (Real.sqrt (hA.eigenvalues s) - 1)]
  calc ∑ s, Real.sqrt (hA.eigenvalues s) ≤ ∑ s, (1 + hA.eigenvalues s) / 2 :=
        Finset.sum_le_sum fun s _ => this s
    _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]; simp

lemma dd_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ) (h : σ.PosSemidef)
    (ht : σ.trace = 1) (i j : ι) : ‖σ i j‖ ≤ 1 := by
  have hH := h.isHermitian
  have hev := h.eigenvalues_nonneg
  have hsum : ∑ s, hH.eigenvalues s = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [ht] at this
    have := congrArg Complex.re this
    simpa [Complex.re_sum] using this.symm
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := by simp [hU]
  have hrow : ∀ a s, ‖U a s‖ ≤ 1 := by
    intro a s
    have h1 : ∑ t, U a t * star (U a t) = 1 := by
      have := congrFun (congrFun hUU a) a
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have h2 : (U a s * star (U a s)).re ≤ 1 := by
      have := congrArg Complex.re h1
      rw [Complex.re_sum, Complex.one_re] at this
      rw [← this]
      refine Finset.single_le_sum (f := fun t => (U a t * star (U a t)).re) (fun t _ => ?_) (Finset.mem_univ s)
      simp [Complex.mul_re]; nlinarith [sq_nonneg (U a t).re, sq_nonneg (U a t).im]
    have h3 : (U a s * star (U a s)).re = ‖U a s‖ ^ 2 := by
      have := Complex.mul_conj (U a s)
      rw [show star (U a s) = (starRingEnd ℂ) (U a s) from rfl, this, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_re _
    nlinarith [norm_nonneg (U a s)]
  have e : σ i j = ∑ s, U i s * (hH.eigenvalues s : ℂ) * star (U j s) := by
    have := congrFun (congrFun (dd_spectral hH) i) j
    rw [this]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, hU]
  rw [e]
  calc ‖∑ s, U i s * (hH.eigenvalues s : ℂ) * star (U j s)‖
      ≤ ∑ s, ‖U i s * (hH.eigenvalues s : ℂ) * star (U j s)‖ := norm_sum_le _ _
    _ ≤ ∑ s, hH.eigenvalues s := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hev s)]
        have := hrow i s; have := hrow j s
        have := hev s
        have h0 := norm_nonneg (U i s); have h0' := norm_nonneg (U j s)
        calc ‖U i s‖ * hH.eigenvalues s * ‖U j s‖ ≤ 1 * hH.eigenvalues s * 1 := by gcongr
          _ = _ := by ring
    _ = 1 := hsum


lemma dd_kraus_zero (E : QubitMap) (hE : IsChannel E) : E 0 = 0 := by
  obtain ⟨m, K, _, hK⟩ := hE
  rw [hK]; simp [krausApply]

lemma dd_kraus_bound (E F : QubitMap) (hE : IsChannel E) (hF : IsChannel F) :
    ∃ C : ℝ, ∀ B : Matrix Bool Bool ℂ, (∀ k l, ‖B k l‖ ≤ 1) → ∀ i j, ‖(E B - F B) i j‖ ≤ C := by
  obtain ⟨m, K, _, hK⟩ := hE
  obtain ⟨m', K', _, hK'⟩ := hF
  let Φ : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ :=
    { toFun := fun B => E B - F B
      map_add' := by
        intro x y
        rw [hK, hK', hK, hK', hK, hK']
        simp only [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro c x
        rw [hK, hK', hK, hK']
        simp only [krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply,
          smul_sub] }
  refine ⟨∑ i, ∑ j, ∑ k, ∑ l, ‖Φ (Matrix.single k l 1) i j‖, fun B hB i j => ?_⟩
  have hdec : B = ∑ k, ∑ l, B k l • (Matrix.single k l (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ext a b
    simp [Matrix.single_apply]
  have h1 : (E B - F B) = ∑ k, ∑ l, B k l • Φ (Matrix.single k l (1 : ℂ)) := by
    show Φ B = _
    conv_lhs => rw [hdec]
    simp only [map_sum, map_smul]
  rw [h1]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc ‖∑ k, ∑ l, B k l * Φ (Matrix.single k l 1) i j‖
      ≤ ∑ k, ∑ l, ‖B k l * Φ (Matrix.single k l 1) i j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
    _ ≤ ∑ k, ∑ l, ‖Φ (Matrix.single k l 1) i j‖ := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul]
        have := hB k l
        have := norm_nonneg (Φ (Matrix.single k l 1) i j)
        nlinarith
    _ ≤ ∑ j, ∑ k, ∑ l, ‖Φ (Matrix.single k l 1) i j‖ := by
        refine Finset.single_le_sum (f := fun j => ∑ k, ∑ l, ‖Φ (Matrix.single k l (1:ℂ)) i j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, ‖Φ (Matrix.single k l 1) i j‖ := by
        refine Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, ‖Φ (Matrix.single k l (1:ℂ)) i j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma dd_emb_density (ρ : Matrix Bool Bool ℂ) (h : IsDensityMatrix ρ) : IsDensityMatrix (ddEmb ρ) := by
  obtain ⟨hP, ht⟩ := h
  refine ⟨?_, ?_⟩
  · rw [ddEmb_eq]; exact hP.mul_mul_conjTranspose_same ddJ
  · rw [ddEmb_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ddJ_conj_mul, Matrix.one_mul]
    exact ht

lemma dd_idTensor_emb (E F : QubitMap) (hE : IsChannel E) (hF : IsChannel F)
    (ρ : Matrix Bool Bool ℂ) :
    idTensorSuperop (R := Bool) E (ddEmb ρ) - idTensorSuperop (R := Bool) F (ddEmb ρ)
      = ddEmb (E ρ - F ρ) := by
  ext ⟨r, a⟩ ⟨s, b⟩
  simp only [Matrix.sub_apply, idTensorSuperop, Matrix.of_apply, ddEmb]
  by_cases h : r = false ∧ s = false
  · obtain ⟨rfl, rfl⟩ := h
    simp
    rfl
  · have h0 : (Matrix.of fun i i' : Bool => (if (r = false ∧ s = false) then ρ i i' else 0 : ℂ)) = 0 := by
      ext i i'; simp [h]
    simp only [h, if_false]
    have z : (Matrix.of fun _ _ : Bool => (0:ℂ)) = 0 := rfl
    rw [z, dd_kraus_zero E hE, dd_kraus_zero F hF]; simp



lemma dd_traceNorm_nonneg (M : Matrix I I ℂ) : 0 ≤ traceNorm M := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self M
  unfold traceNorm
  rw [dd_trace_cfc_eig hA]
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

end dd

theorem solution (E F : QubitMap) (hE : IsChannel E) (hF : IsChannel F) :
    channelTraceDistance E F ≤ channelDiamondDistance E F := by
  obtain ⟨C, hC⟩ := dd_kraus_bound E F hE hF
  have hbdd : BddAbove {v | ∃ rho : ResourceOp, IsDensityMatrix rho ∧
      v = traceNorm (idTensorSuperop (R := Bool) E rho - idTensorSuperop (R := Bool) F rho)} := by
    refine ⟨(Fintype.card (Bool × Bool) +
      Fintype.card (Bool × Bool) * Fintype.card (Bool × Bool) * C ^ 2) / 2, ?_⟩
    rintro v ⟨ρ, ⟨hP, ht⟩, rfl⟩
    refine (dd_traceNorm_le _).trans ?_
    have hle : ∑ p, ∑ q, ‖(idTensorSuperop (R := Bool) E ρ - idTensorSuperop (R := Bool) F ρ) p q‖ ^ 2
        ≤ ∑ p : Bool × Bool, ∑ q : Bool × Bool, C ^ 2 := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
      have hb : ‖(E (Matrix.of fun i i' => ρ (p.1, i) (q.1, i')) -
          F (Matrix.of fun i i' => ρ (p.1, i) (q.1, i'))) p.2 q.2‖ ≤ C :=
        hC _ (fun k l => dd_entry_le ρ hP ht _ _) _ _
      have : (idTensorSuperop (R := Bool) E ρ - idTensorSuperop (R := Bool) F ρ) p q =
          (E (Matrix.of fun i i' => ρ (p.1, i) (q.1, i')) -
          F (Matrix.of fun i i' => ρ (p.1, i) (q.1, i'))) p.2 q.2 := rfl
      rw [this]
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    have key : (Fintype.card (Bool × Bool) : ℝ) +
        ∑ p, ∑ q, ‖(idTensorSuperop (R := Bool) E ρ - idTensorSuperop (R := Bool) F ρ) p q‖ ^ 2 ≤
        (Fintype.card (Bool × Bool) : ℝ) +
          Fintype.card (Bool × Bool) * Fintype.card (Bool × Bool) * C ^ 2 := by
      nlinarith [hle]
    exact div_le_div_of_nonneg_right key (by norm_num)
  unfold channelTraceDistance channelDiamondDistance
  refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
  · rintro v ⟨ρ, hρ, rfl⟩
    refine le_csSup hbdd ⟨ddEmb ρ, dd_emb_density ρ hρ, ?_⟩
    rw [dd_idTensor_emb E F hE hF, dd_traceNorm_emb]
  · rintro v ⟨ρ, hρ, rfl⟩
    exact dd_traceNorm_nonneg _
