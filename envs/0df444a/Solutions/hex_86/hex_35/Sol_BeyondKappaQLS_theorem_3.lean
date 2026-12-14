-- Prove2me | solution 1 for BeyondKappaQLS.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T18:13:16.558527+00:00
-- url     : https://prove2.me/submissions/83b089cf-e5c6-40b5-9014-6de7b7528269

import Mathlib
import Definitions.hex_e0.hex_7b.Def_BeyondKappaQLS_Palais
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query


set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator ComplexOrder Polynomial








private theorem matrix_cfc_gram_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (f : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ μ ∈ spectrum ℝ (Aᴴ * A), ‖f μ * μ * f μ‖ ≤ t ^ 2) :
    ‖A * cfc f (Aᴴ * A)‖ ≤ t := by
  let G := Aᴴ * A
  let Q := cfc f G
  have hH : G.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have hfinite : (spectrum ℝ G).Finite := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hf : ContinuousOn f (spectrum ℝ G) := hfinite.continuousOn _
  have hi : ContinuousOn (id : ℝ → ℝ) (spectrum ℝ G) := continuous_id.continuousOn
  have hq : Qᴴ = Q := by
    change star (cfc f G) = cfc f G
    simpa using (cfc_star f G).symm
  have hmul : Q * G * Q = cfc (fun μ => f μ * μ * f μ) G := by
    have h₁ : cfc (fun μ => f μ * μ) G = Q * G := by
      change cfc (fun μ => f μ * id μ) G = _
      rw [cfc_mul f (id : ℝ → ℝ) G hf hi, cfc_id ℝ G hH.isSelfAdjoint]
    rw [cfc_mul (fun μ => f μ * μ) f G (hf.mul hi) hf, h₁]
  have hprod : (A * Q)ᴴ * (A * Q) = cfc (fun μ => f μ * μ * f μ) G := by
    rw [conjTranspose_mul, hq, ← hmul]
    simp only [G, Matrix.mul_assoc]
  have hbound : ‖(A * Q)ᴴ * (A * Q)‖ ≤ t ^ 2 := by
    rw [hprod]
    exact norm_cfc_le (sq_nonneg t) h
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hbound
  change ‖A * Q‖ ≤ t
  nlinarith [norm_nonneg (A * Q)]

private theorem matrix_cfc_cut_complement {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ μ ∈ spectrum ℝ (Aᴴ * A), 0 ≤ μ ∧ Real.sqrt μ ≤ 1) :
    let P := cfc (fun μ : ℝ => (Set.Icc t 1).indicator (fun _ => (1 : ℝ)) (Real.sqrt μ)) (Aᴴ * A)
    let Q := 1 - P
    Q * Q = Q ∧ ‖A * Q‖ ≤ t := by
  classical
  let G := Aᴴ * A
  let g : ℝ → ℝ := fun μ => (Set.Icc t 1).indicator (fun _ => (1 : ℝ)) (Real.sqrt μ)
  let f : ℝ → ℝ := fun μ => 1 - g μ
  let Q : Matrix n n ℂ := 1 - cfc g G
  change Q * Q = Q ∧ ‖A * Q‖ ≤ t
  have hH : G.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have hfinite : (spectrum ℝ G).Finite := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hf : ContinuousOn f (spectrum ℝ G) := hfinite.continuousOn _
  have hg : ContinuousOn g (spectrum ℝ G) := hfinite.continuousOn _
  have hQ : Q = cfc f G := by
    change 1 - cfc g G = cfc (fun μ => 1 - g μ) G
    rw [cfc_sub _ g G continuousOn_const hg, cfc_const_one ℝ G hH.isSelfAdjoint]
  rw [hQ]
  constructor
  · rw [← cfc_mul f f G hf hf]
    apply cfc_congr
    intro μ _
    by_cases hμ : Real.sqrt μ ∈ Set.Icc t 1
    · simp only [f, g, Set.indicator_of_mem hμ, sub_self, zero_mul]
    · simp only [f, g, Set.indicator_of_notMem hμ, sub_zero, one_mul]
  · apply matrix_cfc_gram_bound A f t ht
    intro μ hμ
    obtain ⟨h0, h1⟩ := h μ hμ
    by_cases hi : Real.sqrt μ ∈ Set.Icc t 1
    · simpa only [f, g, Set.indicator_of_mem hi, sub_self, zero_mul, norm_zero] using sq_nonneg t
    · have hlt : Real.sqrt μ < t := by
        exact lt_of_not_ge fun hh => hi ⟨hh, h1⟩
      have hsq := Real.sq_sqrt h0
      have hn := mul_nonneg (sub_nonneg.mpr hlt.le) (add_nonneg ht (Real.sqrt_nonneg μ))
      have hs : μ ≤ t ^ 2 := by nlinarith
      simpa only [f, g, Set.indicator_of_notMem hi, sub_zero, one_mul, mul_one, Real.norm_of_nonneg h0] using hs







private theorem cfc_intertwines_matrices {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hX : X * A = B * X) (f : ℝ → ℝ) :
    X * cfc f A = cfc f B * X := by
  classical
  let s : Finset ℝ := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues
  let q := Lagrange.interpolate s id f
  have hq (t : ℝ) (ht : t ∈ s) : q.eval t = f t :=
    Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) ht
  have hqA : cfc f A = Polynomial.aeval A q := by
    rw [← cfc_polynomial q A hA.isSelfAdjoint]
    apply cfc_congr
    intro t ht
    rw [hA.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨j, rfl⟩ := ht
    exact (hq _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).symm
  have hqB : cfc f B = Polynomial.aeval B q := by
    rw [← cfc_polynomial q B hB.isSelfAdjoint]
    apply cfc_congr
    intro t ht
    rw [hB.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨j, rfl⟩ := ht
    exact (hq _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).symm
  rw [hqA, hqB]
  change SemiconjBy X A B at hX
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, mul_add, add_mul, hp, hq]
  | monomial k u =>
    simp only [Polynomial.aeval_monomial]
    have h := (hX.pow_right k).eq
    calc
      X * (algebraMap ℝ (Matrix n n ℂ) u * A ^ k) =
          (algebraMap ℝ (Matrix n n ℂ) u) * (X * A ^ k) := by
        rw [← mul_assoc, ← Algebra.commutes u X, mul_assoc]
      _ = (algebraMap ℝ (Matrix n n ℂ) u * B ^ k) * X := by
        rw [h, mul_assoc]

private theorem norm_nonneg_v {n : Type*} [Fintype n] (x : n → ℂ) : 0 ≤ vnorm x :=
  norm_nonneg _

private theorem vnorm_smul_eq {n : Type*} [Fintype n] (c : ℂ) (x : n → ℂ) :
    vnorm (c • x) = ‖c‖ * vnorm x := by
  simp only [vnorm, WithLp.toLp_smul, norm_smul]

private theorem vnorm_zero_iff {n : Type*} [Fintype n] (x : n → ℂ) :
    vnorm x = 0 ↔ x = 0 := by
  simp [vnorm]

private theorem vnorm_normalize {n : Type*} [Fintype n] (x : n → ℂ) (hx : x ≠ 0) :
    vnorm (BeyondKappaQLS.normalize x) = 1 := by
  have hp : 0 < vnorm x := lt_of_le_of_ne (norm_nonneg_v x)
    (Ne.symm fun h => hx ((vnorm_zero_iff x).mp h))
  rw [BeyondKappaQLS.normalize, vnorm_smul_eq, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le]
  exact inv_mul_cancel₀ hp.ne'


private theorem left_cut_data {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A)
    (hA1 : opNorm A ≤ 1) (b : Fin N → ℂ) (hb : vnorm b = 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (α : ℝ)
    (hα : effCond A b ε ≤ α) :
    let P := svProjLeft A (Set.Icc α⁻¹ 1)
    0 < α ∧ P.IsHermitian ∧ P * P = P ∧ P *ᵥ b ≠ 0 ∧
      vnorm (b - P *ᵥ b) ≤ ε * vnorm (BeyondKappaQLS.solution A b) / α := by
  classical
  set G := Aᴴ * A
  have hps : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hunit : IsUnit G := (isUnit_star.mpr hA).mul hA
  have hpd : G.PosDef := hps.posDef_iff_isUnit.mpr hunit
  let H := hps.isHermitian
  let σ : Fin N → ℝ := fun i => Real.sqrt (H.eigenvalues i)
  have heigpos (i : Fin N) : 0 < H.eigenvalues i := hpd.eigenvalues_pos i
  have hσ0 (i : Fin N) : 0 < σ i := Real.sqrt_pos.2 (heigpos i)
  have hσ1 (i : Fin N) : σ i ≤ 1 := by
    have hv : ‖H.eigenvectorBasis i‖ = 1 := H.eigenvectorBasis.orthonormal.1 i
    have hEV : Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) G (H.eigenvectorBasis i) =
        H.eigenvalues i • H.eigenvectorBasis i := by
      apply WithLp.ofLp_injective
      simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul] using H.mulVec_eigenvectorBasis i
    have hh := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) G).le_opNorm (H.eigenvectorBasis i)
    rw [hEV, norm_smul, hv, mul_one, mul_one, Real.norm_of_nonneg (heigpos i).le,
      Matrix.l2_opNorm_toEuclideanCLM] at hh
    have hnorm : ‖A‖ ≤ 1 := hA1
    change H.eigenvalues i ≤ ‖Aᴴ * A‖ at hh
    rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hh
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith [norm_nonneg A, mul_nonneg (norm_nonneg A) (sub_nonneg.mpr hnorm)]
  let U : Matrix (Fin N) (Fin N) ℂ := H.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  let coef (S : Set ℝ) (i : Fin N) : ℂ := if σ i ∈ S then 1 else 0
  have hproj (S : Set ℝ) (v : Fin N → ℂ) :
      svProjRight A S *ᵥ v = U *ᵥ (diagonal (coef S) *ᵥ (star U *ᵥ v)) := by
    unfold svProjRight
    change cfc _ G *ᵥ v = _
    rw [H.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [← mulVec_mulVec]
    have hd : (RCLike.ofReal ∘ (fun s : ℝ => S.indicator (fun _ => (1 : ℝ)) (Real.sqrt s)) ∘
        H.eigenvalues) = coef S := by
      funext i
      change (RCLike.ofReal (S.indicator (fun _ => (1 : ℝ)) (σ i)) : ℂ) = coef S i
      by_cases hi : σ i ∈ S <;> simp [coef, Set.indicator, hi]
    rw [hd]
  have hfull (v : Fin N → ℂ) : svProjRight A (Set.Icc 0 1) *ᵥ v = v := by
    rw [hproj]
    have hd : diagonal (coef (Set.Icc 0 1)) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [coef, (hσ0 i).le, hσ1 i]
    rw [hd, one_mulVec, mulVec_mulVec, hU, one_mulVec]
  set x := BeyondKappaQLS.solution A b
  have hx : x ≠ 0 := by
    intro h
    have hAx : A *ᵥ x = b := by
      rw [show x = A⁻¹ *ᵥ b from rfl, mulVec_mulVec,
        A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
    rw [h, mulVec_zero] at hAx
    rw [← hAx] at hb
    simp [vnorm] at hb
  set z := BeyondKappaQLS.normalize x
  have hz : vnorm z = 1 := vnorm_normalize _ hx
  have hu : (Finset.univ : Finset (Fin N)).Nonempty := by
    by_contra hn
    apply hx
    funext i
    exact False.elim (hn ⟨i, Finset.mem_univ i⟩)
  let K : Set ℝ := {k : ℝ | ∃ s : ℝ, 0 < s ∧ k = s⁻¹ ∧
    ε < vnorm (svProjRight A (Set.Icc 0 s) *ᵥ z)}
  have hK1 : 1 ∈ K := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    rw [hfull, hz]
    exact hε1
  obtain ⟨imin, -, hmin⟩ := Finset.exists_min_image Finset.univ σ hu
  have hKbdd : BddAbove K := by
    refine ⟨(σ imin)⁻¹, ?_⟩
    rintro k ⟨t, ht0, rfl, ht⟩
    have hle : σ imin ≤ t := by
      by_contra! hnot
      have hzdiag : coef (Set.Icc 0 t) = 0 := by
        funext i
        have hi : t < σ i := hnot.trans_le (hmin i (Finset.mem_univ i))
        simp [coef, not_le.mpr hi]
      rw [hproj, hzdiag, show diagonal (0 : Fin N → ℂ) = 0 from Matrix.diagonal_zero,
        zero_mulVec, mulVec_zero] at ht
      simp [vnorm] at ht
      linarith
    exact inv_anti₀ (hσ0 imin) hle
  have hsup : sSup K ≤ α := hα
  have hα1 : 1 ≤ α := (le_csSup hKbdd hK1).trans hsup
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  let R : Set ℝ := Set.Icc α⁻¹ 1
  set p := svProjRight A R *ᵥ z
  have hp : vnorm (z - p) ≤ ε := by
    let miss := Finset.univ.filter (fun i : Fin N => σ i < α⁻¹)
    by_cases hmiss : miss.Nonempty
    · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image miss σ hmiss
      have hj' : σ j < α⁻¹ := (Finset.mem_filter.mp hj).2
      have hind (i : Fin N) : σ i ∈ Set.Icc 0 (σ j) ↔ σ i ∉ R := by
        have hcond : σ i ≤ σ j ↔ σ i < α⁻¹ :=
          ⟨fun hi => hi.trans_lt hj', fun hi => hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
        simpa [R, (hσ0 i).le, hσ1 i, not_le] using hcond
      have heq : z - p = svProjRight A (Set.Icc 0 (σ j)) *ᵥ z := by
        rw [show p = svProjRight A R *ᵥ z by rfl, hproj, hproj]
        have hUz : U *ᵥ (star U *ᵥ z) = z := by rw [mulVec_mulVec, hU, one_mulVec]
        nth_rw 1 [← hUz]
        rw [← mulVec_sub]
        congr 1
        funext i
        simp only [Pi.sub_apply, mulVec_diagonal, coef, hind]
        by_cases hi : σ i ∈ R <;> simp [hi]
      rw [heq]
      by_contra! herr
      have hjK : (σ j)⁻¹ ∈ K := ⟨σ j, hσ0 j, rfl, herr⟩
      have hjge : (σ j)⁻¹ ≤ α := (le_csSup hKbdd hjK).trans hsup
      have hlt := inv_strictAnti₀ (hσ0 j) hj'
      rw [inv_inv] at hlt
      linarith
    · have hcoef : coef R = 1 := by
        funext i
        have hi : α⁻¹ ≤ σ i := le_of_not_gt (fun hi => hmiss
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
        simp [coef, R, hi, hσ1 i]
      have hpeq : p = z := by
        rw [show p = svProjRight A R *ᵥ z by rfl, hproj, hcoef,
          show diagonal (1 : Fin N → ℂ) = 1 from Matrix.diagonal_one, one_mulVec,
          mulVec_mulVec, hU, one_mulVec]
      rw [hpeq, sub_self]
      simpa [vnorm] using hε0.le
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, sub_zero, hz] at hp
    linarith

  let P := svProjLeft A R
  change 0 < α ∧ P.IsHermitian ∧ P * P = P ∧ P *ᵥ b ≠ 0 ∧
    vnorm (b - P *ᵥ b) ≤ ε * vnorm x / α
  let L := A * Aᴴ
  let f : ℝ → ℝ := fun μ => R.indicator (fun _ => (1 : ℝ)) (Real.sqrt μ)
  have hL : L.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  have hf : ContinuousOn f (spectrum ℝ L) := by
    have hfin : (spectrum ℝ L).Finite := by
      rw [hL.spectrum_real_eq_range_eigenvalues]
      exact Set.finite_range _
    exact hfin.continuousOn _
  have hPL : P = cfc f L := rfl
  have hPH : P.IsHermitian := by
    rw [hPL]
    change star (cfc f L) = cfc f L
    simpa using (cfc_star f L).symm
  have hPP : P * P = P := by
    rw [hPL, ← cfc_mul f f L hf hf]
    apply cfc_congr
    intro t _
    by_cases ht : Real.sqrt t ∈ R
    · simp only [f, Set.indicator_of_mem ht, one_mul]
    · simp only [f, Set.indicator_of_notMem ht, zero_mul]
  let B := svProjRight A R
  have hBR : B = cfc f G := rfl
  have hinter : A * B = P * A := by
    rw [hBR, hPL]
    apply cfc_intertwines_matrices G L A H hL
    simp [G, L, Matrix.mul_assoc]
  have hAx : A *ᵥ x = b := by
    rw [show x = A⁻¹ *ᵥ b from rfl, mulVec_mulVec,
      A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
  have hproject : A *ᵥ (B *ᵥ x) = P *ᵥ b := by
    rw [mulVec_mulVec, hinter, ← mulVec_mulVec, hAx]
  have hxnorm : 0 < vnorm x := lt_of_le_of_ne (norm_nonneg_v x)
    (Ne.symm fun h => hx ((vnorm_zero_iff x).mp h))
  have hxc : (vnorm x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxnorm.ne'
  have hscale : (vnorm x : ℂ) • z = x := by
    change (vnorm x : ℂ) • (((vnorm x : ℂ)⁻¹) • x) = x
    rw [smul_smul, mul_inv_cancel₀ hxc, one_smul]
  have hkeep : P *ᵥ b ≠ 0 := by
    intro h0
    rw [← hproject] at h0
    have hzero : B *ᵥ x = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hA) (by
      simpa only [mulVec_zero] using h0)
    have hright : p = 0 := by
      change B *ᵥ (((vnorm x : ℂ)⁻¹) • x) = 0
      rw [mulVec_smul, hzero, smul_zero]
    rw [hright, sub_zero, hz] at hp
    linarith
  let Q := 1 - B
  let q := Q *ᵥ x
  have hq : q = (vnorm x : ℂ) • (z - p) := by
    change (1 - B) *ᵥ x = _
    calc
      (1 - B) *ᵥ x = (vnorm x : ℂ) • z - B *ᵥ ((vnorm x : ℂ) • z) := by
        rw [hscale, sub_mulVec, one_mulVec]
      _ = (vnorm x : ℂ) • (z - p) := by rw [mulVec_smul, smul_sub]
  have hqnorm : vnorm q ≤ vnorm x * ε := by
    rw [hq, vnorm_smul_eq, Complex.norm_real, Real.norm_of_nonneg hxnorm.le]
    exact mul_le_mul_of_nonneg_left hp hxnorm.le
  have hGspec : ∀ μ ∈ spectrum ℝ (Aᴴ * A), 0 ≤ μ ∧ Real.sqrt μ ≤ 1 := by
    intro μ hμ
    change μ ∈ spectrum ℝ G at hμ
    rw [H.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨i, rfl⟩ := hμ
    exact ⟨(heigpos i).le, hσ1 i⟩
  have hQ := matrix_cfc_cut_complement A α⁻¹ (inv_nonneg.mpr hα0.le) hGspec
  change Q * Q = Q ∧ ‖A * Q‖ ≤ α⁻¹ at hQ
  have hAq : (A * Q) *ᵥ q = b - P *ᵥ b := by
    rw [← mulVec_mulVec]
    have hQQ : Q *ᵥ q = q := by
      change Q *ᵥ (Q *ᵥ x) = q
      rw [mulVec_mulVec, hQ.1]
    rw [hQQ]
    change A *ᵥ ((1 - B) *ᵥ x) = _
    rw [sub_mulVec, one_mulVec, mulVec_sub, hAx, hproject]
  have hle := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (A * Q)).le_opNorm
    (WithLp.toLp 2 q : EuclideanSpace ℂ (Fin N))
  rw [Matrix.toEuclideanCLM_toLp, hAq, Matrix.l2_opNorm_toEuclideanCLM] at hle
  change vnorm (b - P *ᵥ b) ≤ ‖A * Q‖ * vnorm q at hle
  refine ⟨hα0, hPH, hPP, hkeep, ?_⟩
  calc
    vnorm (b - P *ᵥ b) ≤ ‖A * Q‖ * vnorm q := hle
    _ ≤ α⁻¹ * (vnorm x * ε) := mul_le_mul hQ.2 hqnorm (norm_nonneg_v q) (inv_nonneg.mpr hα0.le)
    _ = ε * vnorm x / α := by rw [div_eq_mul_inv]; ring






set_option autoImplicit false

open Matrix
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false

namespace Prove2MePalais
open Matrix
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rankProj (u : ι → ℂ) : Matrix ι ι ℂ := vecMulVec u (star u)

def reflection (u : ι → ℂ) : Matrix ι ι ℂ := 1 - (2 : ℂ) • rankProj u

theorem rankProj_mulVec (u v : ι → ℂ) :
    rankProj u *ᵥ v = (star u ⬝ᵥ v) • u := by
  rw [rankProj, vecMulVec_mulVec]
  ext i
  change u i * (star u ⬝ᵥ v) = (star u ⬝ᵥ v) * u i
  exact mul_comm _ _

theorem reflection_mulVec (u v : ι → ℂ) :
    reflection u *ᵥ v = v - (2 * (star u ⬝ᵥ v)) • u := by
  rw [reflection, sub_mulVec, one_mulVec, smul_mulVec, rankProj_mulVec, smul_smul]

theorem reflection_maps_self (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    reflection u *ᵥ u = -u := by
  rw [reflection_mulVec, hu, mul_one, two_smul]
  abel

theorem reflection_fixes_orthogonal (u w : ι → ℂ) (hw : star u ⬝ᵥ w = 0) :
    reflection u *ᵥ w = w := by
  simp [reflection_mulVec, hw]

theorem rankProj_sq (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    rankProj u * rankProj u = rankProj u := by
  simp [rankProj, vecMulVec_mul_vecMulVec, hu]

theorem reflection_hermitian (u : ι → ℂ) :
    (reflection u)ᴴ = reflection u := by
  simp [reflection, rankProj, conjTranspose_vecMulVec]

theorem reflection_sq (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    reflection u * reflection u = 1 := by
  rw [reflection, two_smul]
  calc
    _ = (1 : Matrix ι ι ℂ) - (rankProj u + rankProj u) -
          (rankProj u + rankProj u) +
          (rankProj u * rankProj u + rankProj u * rankProj u +
            (rankProj u * rankProj u + rankProj u * rankProj u)) := by noncomm_ring
    _ = _ := by rw [rankProj_sq u hu]; abel

theorem reflection_unitary (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    reflection u ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  change reflection u * (reflection u)ᴴ = 1
  rw [reflection_hermitian, reflection_sq u hu]

theorem reflection_det (u : ι → ℂ) (hu : star u ⬝ᵥ u = 1) :
    (reflection u).det = -1 := by
  rw [reflection, sub_eq_add_neg, rankProj, ← neg_smul, ← smul_vecMulVec,
    vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hu]
  norm_num


theorem unitary_pairing (A : Matrix ι ι ℂ) (hA : A ∈ unitaryGroup ι ℂ)
    (x y : ι → ℂ) : star (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ y := by
  have hAA : Aᴴ * A = 1 := mem_unitaryGroup_iff'.1 hA
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hAA, vecMul_one]

theorem identity_of_det_one_fixes_kernel (A : Matrix ι ι ℂ) (q : ι → ℂ)
    (hq : star q ⬝ᵥ q = 1) (hA : A ∈ unitaryGroup ι ℂ) (hdet : A.det = 1)
    (hfix : ∀ w : ι → ℂ, star q ⬝ᵥ w = 0 → A *ᵥ w = w) : A = 1 := by
  let z := A *ᵥ q - q
  have hrep : A = 1 + vecMulVec z (star q) := by
    apply mulVec_injective
    funext v
    let c := star q ⬝ᵥ v
    let w := v - c • q
    have hw : star q ⬝ᵥ w = 0 := by
      simp [w, c, dotProduct_sub, dotProduct_smul, hq, smul_eq_mul]
    have hv : v = w + c • q := by simp [w]
    calc
      A *ᵥ v = A *ᵥ w + c • (A *ᵥ q) := by
        conv_lhs => rw [hv]
        rw [mulVec_add, mulVec_smul]
      _ = v + c • z := by
        rw [hfix w hw]
        dsimp [w, z]
        rw [smul_sub]
        abel
      _ = (1 + vecMulVec z (star q)) *ᵥ v := by
        rw [add_mulVec, one_mulVec, vecMulVec_mulVec]
        congr 1
        ext i
        exact mul_comm _ _
  have hs : star q ⬝ᵥ z = 0 := by
    have h := congrArg Matrix.det hrep
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, hdet] at h
    linear_combination -h
  have hzpair := unitary_pairing A hA q z
  rw [hfix z hs, hs, show A *ᵥ q = q + z by dsimp [z]; abel] at hzpair
  rw [star_add, add_dotProduct, hs, zero_add] at hzpair
  rw [dotProduct_star_self_eq_zero.mp hzpair, zero_vecMulVec, add_zero] at hrep
  exact hrep

end Prove2MePalais

namespace Prove2MePalais

open Matrix BeyondKappaQLS
open scoped Matrix

variable {ι : Type*} [Fintype ι]

theorem pairing_eq_inner (x y : ι → ℂ) :
    star x ⬝ᵥ y = inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

theorem pairing_self_eq_vnorm (x : ι → ℂ) :
    star x ⬝ᵥ x = (vnorm x : ℂ) ^ 2 := by
  rw [pairing_eq_inner, inner_self_eq_norm_sq_to_K, vnorm]; rfl

theorem vnorm_ne_zero (x : ι → ℂ) (hx : x ≠ 0) : vnorm x ≠ 0 := by
  unfold vnorm
  exact norm_ne_zero_iff.mpr (fun h => hx (WithLp.toLp_injective 2 h))

theorem normalize_pair_self (x : ι → ℂ) (hx : x ≠ 0) :
    star (normalize x) ⬝ᵥ normalize x = 1 := by
  have h : (vnorm x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (vnorm_ne_zero x hx)
  rw [BeyondKappaQLS.normalize, star_smul, dotProduct_smul, smul_dotProduct, pairing_self_eq_vnorm]
  simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  field_simp

theorem independent_sum_nonzero {x y : ι → ℂ} (hli : LinearIndependent ℂ ![x,y]) :
    x + y ≠ 0 := by
  intro h
  have h' : (1 : ℂ) • x + (1 : ℂ) • y = 0 := by simpa using h
  exact one_ne_zero (hli.eq_zero_of_pair h').1

theorem independent_orthogonal_residual_nonzero {x y : ι → ℂ}
    (hli : LinearIndependent ℂ ![x,y]) (c : ℂ) : y - c • x ≠ 0 := by
  intro h
  have h' : (1 : ℂ) • y + (-c) • x = 0 := by simpa [sub_eq_add_neg] using h
  have h'' : (-c) • x + (1 : ℂ) • y = 0 := by simpa only [add_comm] using h'
  exact one_ne_zero (hli.eq_zero_of_pair h'').2

theorem real_pairing_symmetric (x y : ι → ℂ) (hr : (star x ⬝ᵥ y).im = 0) :
    star y ⬝ᵥ x = star x ⬝ᵥ y := by
  rw [star_dotProduct y x]
  exact Complex.conj_eq_iff_im.mpr hr

theorem vnorm_sum_sq (x y : ι → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hr : (star x ⬝ᵥ y).im = 0) :
    (vnorm (x + y) : ℂ) ^ 2 = 2 * (1 + star x ⬝ᵥ y) := by
  rw [← pairing_self_eq_vnorm, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
    pairing_self_eq_vnorm, pairing_self_eq_vnorm, hx, hy, real_pairing_symmetric x y hr]
  push_cast
  ring

theorem normalize_sum_coeff (x y : ι → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hli : LinearIndependent ℂ ![x,y]) (hr : (star x ⬝ᵥ y).im = 0) :
    (2 * (star (BeyondKappaQLS.normalize (x + y)) ⬝ᵥ x)) •
      BeyondKappaQLS.normalize (x + y) = x + y := by
  have hn : (vnorm (x + y) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (vnorm_ne_zero _ (independent_sum_nonzero hli))
  have hsq := vnorm_sum_sq x y hx hy hr
  unfold BeyondKappaQLS.normalize
  rw [star_smul, smul_dotProduct, star_add, add_dotProduct, pairing_self_eq_vnorm, hx,
    real_pairing_symmetric x y hr, smul_smul]
  simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_one, one_pow]
  rw [show 2 * ((vnorm (x + y) : ℂ)⁻¹ * (1 + star x ⬝ᵥ y)) *
      (vnorm (x + y) : ℂ)⁻¹ = 1 by field_simp; linear_combination -hsq, one_smul]

end Prove2MePalais

namespace Prove2MePalais
open Matrix BeyondKappaQLS
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ketBra_eq_vecMulVec (x y : ι → ℂ) :
    ketBra x y = vecMulVec x (star y) := rfl

theorem palais_eq_product (x y : ι → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hli : LinearIndependent ℂ ![x,y]) (hr : (star x ⬝ᵥ y).im = 0) :
    palais x y = reflection (BeyondKappaQLS.normalize (x + y)) * reflection x := by
  let w := BeyondKappaQLS.normalize (x + y)
  have hsum : (2 : ℂ) • (rankProj w * rankProj x) = rankProj x + ketBra y x := by
    rw [rankProj, rankProj, ketBra_eq_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul,
      ← smul_vecMulVec, normalize_sum_coeff x y hx hy hli hr, add_vecMulVec]
  change 1 - (2 : ℂ) • ketBra w w + (2 : ℂ) • ketBra y x = reflection w * reflection x
  change 1 - (2 : ℂ) • rankProj w + (2 : ℂ) • ketBra y x =
    (1 - (2 : ℂ) • rankProj w) * (1 - (2 : ℂ) • rankProj x)
  calc
    _ = (1 - (2 : ℂ) • rankProj w) - (2 : ℂ) • rankProj x +
        (2 : ℂ) • ((2 : ℂ) • (rankProj w * rankProj x)) := by rw [hsum, smul_add]; abel
    _ = _ := by simp only [two_smul]; noncomm_ring

theorem palais_action (x y : ι → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hli : LinearIndependent ℂ ![x,y]) (hr : (star x ⬝ᵥ y).im = 0) :
    palais x y *ᵥ x = y := by
  have hxx : star x ⬝ᵥ x = 1 := by rw [pairing_self_eq_vnorm, hx]; norm_num
  rw [palais_eq_product x y hx hy hli hr, ← mulVec_mulVec, reflection_maps_self x hxx,
    mulVec_neg, reflection_mulVec, normalize_sum_coeff x y hx hy hli hr]
  abel

theorem palais_orthogonal (x y v : ι → ℂ)
    (vx : star x ⬝ᵥ v = 0) (vy : star y ⬝ᵥ v = 0) :
    palais x y *ᵥ v = v := by
  let w := BeyondKappaQLS.normalize (x + y)
  have hw : star w ⬝ᵥ v = 0 := by
    simp [w, BeyondKappaQLS.normalize, star_smul, smul_dotProduct, star_add, add_dotProduct, vx, vy]
  change (1 - (2 : ℂ) • rankProj w + (2 : ℂ) • vecMulVec y (star x)) *ᵥ v = v
  rw [add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec, rankProj_mulVec, hw,
    vecMulVec_mulVec, vx]
  simp

theorem palais_unitary_det (x y : ι → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hli : LinearIndependent ℂ ![x,y]) (hr : (star x ⬝ᵥ y).im = 0) :
    palais x y ∈ unitaryGroup ι ℂ ∧ (palais x y).det = 1 := by
  have hxx : star x ⬝ᵥ x = 1 := by rw [pairing_self_eq_vnorm, hx]; norm_num
  have hw := normalize_pair_self (x + y) (independent_sum_nonzero hli)
  rw [palais_eq_product x y hx hy hli hr]
  constructor
  · exact (unitaryGroup ι ℂ).mul_mem (reflection_unitary _ hw) (reflection_unitary x hxx)
  · rw [det_mul, reflection_det _ hw, reflection_det x hxx]; norm_num

end Prove2MePalais






open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

private theorem vdiff_projection_bound {n : Type*} [Fintype n] [DecidableEq n]
    (V P : Matrix n n ℂ) (hV : Vᴴ * V = 1) (hPH : Pᴴ = P) (hP : P * P = P)
    (c : ℝ) (hc : 0 ≤ c)
    (h : (1 : Matrix n n ℂ) + 1 - V - Vᴴ = (c : ℂ) • P) :
    ‖V - 1‖ ≤ Real.sqrt c := by
  have hpn := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hPH, hP] at hpn
  have hpl : ‖P‖ ≤ 1 := by
    by_contra! hbad
    have hpos := mul_pos (show 0 < ‖P‖ by linarith) (sub_pos.mpr hbad)
    nlinarith
  have hdiff : (V - 1)ᴴ * (V - 1) = (1 : Matrix n n ℂ) + 1 - V - Vᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, hV, mul_one, one_mul]
    abel
  have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self (V - 1)
  rw [hdiff, h, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc] at hnorm
  have hs : ‖V - 1‖ ^ 2 ≤ c := by
    rw [pow_two, ← hnorm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpl hc
  exact Real.le_sqrt_of_sq_le hs


open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator ComplexOrder

private theorem ketBra_adj {n : Type*} (u v : n → ℂ) :
    (ketBra u v)ᴴ = ketBra v u := by
  ext i j
  simp [ketBra, Matrix.conjTranspose_apply, star_mul]

private theorem ketBra_back_normalize {n : Type*} [Fintype n]
    (u : n → ℂ) (hu : u ≠ 0) :
    (vnorm u : ℂ)^2 • ketBra (BeyondKappaQLS.normalize u) (BeyondKappaQLS.normalize u) = ketBra u u := by
  have hn : (vnorm u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Prove2MePalais.vnorm_ne_zero u hu)
  ext i j
  simp only [ketBra, BeyondKappaQLS.normalize, Matrix.smul_apply, Pi.smul_apply, Matrix.of_apply,
    smul_eq_mul, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  field_simp
  <;> ring

private theorem palais_opnorm {n : Type*} [Fintype n] [DecidableEq n]
    (x y : n → ℂ) (hx : vnorm x = 1) (hy : vnorm y = 1)
    (hli : LinearIndependent ℂ ![x,y]) (hne : y ≠ x)
    (c : ℝ) (hc : star x ⬝ᵥ y = (c : ℂ)) :
    ‖palais x y - 1‖ ≤ Real.sqrt (2 - 2*c) := by
  classical
  have hr : (star x ⬝ᵥ y).im = 0 := by rw [hc]; simp
  have hc' : star y ⬝ᵥ x = (c : ℂ) := by
    rw [← hc]
    exact Prove2MePalais.real_pairing_symmetric x y hr
  have hxx : star x ⬝ᵥ x = 1 := by
    rw [Prove2MePalais.pairing_self_eq_vnorm, hx]; norm_num
  have hyy : star y ⬝ᵥ y = 1 := by
    rw [Prove2MePalais.pairing_self_eq_vnorm, hy]; norm_num
  let s := x + y
  let d := y - x
  let w := BeyondKappaQLS.normalize s
  let e := BeyondKappaQLS.normalize d
  have hs : s ≠ 0 := Prove2MePalais.independent_sum_nonzero hli
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hsw : star w ⬝ᵥ w = 1 := Prove2MePalais.normalize_pair_self s hs
  have hde : star e ⬝ᵥ e = 1 := Prove2MePalais.normalize_pair_self d hd
  have hsd : star s ⬝ᵥ d = 0 := by
    simp only [s, d, star_add, add_dotProduct, dotProduct_sub, hxx, hyy, hc, hc']; ring
  have hds : star d ⬝ᵥ s = 0 := by
    simp [s, d, star_sub, sub_dotProduct, dotProduct_add, hxx, hyy, hc, hc']
  have hwe : star w ⬝ᵥ e = 0 := by
    simp [w, e, BeyondKappaQLS.normalize, star_smul, smul_dotProduct, dotProduct_smul, hsd]
  have hew : star e ⬝ᵥ w = 0 := by
    simp [w, e, BeyondKappaQLS.normalize, star_smul, smul_dotProduct, dotProduct_smul, hds]
  have hsn : (vnorm s : ℂ)^2 = 2 + 2*(c : ℂ) := by
    rw [← Prove2MePalais.pairing_self_eq_vnorm]
    simp only [s, star_add, add_dotProduct, dotProduct_add, hxx, hyy, hc, hc']
    ring
  have hdn : (vnorm d : ℂ)^2 = 2 - 2*(c : ℂ) := by
    rw [← Prove2MePalais.pairing_self_eq_vnorm]
    simp only [d, star_sub, sub_dotProduct, dotProduct_sub, hxx, hyy, hc, hc']
    ring
  have h0 : 0 ≤ 2 - 2*c := by
    have hh : vnorm d ^ 2 = 2 - 2*c := by exact_mod_cast hdn
    rw [← hh]
    exact sq_nonneg _
  let P := ketBra w w + ketBra e e
  have hPH : Pᴴ = P := by simp [P, conjTranspose_add, ketBra_adj]
  have hw2 : ketBra w w * ketBra w w = ketBra w w := by
    simp only [Prove2MePalais.ketBra_eq_vecMulVec]
    exact Prove2MePalais.rankProj_sq w hsw
  have he2 : ketBra e e * ketBra e e = ketBra e e := by
    simp only [Prove2MePalais.ketBra_eq_vecMulVec]
    exact Prove2MePalais.rankProj_sq e hde
  have hwe0 : ketBra w w * ketBra e e = 0 := by
    simp [Prove2MePalais.ketBra_eq_vecMulVec, vecMulVec_mul_vecMulVec, hwe]
  have hew0 : ketBra e e * ketBra w w = 0 := by
    simp [Prove2MePalais.ketBra_eq_vecMulVec, vecMulVec_mul_vecMulVec, hew]
  have hP : P * P = P := by
    simp [P, add_mul, mul_add, hw2, he2, hwe0, hew0]
  have hraw : ketBra s s - ketBra d d = (2 : ℂ) • (ketBra y x + ketBra x y) := by
    ext i j
    simp [s, d, ketBra, star_add, star_sub, smul_eq_mul]
    ring
  have hsv : ketBra s s = (2 + 2*(c : ℂ)) • ketBra w w := by
    simpa only [w, hsn] using (ketBra_back_normalize s hs).symm
  have hdv : ketBra d d = (2 - 2*(c : ℂ)) • ketBra e e := by
    simpa only [e, hdn] using (ketBra_back_normalize d hd).symm
  let V := palais x y
  have hV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp
    (Prove2MePalais.palais_unitary_det x y hx hy hli hr).1
  have hform : (1 : Matrix n n ℂ) + 1 - V - Vᴴ = ((2 - 2*c : ℝ) : ℂ) • P := by
    calc
      _ = (4 : ℂ) • ketBra w w - (2 : ℂ) • (ketBra y x + ketBra x y) := by
        change _ + _ - (1 - (2 : ℂ) • ketBra w w + (2 : ℂ) • ketBra y x) - _ = _
        have hV' : Vᴴ = 1 - (2 : ℂ) • ketBra w w + (2 : ℂ) • ketBra x y := by
          change (1 - (2 : ℂ) • ketBra w w + (2 : ℂ) • ketBra y x)ᴴ = _
          simp [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, ketBra_adj]
        rw [hV']
        module
      _ = (4 : ℂ) • ketBra w w - ketBra s s + ketBra d d := by
        rw [← hraw]
        abel
      _ = ((2 - 2*c : ℝ) : ℂ) • P := by
        rw [hsv, hdv]
        push_cast
        dsimp [P]
        module
  exact vdiff_projection_bound V P hV hPH hP _ h0 hform







open Matrix

private noncomputable def euclVNorm {n : Type*} [Fintype n] (v : n → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖

private theorem ec_self {n : Type*} [Fintype n] (x : n → ℂ) :
    star x ⬝ᵥ x = (euclVNorm x : ℂ) ^ 2 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, euclVNorm]
  rfl

private theorem projector_stats {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hH : P.IsHermitian) (hPP : P * P = P)
    (b : n → ℂ) (hb : euclVNorm b = 1) (hn : P *ᵥ b ≠ 0) :
    let p := P *ᵥ b
    let q := b - p
    let y := (euclVNorm p : ℂ)⁻¹ • p
    star b ⬝ᵥ y = (euclVNorm p : ℂ) ∧ euclVNorm p ^ 2 + euclVNorm q ^ 2 = 1 := by
  let p := P *ᵥ b
  let q := b - p
  let y := (euclVNorm p : ℂ)⁻¹ • p
  change star b ⬝ᵥ y = (euclVNorm p : ℂ) ∧ euclVNorm p ^ 2 + euclVNorm q ^ 2 = 1
  have hPp : P *ᵥ p = p := by
    change P *ᵥ (P *ᵥ b) = p
    rw [mulVec_mulVec, hPP]
  have hPq : P *ᵥ q = 0 := by
    change P *ᵥ (b - p) = 0
    rw [mulVec_sub, hPp, show P *ᵥ b = p from rfl, sub_self]
  have hpv (v : n → ℂ) : star p ⬝ᵥ v = star b ⬝ᵥ (P *ᵥ v) := by
    change star (P *ᵥ b) ⬝ᵥ v = _
    rw [star_mulVec, ← dotProduct_mulVec, hH.eq]
  have hpq : star p ⬝ᵥ q = 0 := by rw [hpv, hPq, dotProduct_zero]
  have hpp : star p ⬝ᵥ p = star b ⬝ᵥ p := by rw [hpv, hPp]
  have hqp : star q ⬝ᵥ p = 0 := by
    change star (b - p) ⬝ᵥ p = 0
    rw [star_sub, sub_dotProduct, hpp, sub_self]
  have hbq : b = p + q := by dsimp [q]; abel
  have hsum : star b ⬝ᵥ b = star p ⬝ᵥ p + star q ⬝ᵥ q := by
    rw [hbq, star_add, add_dotProduct, dotProduct_add, dotProduct_add, hpq, hqp,
      add_zero, zero_add]
  have hp0 : euclVNorm p ≠ 0 := by
    unfold euclVNorm
    exact norm_ne_zero_iff.mpr (fun h => hn (WithLp.toLp_injective 2 h))
  constructor
  · change star b ⬝ᵥ ((euclVNorm p : ℂ)⁻¹ • p) = _
    rw [dotProduct_smul, smul_eq_mul, ← hpp, ec_self]
    have hc : (euclVNorm p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
    field_simp
    <;> ring
  · rw [ec_self, ec_self, ec_self, hb] at hsum
    symm
    exact_mod_cast (by simpa using hsum : (1 : ℂ) = (euclVNorm p : ℂ) ^ 2 + (euclVNorm q : ℂ) ^ 2)






private theorem palais_radical_bound (d : ℝ) (hd : 0 ≤ d) :
    Real.sqrt (2 - 2 * Real.sqrt (1 - d ^ 2)) ≤ Real.sqrt 2 * d := by
  by_cases h : d ≤ 1
  · have h0 : 0 ≤ 1 - d ^ 2 := by
      nlinarith [mul_nonneg hd (sub_nonneg.mpr h)]
    have h1 : 1 - d ^ 2 ≤ Real.sqrt (1 - d ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_nonneg h0 (sq_nonneg d)]
    calc
      Real.sqrt (2 - 2 * Real.sqrt (1 - d ^ 2)) ≤ Real.sqrt (2 * d ^ 2) := by
        apply Real.sqrt_le_sqrt
        linarith
      _ = Real.sqrt 2 * d := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_sq hd]
  · calc
      Real.sqrt (2 - 2 * Real.sqrt (1 - d ^ 2)) ≤ Real.sqrt 2 := by
        apply Real.sqrt_le_sqrt
        linarith [Real.sqrt_nonneg (1 - d ^ 2)]
      _ ≤ Real.sqrt 2 * d := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (le_of_not_ge h) (Real.sqrt_nonneg 2))

private theorem palais_radical_mono (δ d : ℝ) (hδ : 0 ≤ δ) (h : δ ≤ d) :
    Real.sqrt (2 - 2 * Real.sqrt (1 - δ ^ 2)) ≤
      Real.sqrt (2 - 2 * Real.sqrt (1 - d ^ 2)) := by
  apply Real.sqrt_le_sqrt
  have hs : Real.sqrt (1 - d ^ 2) ≤ Real.sqrt (1 - δ ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hδ (hδ.trans h))]
  linarith


open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator ComplexOrder

private theorem vp_cor6 {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A)
    (hA1 : opNorm A ≤ 1) (b : Fin N → ℂ) (hb : vnorm b = 1) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hOb : IsStatePrep Ob b) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (α : ℝ) (hα : effCond A b ε ≤ α) :
    (bEff A b α ≠ b →
      palais b (bEff A b α) ∈ unitaryGroup (Fin N) ℂ ∧ (palais b (bEff A b α)).det = 1 ∧
      palais b (bEff A b α) *ᵥ b = bEff A b α ∧
      ∀ v : Fin N → ℂ, star b ⬝ᵥ v = 0 → star (bEff A b α) ⬝ᵥ v = 0 →
        palais b (bEff A b α) *ᵥ v = v) ∧
    obEff A b α Ob *ᵥ ket0 = bEff A b α ∧
    opNorm (obEff A b α Ob - Ob) ≤
      Real.sqrt (2 - 2 * Real.sqrt (1 - ε ^ 2 * vnorm (BeyondKappaQLS.solution A b) ^ 2 / α ^ 2)) ∧
    opNorm (obEff A b α Ob - Ob) ≤ Real.sqrt 2 * ε * vnorm (BeyondKappaQLS.solution A b) / α := by
  classical
  let P := svProjLeft A (Set.Icc α⁻¹ 1)
  let p := P *ᵥ b
  let y := bEff A b α
  let c := vnorm p
  let δ := vnorm (b - p)
  let D := ε * vnorm (BeyondKappaQLS.solution A b) / α
  let V := palais b y
  obtain ⟨hα0,hPH,hPP,hp0,hδ⟩ := left_cut_data A hA hA1 b hb ε hε0 hε1 α hα
  change 0 < α at hα0
  have hp : p ≠ 0 := hp0
  have hδD : δ ≤ D := hδ
  have hc0 : 0 < c := lt_of_le_of_ne (norm_nonneg_v _) (Ne.symm fun h => hp ((vnorm_zero_iff p).mp h))
  have hy : vnorm y = 1 := vnorm_normalize p hp
  have hstats : star b ⬝ᵥ y = (c : ℂ) ∧ c^2 + δ^2 = 1 :=
    projector_stats P hPH hPP b hb hp
  have hcδ : c = Real.sqrt (1 - δ^2) := by
    have hh : 1 - δ^2 = c^2 := by linarith [hstats.2]
    rw [hh, Real.sqrt_sq hc0.le]
  have hb0 : b ≠ 0 := by
    intro h
    rw [h] at hb
    simp [vnorm] at hb
  have hr : (star b ⬝ᵥ y).im = 0 := by rw [hstats.1]; simp
  have hli (hne : y ≠ b) : LinearIndependent ℂ ![b,y] := by
    apply (LinearIndependent.pair_iff' hb0).mpr
    intro a ha
    have ha' : a = (c : ℂ) := by
      have hh : star b ⬝ᵥ b = 1 := by rw [Prove2MePalais.pairing_self_eq_vnorm, hb]; norm_num
      calc
        a = star b ⬝ᵥ (a • b) := by rw [dotProduct_smul, hh, smul_eq_mul, mul_one]
        _ = (c : ℂ) := by rw [ha, hstats.1]
    have h1 : c = 1 := by
      have hnorm := vnorm_smul_eq a b
      rw [ha, ha', hy, hb, Complex.norm_real, Real.norm_of_nonneg hc0.le, mul_one] at hnorm
      exact hnorm.symm
    apply hne
    rw [ha', h1, Complex.ofReal_one, one_smul] at ha
    exact ha.symm
  have hV (hne : y ≠ b) : V ∈ unitaryGroup (Fin N) ℂ ∧ V.det = 1 ∧
      V *ᵥ b = y ∧ ∀ v : Fin N → ℂ, star b ⬝ᵥ v = 0 → star y ⬝ᵥ v = 0 → V *ᵥ v = v := by
    obtain ⟨hu, hd⟩ := Prove2MePalais.palais_unitary_det b y hb hy (hli hne) hr
    exact ⟨hu, hd, Prove2MePalais.palais_action b y hb hy (hli hne) hr,
      Prove2MePalais.palais_orthogonal b y⟩
  have hEeq (he : y = b) : obEff A b α Ob = Ob := by
    unfold obEff
    exact if_pos he
  have hEne (he : y ≠ b) : obEff A b α Ob = V * Ob := by
    unfold obEff
    exact if_neg he
  have hprep : obEff A b α Ob *ᵥ ket0 = y := by
    by_cases he : y = b
    · rw [hEeq he, he, hOb.2]
    · rw [hEne he, ← mulVec_mulVec, hOb.2, (hV he).2.2.1]
  have hrad0 : opNorm (obEff A b α Ob - Ob) ≤
      Real.sqrt (2 - 2 * Real.sqrt (1 - δ^2)) := by
    by_cases he : y = b
    · rw [hEeq he, sub_self]
      simpa [opNorm] using (Real.sqrt_nonneg (2 - 2 * Real.sqrt (1 - δ^2)))
    · rw [hEne he]
      show ‖V * Ob - Ob‖ ≤ _
      calc
        ‖V * Ob - Ob‖ = ‖(V - 1) * Ob‖ := by rw [sub_mul, one_mul]
        _ = ‖V - 1‖ := CStarRing.norm_mul_mem_unitary _ hOb.1
        _ ≤ _ := by
          rw [← hcδ]
          exact palais_opnorm b y hb hy (hli he) he c hstats.1
  have hrad := hrad0.trans (palais_radical_mono δ D (norm_nonneg_v _) hδD)
  have hDsq : D^2 = ε^2 * vnorm (BeyondKappaQLS.solution A b)^2 / α^2 := by
    simp [D, div_pow, mul_pow]
  have hD0 : 0 ≤ D := div_nonneg (mul_nonneg hε0.le (norm_nonneg_v _)) hα0.le
  refine ⟨hV, hprep, ?_, ?_⟩
  · rw [← hDsq]
    exact hrad
  · have hu := hrad.trans (palais_radical_bound D hD0)
    calc
      _ ≤ Real.sqrt 2 * D := hu
      _ = _ := by dsimp [D]; ring


private theorem cfc_quadratic_weights {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (H : G.IsHermitian) (f : ℝ → ℝ) (v : n → ℂ) :
    let U : Matrix n n ℂ := H.eigenvectorUnitary
    let c := star U *ᵥ v
    (star v ⬝ᵥ (cfc f G *ᵥ v)).re =
      ∑ i, f (H.eigenvalues i) * ‖c i‖^2 := by
  let U : Matrix n n ℂ := H.eigenvectorUnitary
  let c := star U *ᵥ v
  let coeff : n → ℂ := fun i => (f (H.eigenvalues i) : ℂ)
  change (star v ⬝ᵥ (cfc f G *ᵥ v)).re = _
  have hG : cfc f G = U * diagonal coeff * star U := by
    rw [H.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  have hc : star c = star v ᵥ* U := by
    change star (star U *ᵥ v) = _
    rw [star_mulVec, ← star_eq_conjTranspose, star_star]
  rw [hG]
  simp only [← mulVec_mulVec]
  rw [dotProduct_mulVec, ← hc]
  change (star c ⬝ᵥ (diagonal coeff *ᵥ c)).re = _
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (star (c i) * ((f (H.eigenvalues i) : ℂ) * c i)).re = _
  rw [show star (c i) * ((f (H.eigenvalues i) : ℂ) * c i) =
        (f (H.eigenvalues i) : ℂ) * (c i * star (c i)) by ring]
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private theorem vnorm_mulVec_sq_gram {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (v : n → ℂ) :
    vnorm (B *ᵥ v)^2 = (star v ⬝ᵥ ((Bᴴ * B) *ᵥ v)).re := by
  have h (x : n → ℂ) : star x ⬝ᵥ x = (vnorm x : ℂ)^2 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, vnorm]
    rfl
  calc
    _ = (star (B *ᵥ v) ⬝ᵥ (B *ᵥ v)).re := by
      rw [h, ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = _ := by rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]


private theorem vp_cut_transfer {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A)
    (hA1 : opNorm A ≤ 1) (b : Fin N → ℂ) (hb : vnorm b = 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (α : ℝ)
    (hα : effCond A b ε ≤ α) :
    let x := BeyondKappaQLS.solution A b
    let P := svProjLeft A (Set.Icc α⁻¹ 1)
    let B := svProjRight A (Set.Icc α⁻¹ 1)
    let u := B *ᵥ x
    0 < α ∧ A *ᵥ u = P *ᵥ b ∧ 0 < vnorm x ∧
      vnorm (x-u) ≤ vnorm x * ε ∧ vnorm u ≤ vnorm x ∧
      vnorm u ≤ α * vnorm (P *ᵥ b) ∧
      (∀ t : ℝ, t < α⁻¹ → svProjRight A (Set.Icc 0 t) *ᵥ u = 0) := by
  classical
  set G := Aᴴ * A
  have hps : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hunit : IsUnit G := (isUnit_star.mpr hA).mul hA
  have hpd : G.PosDef := hps.posDef_iff_isUnit.mpr hunit
  let H := hps.isHermitian
  let σ : Fin N → ℝ := fun i => Real.sqrt (H.eigenvalues i)
  have heigpos (i : Fin N) : 0 < H.eigenvalues i := hpd.eigenvalues_pos i
  have hσ0 (i : Fin N) : 0 < σ i := Real.sqrt_pos.2 (heigpos i)
  have hσ1 (i : Fin N) : σ i ≤ 1 := by
    have hv : ‖H.eigenvectorBasis i‖ = 1 := H.eigenvectorBasis.orthonormal.1 i
    have hEV : Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) G (H.eigenvectorBasis i) =
        H.eigenvalues i • H.eigenvectorBasis i := by
      apply WithLp.ofLp_injective
      simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul] using H.mulVec_eigenvectorBasis i
    have hh := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) G).le_opNorm (H.eigenvectorBasis i)
    rw [hEV, norm_smul, hv, mul_one, mul_one, Real.norm_of_nonneg (heigpos i).le,
      Matrix.l2_opNorm_toEuclideanCLM] at hh
    have hnorm : ‖A‖ ≤ 1 := hA1
    change H.eigenvalues i ≤ ‖Aᴴ * A‖ at hh
    rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hh
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith [norm_nonneg A, mul_nonneg (norm_nonneg A) (sub_nonneg.mpr hnorm)]
  let U : Matrix (Fin N) (Fin N) ℂ := H.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  let coef (S : Set ℝ) (i : Fin N) : ℂ := if σ i ∈ S then 1 else 0
  have hproj (S : Set ℝ) (v : Fin N → ℂ) :
      svProjRight A S *ᵥ v = U *ᵥ (diagonal (coef S) *ᵥ (star U *ᵥ v)) := by
    unfold svProjRight
    change cfc _ G *ᵥ v = _
    rw [H.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [← mulVec_mulVec]
    have hd : (RCLike.ofReal ∘ (fun s : ℝ => S.indicator (fun _ => (1 : ℝ)) (Real.sqrt s)) ∘
        H.eigenvalues) = coef S := by
      funext i
      change (RCLike.ofReal (S.indicator (fun _ => (1 : ℝ)) (σ i)) : ℂ) = coef S i
      by_cases hi : σ i ∈ S <;> simp [coef, Set.indicator, hi]
    rw [hd]
  have hfull (v : Fin N → ℂ) : svProjRight A (Set.Icc 0 1) *ᵥ v = v := by
    rw [hproj]
    have hd : diagonal (coef (Set.Icc 0 1)) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [coef, (hσ0 i).le, hσ1 i]
    rw [hd, one_mulVec, mulVec_mulVec, hU, one_mulVec]
  set x := BeyondKappaQLS.solution A b
  have hx : x ≠ 0 := by
    intro h
    have hAx : A *ᵥ x = b := by
      rw [show x = A⁻¹ *ᵥ b from rfl, mulVec_mulVec,
        A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
    rw [h, mulVec_zero] at hAx
    rw [← hAx] at hb
    simp [vnorm] at hb
  set z := BeyondKappaQLS.normalize x
  have hz : vnorm z = 1 := vnorm_normalize _ hx
  have hu : (Finset.univ : Finset (Fin N)).Nonempty := by
    by_contra hn
    apply hx
    funext i
    exact False.elim (hn ⟨i, Finset.mem_univ i⟩)
  let K : Set ℝ := {k : ℝ | ∃ s : ℝ, 0 < s ∧ k = s⁻¹ ∧
    ε < vnorm (svProjRight A (Set.Icc 0 s) *ᵥ z)}
  have hK1 : 1 ∈ K := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    rw [hfull, hz]
    exact hε1
  obtain ⟨imin, -, hmin⟩ := Finset.exists_min_image Finset.univ σ hu
  have hKbdd : BddAbove K := by
    refine ⟨(σ imin)⁻¹, ?_⟩
    rintro k ⟨t, ht0, rfl, ht⟩
    have hle : σ imin ≤ t := by
      by_contra! hnot
      have hzdiag : coef (Set.Icc 0 t) = 0 := by
        funext i
        have hi : t < σ i := hnot.trans_le (hmin i (Finset.mem_univ i))
        simp [coef, not_le.mpr hi]
      rw [hproj, hzdiag, show diagonal (0 : Fin N → ℂ) = 0 from Matrix.diagonal_zero,
        zero_mulVec, mulVec_zero] at ht
      simp [vnorm] at ht
      linarith
    exact inv_anti₀ (hσ0 imin) hle
  have hsup : sSup K ≤ α := hα
  have hα1 : 1 ≤ α := (le_csSup hKbdd hK1).trans hsup
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  let R : Set ℝ := Set.Icc α⁻¹ 1
  set p := svProjRight A R *ᵥ z
  have hp : vnorm (z - p) ≤ ε := by
    let miss := Finset.univ.filter (fun i : Fin N => σ i < α⁻¹)
    by_cases hmiss : miss.Nonempty
    · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image miss σ hmiss
      have hj' : σ j < α⁻¹ := (Finset.mem_filter.mp hj).2
      have hind (i : Fin N) : σ i ∈ Set.Icc 0 (σ j) ↔ σ i ∉ R := by
        have hcond : σ i ≤ σ j ↔ σ i < α⁻¹ :=
          ⟨fun hi => hi.trans_lt hj', fun hi => hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
        simpa [R, (hσ0 i).le, hσ1 i, not_le] using hcond
      have heq : z - p = svProjRight A (Set.Icc 0 (σ j)) *ᵥ z := by
        rw [show p = svProjRight A R *ᵥ z by rfl, hproj, hproj]
        have hUz : U *ᵥ (star U *ᵥ z) = z := by rw [mulVec_mulVec, hU, one_mulVec]
        nth_rw 1 [← hUz]
        rw [← mulVec_sub]
        congr 1
        funext i
        simp only [Pi.sub_apply, mulVec_diagonal, coef, hind]
        by_cases hi : σ i ∈ R <;> simp [hi]
      rw [heq]
      by_contra! herr
      have hjK : (σ j)⁻¹ ∈ K := ⟨σ j, hσ0 j, rfl, herr⟩
      have hjge : (σ j)⁻¹ ≤ α := (le_csSup hKbdd hjK).trans hsup
      have hlt := inv_strictAnti₀ (hσ0 j) hj'
      rw [inv_inv] at hlt
      linarith
    · have hcoef : coef R = 1 := by
        funext i
        have hi : α⁻¹ ≤ σ i := le_of_not_gt (fun hi => hmiss
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
        simp [coef, R, hi, hσ1 i]
      have hpeq : p = z := by
        rw [show p = svProjRight A R *ᵥ z by rfl, hproj, hcoef,
          show diagonal (1 : Fin N → ℂ) = 1 from Matrix.diagonal_one, one_mulVec,
          mulVec_mulVec, hU, one_mulVec]
      rw [hpeq, sub_self]
      simpa [vnorm] using hε0.le
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, sub_zero, hz] at hp
    linarith

  let P := svProjLeft A R
  let L := A * Aᴴ
  let f : ℝ → ℝ := fun μ => R.indicator (fun _ => (1 : ℝ)) (Real.sqrt μ)
  have hL : L.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  have hf : ContinuousOn f (spectrum ℝ L) := by
    have hfin : (spectrum ℝ L).Finite := by
      rw [hL.spectrum_real_eq_range_eigenvalues]
      exact Set.finite_range _
    exact hfin.continuousOn _
  have hPL : P = cfc f L := rfl
  have hPH : P.IsHermitian := by
    rw [hPL]
    change star (cfc f L) = cfc f L
    simpa using (cfc_star f L).symm
  have hPP : P * P = P := by
    rw [hPL, ← cfc_mul f f L hf hf]
    apply cfc_congr
    intro t _
    by_cases ht : Real.sqrt t ∈ R
    · simp only [f, Set.indicator_of_mem ht, one_mul]
    · simp only [f, Set.indicator_of_notMem ht, zero_mul]
  let B := svProjRight A R
  have hBR : B = cfc f G := rfl
  have hinter : A * B = P * A := by
    rw [hBR, hPL]
    apply cfc_intertwines_matrices G L A H hL
    simp [G, L, Matrix.mul_assoc]
  have hAx : A *ᵥ x = b := by
    rw [show x = A⁻¹ *ᵥ b from rfl, mulVec_mulVec,
      A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
  have hproject : A *ᵥ (B *ᵥ x) = P *ᵥ b := by
    rw [mulVec_mulVec, hinter, ← mulVec_mulVec, hAx]
  have hxnorm : 0 < vnorm x := lt_of_le_of_ne (norm_nonneg_v x)
    (Ne.symm fun h => hx ((vnorm_zero_iff x).mp h))
  have hxc : (vnorm x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxnorm.ne'
  have hscale : (vnorm x : ℂ) • z = x := by
    change (vnorm x : ℂ) • (((vnorm x : ℂ)⁻¹) • x) = x
    rw [smul_smul, mul_inv_cancel₀ hxc, one_smul]
  have hkeep : P *ᵥ b ≠ 0 := by
    intro h0
    rw [← hproject] at h0
    have hzero : B *ᵥ x = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hA) (by
      simpa only [mulVec_zero] using h0)
    have hright : p = 0 := by
      change B *ᵥ (((vnorm x : ℂ)⁻¹) • x) = 0
      rw [mulVec_smul, hzero, smul_zero]
    rw [hright, sub_zero, hz] at hp
    linarith
  let Q := 1 - B
  let q := Q *ᵥ x
  have hq : q = (vnorm x : ℂ) • (z - p) := by
    change (1 - B) *ᵥ x = _
    calc
      (1 - B) *ᵥ x = (vnorm x : ℂ) • z - B *ᵥ ((vnorm x : ℂ) • z) := by
        rw [hscale, sub_mulVec, one_mulVec]
      _ = (vnorm x : ℂ) • (z - p) := by rw [mulVec_smul, smul_sub]
  have hqnorm : vnorm q ≤ vnorm x * ε := by
    rw [hq, vnorm_smul_eq, Complex.norm_real, Real.norm_of_nonneg hxnorm.le]
    exact mul_le_mul_of_nonneg_left hp hxnorm.le
  let u := B *ᵥ x
  have hdiff : x-u = q := by change x - B *ᵥ x = (1 - B) *ᵥ x; rw [sub_mulVec, one_mulVec]
  have hcont (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ G) := by
    have hfin : (spectrum ℝ G).Finite := by rw [H.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _
    exact hfin.continuousOn _
  have hBH : Bᴴ = B := by
    change star (cfc f G) = cfc f G
    simpa using (cfc_star f G).symm
  have hBB : Bᴴ * B = B := by
    rw [hBH, hBR, ← cfc_mul f f G (hcont _) (hcont _)]
    apply cfc_congr
    intro t _
    by_cases ht : Real.sqrt t ∈ R
    · simp [f, ht]
    · simp [f, ht]
  have hn : ‖B‖ ≤ 1 := by
    rw [hBR]
    apply norm_cfc_le zero_le_one
    intro t _
    by_cases ht : Real.sqrt t ∈ R <;> simp [f, ht]
  have hmul : vnorm (B *ᵥ x) ≤ ‖B‖ * vnorm x := by
    have hh := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) B).le_opNorm (WithLp.toLp 2 x)
    rw [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at hh
    exact hh
  refine ⟨hα0,hproject,hxnorm,(by rw [hdiff]; exact hqnorm), hmul.trans ?_, ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hn hxnorm.le
  · let w := fun i => ‖(star U *ᵥ x) i‖^2
    have h1 : vnorm u ^ 2 = ∑ i, f (H.eigenvalues i) * w i := by
      change vnorm (B *ᵥ x)^2 = _
      rw [vnorm_mulVec_sq_gram, hBB, hBR]
      exact cfc_quadratic_weights G H f x
    have hgram : (A * B)ᴴ * (A * B) = cfc (fun t => f t * t * f t) G := by
      rw [conjTranspose_mul, hBH]
      have hG : cfc (fun t => f t * t) G = B * G := by
        change cfc (fun t => f t * id t) G = _
        rw [cfc_mul f (id : ℝ → ℝ) G (hcont _) (hcont _), cfc_id ℝ G H.isSelfAdjoint, hBR]
      rw [cfc_mul (fun t => f t * t) f G (hcont _) (hcont _), hG, ← hBR]
      simp [G, Matrix.mul_assoc]
    have h2 : vnorm (P *ᵥ b) ^ 2 =
        ∑ i, (f (H.eigenvalues i) * H.eigenvalues i * f (H.eigenvalues i)) * w i := by
      rw [← hproject, mulVec_mulVec, vnorm_mulVec_sq_gram, hgram]
      exact cfc_quadratic_weights G H _ x
    apply (sq_le_sq₀ (norm_nonneg_v _) (mul_nonneg hα0.le (norm_nonneg_v _))).mp
    rw [h1, mul_pow, h2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : σ i ∈ R
    · have hlo : α⁻¹ ≤ σ i := hi.1
      have hmul : 1 ≤ α * σ i := by
        have h := mul_le_mul_of_nonneg_left hlo hα0.le
        rwa [mul_inv_cancel₀ hα0.ne'] at h
      have hsq : 1 ≤ α^2 * H.eigenvalues i := by
        have h := pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num) hmul 2
        rw [one_pow, mul_pow, show σ i ^ 2 = H.eigenvalues i from Real.sq_sqrt (heigpos i).le] at h
        exact h
      have hf1 : f (H.eigenvalues i) = 1 := Set.indicator_of_mem hi _
      rw [hf1, one_mul, mul_one, one_mul, ← mul_assoc]
      simpa using mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖(star U *ᵥ x) i‖)
    · have hf0 : f (H.eigenvalues i) = 0 := Set.indicator_of_notMem hi _
      simp [hf0]
  · intro t ht
    let g : ℝ → ℝ := fun μ => (Set.Icc 0 t).indicator (fun _ => (1 : ℝ)) (Real.sqrt μ)
    change cfc g G *ᵥ (B *ᵥ x) = 0
    rw [mulVec_mulVec, hBR, ← cfc_mul g f G (hcont _) (hcont _)]
    have he : cfc (fun μ => g μ * f μ) G = 0 := by
      rw [← cfc_zero ℝ G]
      apply cfc_congr
      intro μ _
      by_cases hm : Real.sqrt μ ∈ R
      · have hno : Real.sqrt μ ∉ Set.Icc 0 t := fun h => (ht.trans_le hm.1).not_ge h.2
        simp [g, f, hm, hno]
      · simp [f, hm]
    rw [he, zero_mulVec]



open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000

noncomputable section

private def vp_rev_eval {S I : Type*} [Fintype I] [DecidableEq I]
    (F : S → Matrix I I ℂ) : List S → Matrix I I ℂ
  | [] => 1
  | a :: l => vp_rev_eval F l * F a

private theorem vp_rev_eval_is_foldl {S I : Type*} [Fintype I] [DecidableEq I]
    (F : S → Matrix I I ℂ) (l : List S) (M : Matrix I I ℂ) :
    l.foldl (fun Z a => F a * Z) M = vp_rev_eval F l * M := by
  induction l generalizing M with
  | nil => simp [vp_rev_eval]
  | cons a l ih =>
    change l.foldl (fun Z a => F a * Z) (F a * M) = (vp_rev_eval F l * F a) * M
    rw [ih, Matrix.mul_assoc]

private theorem vp_rev_eval_norm {S I : Type*} [Fintype I] [DecidableEq I]
    (F : S → Matrix I I ℂ) (l : List S) (hf : ∀ a ∈ l, ‖F a‖ ≤ 1) :
    ‖vp_rev_eval F l‖ ≤ 1 := by
  induction l with
  | nil =>
    change ‖(1 : Matrix I I ℂ)‖ ≤ 1
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  | cons a l ih =>
    change ‖vp_rev_eval F l * F a‖ ≤ 1
    calc
      _ ≤ ‖vp_rev_eval F l‖ * ‖F a‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)))
        (hf a List.mem_cons_self) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num

private theorem vp_matrix_hybrid {S I : Type*} [Fintype I] [DecidableEq I]
    (F G : S → Matrix I I ℂ) (q : S → Bool) (d : ℝ) (l : List S)
    (hf : ∀ a ∈ l, ‖F a‖ ≤ 1) (hg : ∀ a ∈ l, ‖G a‖ ≤ 1)
    (hfg : ∀ a ∈ l, ‖F a - G a‖ ≤ if q a then d else 0) :
    ‖vp_rev_eval F l - vp_rev_eval G l‖ ≤ (l.countP q : ℝ) * d := by
  induction l with
  | nil => simp [vp_rev_eval]
  | cons a l ih =>
    let A := vp_rev_eval F l
    let B := vp_rev_eval G l
    have hA : ‖A‖ ≤ 1 :=
      vp_rev_eval_norm F l (fun v hv => hf v (List.mem_cons_of_mem _ hv))
    have hB : ‖G a‖ ≤ 1 := hg a List.mem_cons_self
    have hdiff : ‖A-B‖ ≤ (l.countP q : ℝ) * d := ih
      (fun v hv => hf v (List.mem_cons_of_mem _ hv))
      (fun v hv => hg v (List.mem_cons_of_mem _ hv))
      (fun v hv => hfg v (List.mem_cons_of_mem _ hv))
    change ‖A*F a-B*G a‖ ≤ _
    rw [show A*F a-B*G a = A*(F a-G a)+(A-B)*G a by noncomm_ring]
    calc
      _ ≤ ‖A*(F a-G a)‖ + ‖(A-B)*G a‖ := norm_add_le _ _
      _ ≤ ‖F a-G a‖ + ‖A-B‖ := by
        apply add_le_add
        · apply (norm_mul_le _ _).trans
          simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg (F a-G a))
        · apply (norm_mul_le _ _).trans
          simpa using mul_le_mul_of_nonneg_left hB (norm_nonneg (A-B))
      _ ≤ (if q a then d else 0) + (l.countP q : ℝ)*d := add_le_add (hfg a List.mem_cons_self) hdiff
      _ = _ := by cases hq : q a <;> simp [hq] <;> ring

private def vp_bd {K h : Type} [DecidableEq K] (M : K → Matrix h h ℂ) :
    Matrix (K × h) (K × h) ℂ := Matrix.of fun p q =>
  if p.1 = q.1 then M p.1 p.2 q.2 else 0

private theorem vp_bd_mul {K h : Type} [Fintype K] [DecidableEq K] [Fintype h]
    (A B : K → Matrix h h ℂ) :
    vp_bd A * vp_bd B = vp_bd (fun k => A k * B k) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [vp_bd, Matrix.of_apply, Matrix.mul_apply, Prod.fst, Prod.snd]
  by_cases hij : i = j
  · subst j
    simp [ite_mul, mul_ite, eq_comm (a := i)]
  · simp [ite_mul, mul_ite, eq_comm (a := i), hij, Ne.symm hij]

private theorem vp_bd_one {K h : Type} [DecidableEq K] [DecidableEq h] :
    vp_bd (fun _ : K => (1 : Matrix h h ℂ)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [vp_bd, Matrix.one_apply, Prod.ext_iff, ite_and]

private theorem vp_bd_star {K h : Type} [DecidableEq K] (A : K → Matrix h h ℂ) :
    (vp_bd A)ᴴ = vp_bd (fun k => (A k)ᴴ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i=j
  · subst j; simp [vp_bd, Matrix.conjTranspose_apply]
  · simp [vp_bd, Matrix.conjTranspose_apply, hij, Ne.symm hij]

private theorem vp_vnorm_sq_entries {I : Type*} [Fintype I] (v : I → ℂ) :
    vnorm v ^ 2 = ∑ i, ‖v i‖^2 := by
  simp [vnorm, EuclideanSpace.norm_sq_eq]

private theorem vp_vnorm_sq_slices {K h : Type} [Fintype K] [Fintype h] (v : K×h → ℂ) :
    vnorm v ^ 2 = ∑ k, vnorm (fun i => v (k,i))^2 := by
  simp only [vp_vnorm_sq_entries, Fintype.sum_prod_type]

private theorem vp_bd_action {K h : Type} [Fintype K] [DecidableEq K] [Fintype h]
    (M : K → Matrix h h ℂ) (v : K×h → ℂ) (k : K) (i : h) :
    (vp_bd M *ᵥ v) (k,i) = ((M k) *ᵥ (fun j => v (k,j))) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vp_bd, Matrix.of_apply]
  simp [ite_mul, eq_comm (a := k)]

private theorem vp_bd_opNorm_le {K h : Type} [Fintype K] [DecidableEq K] [Fintype h] [DecidableEq h]
    (M : K → Matrix h h ℂ) (c : ℝ) (hc : 0 ≤ c) (hM : ∀ k, ‖M k‖ ≤ c) : ‖vp_bd M‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc ?_
  intro v
  let z := WithLp.ofLp v
  change vnorm (vp_bd M *ᵥ z) ≤ c * vnorm z
  have hv (k : K) : vnorm (M k *ᵥ (fun i => z (k,i))) ≤ c * vnorm (fun i => z (k,i)) := by
    have hv := (Matrix.toEuclideanCLM (n := h) (𝕜 := ℂ) (M k)).le_opNorm
      (WithLp.toLp 2 (fun i => z (k,i)))
    rw [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _))
  apply (sq_le_sq₀ (show 0 ≤ vnorm _ from norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  change vnorm (vp_bd M *ᵥ z)^2 ≤ (c * vnorm z)^2
  rw [vp_vnorm_sq_slices, mul_pow, vp_vnorm_sq_slices, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  simp only [vp_bd_action, ← mul_pow]
  exact (sq_le_sq₀ (show 0 ≤ vnorm _ from norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr (hv k)

private theorem vp_normalize_lip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : V) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u-v‖ / ‖v‖ := by
  let a := ‖u‖
  let b := ‖v‖
  change 0 < a at hu
  change 0 < b at hv
  change ‖a⁻¹ • u - b⁻¹ • v‖ ≤ 2 * ‖u-v‖ / b
  have he : a⁻¹ • u - b⁻¹ • v = b⁻¹ • (u-v) + (a⁻¹-b⁻¹) • u := by
    rw [smul_sub, sub_smul]
    abel
  have halg : |a⁻¹-b⁻¹| * a = b⁻¹ * |a-b| := by
    have h : (a⁻¹-b⁻¹)*a = b⁻¹*(b-a) := by field_simp
    calc
      _ = |a⁻¹-b⁻¹| * |a| := by rw [abs_of_nonneg hu.le]
      _ = |(a⁻¹-b⁻¹)*a| := (abs_mul _ _).symm
      _ = _ := by rw [h, abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le), abs_sub_comm]
  have hdiff : |a-b| ≤ ‖u-v‖ := abs_norm_sub_norm_le _ _
  rw [he]
  calc
    _ ≤ ‖b⁻¹ • (u-v)‖ + ‖(a⁻¹-b⁻¹) • u‖ := norm_add_le _ _
    _ = b⁻¹ * ‖u-v‖ + b⁻¹ * |a-b| := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hv.le)]
      change b⁻¹*‖u-v‖ + |a⁻¹-b⁻¹| * a = _
      rw [halg]
    _ ≤ b⁻¹ * ‖u-v‖ + b⁻¹ * ‖u-v‖ := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hv.le))
    _ = _ := by ring

private def vp_reindexStar {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) :
    Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix J J ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e) (fun _ => rfl)

private theorem vp_norm_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (X : Matrix I I ℂ) :
    ‖Matrix.reindex e e X‖ = ‖X‖ := by
  exact NonUnitalStarAlgHom.norm_map (vp_reindexStar e) (vp_reindexStar e).injective X

private theorem vp_bd_sub {K h : Type} [DecidableEq K] (A B : K → Matrix h h ℂ) :
    vp_bd A - vp_bd B = vp_bd (fun k => A k - B k) := by
  ext i j
  by_cases hij : i.1 = j.1 <;> simp [vp_bd, hij, Matrix.sub_apply]

private theorem vp_adj_norm {I : Type*} [Fintype I] [DecidableEq I]
    (b : Bool) (X : Matrix I I ℂ) : ‖adjIf b X‖ = ‖X‖ := by
  cases b
  · rfl
  · exact norm_star X

private theorem vp_adj_sub {I : Type*} (b : Bool) (X Y : Matrix I I ℂ) :
    adjIf b X - adjIf b Y = adjIf b (X-Y) := by
  cases b <;> simp [adjIf]

private theorem vp_callA {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I] (OA : Matrix (a×I) (a×I) ℂ)
    (Ob : Matrix I I ℂ) (s : Bool) (C : Finset R) :
    (QStep.callA s C).toMatrix OA Ob = vp_bd (fun k => if k ∈ C then adjIf s OA else 1) := by
  ext p q
  by_cases hc : p.1 ∈ C <;> simp [QStep.toMatrix, vp_bd, hc]

private theorem vp_callB {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I] (OA : Matrix (a×I) (a×I) ℂ)
    (Ob : Matrix I I ℂ) (s : Bool) (C : Finset (R×a)) :
    (QStep.callB s C).toMatrix OA Ob =
      Matrix.reindex (Equiv.prodAssoc R a I) (Equiv.prodAssoc R a I)
        (vp_bd (fun k => if k ∈ C then adjIf s Ob else 1)) := by
  ext p q
  change (if p.1 = q.1 ∧ p.2.1 = q.2.1 then
    (if (p.1,p.2.1) ∈ C then adjIf s Ob p.2.2 q.2.2 else (1 : Matrix I I ℂ) p.2.2 q.2.2)
    else 0) = _
  by_cases hc : (p.1,p.2.1) ∈ C <;> simp [Matrix.reindex, Matrix.submatrix, vp_bd, Prod.ext_iff, hc]

private theorem vp_norm_one_le {I : Type*} [Fintype I] [DecidableEq I] :
    ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem vp_step_norm {P : Type} (U : QueryAlg P) {N nA : ℕ}
    [NeZero N] [NeZero nA] (p : P) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) (hOA : OA ∈ unitaryGroup _ ℂ) (hOb : Ob ∈ unitaryGroup _ ℂ)
    (s) (hs : s ∈ U.steps N nA p) : ‖s.toMatrix OA Ob‖ ≤ 1 := by
  cases s with
  | gate V => exact (CStarRing.norm_of_mem_unitary (U.gate_unitary N nA p _ hs V rfl)).le
  | callA adj C =>
    rw [vp_callA]
    apply vp_bd_opNorm_le _ _ zero_le_one
    intro k
    by_cases h : k ∈ C
    · simpa [h, vp_adj_norm] using (CStarRing.norm_of_mem_unitary hOA).le
    · simpa [h] using (vp_norm_one_le (I := Fin nA × Fin N))
  | callB adj C =>
    rw [vp_callB, vp_norm_reindex]
    apply vp_bd_opNorm_le _ _ zero_le_one
    intro k
    by_cases h : k ∈ C
    · simpa [h, vp_adj_norm] using (CStarRing.norm_of_mem_unitary hOb).le
    · simpa [h] using (vp_norm_one_le (I := Fin N))

private theorem vp_step_dist {R a I : Type} [Fintype R] [Fintype a] [Fintype I]
    [DecidableEq R] [DecidableEq a] [DecidableEq I] (OA : Matrix (a×I) (a×I) ℂ)
    (Ob Ob' : Matrix I I ℂ) (s : QStep R a I) :
    ‖s.toMatrix OA Ob - s.toMatrix OA Ob'‖ ≤ if s.isCallB then ‖Ob-Ob'‖ else 0 := by
  cases s with
  | gate V => simp [QStep.toMatrix, QStep.isCallB]
  | callA b C => simp [vp_callA, QStep.isCallB]
  | callB b C =>
    rw [vp_callB, vp_callB]
    let e := Equiv.prodAssoc R a I
    change ‖Matrix.reindexAlgEquiv ℂ ℂ e (vp_bd (fun k => if k ∈ C then adjIf b Ob else 1)) -
      Matrix.reindexAlgEquiv ℂ ℂ e (vp_bd (fun k => if k ∈ C then adjIf b Ob' else 1))‖ ≤ ‖Ob-Ob'‖
    rw [← map_sub]
    change ‖Matrix.reindex e e (vp_bd _ - vp_bd _)‖ ≤ _
    rw [vp_norm_reindex, vp_bd_sub]
    apply vp_bd_opNorm_le _ _ (norm_nonneg _)
    intro k
    by_cases h : k ∈ C <;> simp [h, vp_adj_sub, vp_adj_norm]

private theorem vp_col_slice_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (e : J ↪ I) (X : Matrix I I ℂ) (j : I) : vnorm (fun i => X (e i) j) ≤ ‖X‖ := by
  classical
  let d : I → ℂ := Pi.single j 1
  have hd : vnorm d = 1 := by
    have hd0 : vnorm d ^ 2 = 1 := by rw [vp_vnorm_sq_entries]; simp [d, Pi.single_apply, apply_ite]
    nlinarith [show 0 ≤ vnorm d from norm_nonneg _]
  have hmul (i : I) : (X *ᵥ d) i = X i j := by
    exact congrFun (Matrix.mulVec_single_one X j) i
  have h := (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) X).le_opNorm (WithLp.toLp 2 d)
  rw [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at h
  change vnorm (X *ᵥ d) ≤ ‖X‖ * vnorm d at h
  rw [hd, mul_one] at h
  refine le_trans ?_ h
  apply (sq_le_sq₀ (show 0 ≤ vnorm _ from norm_nonneg _) (show 0 ≤ vnorm _ from norm_nonneg _)).mp
  rw [vp_vnorm_sq_entries, vp_vnorm_sq_entries]
  simp only [hmul]
  calc
    ∑ i : J, ‖X (e i) j‖ ^ 2 =
        ∑ k ∈ (Finset.univ : Finset J).map e, ‖X k j‖ ^ 2 :=
          (Finset.sum_map (Finset.univ : Finset J) e (fun k : I => ‖X k j‖ ^ 2)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => sq_nonneg ‖X k j‖)

private theorem vp_output_hybrid {P : Type} (U : QueryAlg P) {N nA : ℕ}
    [NeZero N] [NeZero nA] (p : P) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob Ob' : Matrix (Fin N) (Fin N) ℂ) (hOA : OA ∈ unitaryGroup _ ℂ)
    (hOb : Ob ∈ unitaryGroup _ ℂ) (hOb' : Ob' ∈ unitaryGroup _ ℂ) :
    vnorm (U.output N nA p OA Ob) ≤ 1 ∧ vnorm (U.output N nA p OA Ob') ≤ 1 ∧
    vnorm (U.output N nA p OA Ob - U.output N nA p OA Ob') ≤
      (U.queriesB N nA p : ℝ) * ‖Ob-Ob'‖ := by
  let l := U.steps N nA p
  let F := QStep.toMatrix (R := Fin (U.work N nA p + 1)) OA Ob
  let G := QStep.toMatrix (R := Fin (U.work N nA p + 1)) OA Ob'
  let e : Fin N ↪ Fin (U.work N nA p + 1) × Fin nA × Fin N :=
    ⟨fun i => (0,0,i), fun _ _ h => congrArg (fun t => t.2.2) h⟩
  have hf : ∀ s ∈ l, ‖F s‖ ≤ 1 := vp_step_norm U p OA Ob hOA hOb
  have hg : ∀ s ∈ l, ‖G s‖ ≤ 1 := vp_step_norm U p OA Ob' hOA hOb'
  have hF : U.run N nA p OA Ob = vp_rev_eval F l := by
    unfold QueryAlg.run evalSteps
    rw [vp_rev_eval_is_foldl, mul_one]
  have hG : U.run N nA p OA Ob' = vp_rev_eval G l := by
    unfold QueryAlg.run evalSteps
    rw [vp_rev_eval_is_foldl, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · unfold QueryAlg.output
    rw [hF]
    exact (vp_col_slice_bound e _ (0,0,0)).trans (vp_rev_eval_norm F l hf)
  · unfold QueryAlg.output
    rw [hG]
    exact (vp_col_slice_bound e _ (0,0,0)).trans (vp_rev_eval_norm G l hg)
  · unfold QueryAlg.output QueryAlg.queriesB
    rw [hF, hG]
    exact (vp_col_slice_bound e (vp_rev_eval F l - vp_rev_eval G l) (0,0,0)).trans
      (vp_matrix_hybrid F G QStep.isCallB ‖Ob-Ob'‖ l hf hg (fun s _ => vp_step_dist OA Ob Ob' s))


private theorem vp_triangle {I : Type*} [Fintype I] (u v : I → ℂ) :
    vnorm (u+v) ≤ vnorm u + vnorm v := by
  simpa only [vnorm, WithLp.toLp_add] using
    (norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ I) (WithLp.toLp 2 v))

private theorem vp_vdiff_lip {I : Type*} [Fintype I] (u v : I → ℂ) :
    |vnorm u - vnorm v| ≤ vnorm (u-v) := by
  simpa only [vnorm, WithLp.toLp_sub] using
    (abs_norm_sub_norm_le (WithLp.toLp 2 u : EuclideanSpace ℂ I) (WithLp.toLp 2 v))

private theorem vp_normalize_vnorm {I : Type*} [Fintype I] (u v : I → ℂ)
    (hu : 0 < vnorm u) (hv : 0 < vnorm v) :
    vnorm (BeyondKappaQLS.normalize u - BeyondKappaQLS.normalize v) ≤ 2 * vnorm (u-v) / vnorm v := by
  have h := vp_normalize_lip (WithLp.toLp 2 u : EuclideanSpace ℂ I) (WithLp.toLp 2 v) hu hv
  have hs (r : ℝ) (z : EuclideanSpace ℂ I) : (r : ℂ) • z = r • z := by
    exact algebraMap_smul ℂ r z
  simp only [vnorm, BeyondKappaQLS.normalize, WithLp.toLp_sub, WithLp.toLp_smul,
    ← Complex.ofReal_inv, hs]
  exact h

private theorem vp_normalize_pos_scale {I : Type*} [Fintype I] (u : I → ℂ)
    (hu : 0 < vnorm u) (r : ℝ) (hr : 0 < r) :
    BeyondKappaQLS.normalize ((r : ℂ) • u) = BeyondKappaQLS.normalize u := by
  simp only [BeyondKappaQLS.normalize, vnorm_smul_eq, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.ofReal_mul, smul_smul]
  congr 1
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hu' : (vnorm u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  field_simp

theorem solution (U : QueryAlg (ℝ × ℝ × ℝ)) (hW : HasWeakTruncation U)
    (hQ : HasOptimalStatePrep U) (hM : HasSuccessMargin U) :
    ∀ μ : ℝ, 1 ≤ μ → ∃ C : ℝ, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (N nA : ℕ) [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
        (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ),
        IsQLSInstance A b OA Ob → ∀ αx : ℝ, IsNormApprox μ αx (BeyondKappaQLS.solution A b) →
        ∀ α ε : ℝ, 0 < ε → ε < 1 → ε < ε₀ → effCond A b ε ≤ α →
          Succeeds (U.output N nA (α, αx, ε) OA Ob) (BeyondKappaQLS.normalize (BeyondKappaQLS.solution A b)) (C * ε) := by
  classical
  intro μ hμ
  have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hμ2 : 1 ≤ 2*μ := by linarith
  have hμ20 : 0 < 2*μ := by positivity
  obtain ⟨Cw, hCw, hw⟩ := hW (2*μ) hμ2
  obtain ⟨Cq, hCq, hq⟩ := hQ μ hμ
  obtain ⟨c, hc, hm⟩ := hM (2*μ) hμ2
  let K := Real.sqrt 2 * Cq
  have hK : 0 < K := mul_pos (Real.sqrt_pos.2 (by norm_num)) hCq
  refine ⟨4*K + Cw + 2, by positivity, min (1/4) (c/(4*K)),
    lt_min (by norm_num) (div_pos hc (by positivity)), ?_⟩
  intro N nA _ _ A b OA Ob hinst αx happrox α ε hε hε1 hεsmall hα
  obtain ⟨hA, hAn, hb, hOA, hOb⟩ := hinst
  have he4 : ε < 1/4 := hεsmall.trans_le (min_le_left _ _)
  have heK : 4*K*ε < c := by
    have hh : ε < c/(4*K) := hεsmall.trans_le (min_le_right _ _)
    linarith [(lt_div_iff₀ (show 0 < 4*K by positivity)).mp hh]
  let x := BeyondKappaQLS.solution A b
  let P := svProjLeft A (Set.Icc α⁻¹ 1)
  let B := svProjRight A (Set.Icc α⁻¹ 1)
  let u := B *ᵥ x
  let r := vnorm (P *ᵥ b)
  let b' := bEff A b α
  let Ob' := obEff A b α Ob
  let x' := BeyondKappaQLS.solution A b'
  obtain ⟨hα0, hPH, hPP, hp0, hδ⟩ := left_cut_data A hA hAn b hb ε hε hε1 α hα
  change 0 < α at hα0
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg_v _) (Ne.symm fun h => hp0 ((vnorm_zero_iff _).mp h))
  obtain ⟨_, hAu, hx, htail, hle, hret, hsupp⟩ := vp_cut_transfer A hA hAn b hb ε hε hε1 α hα
  change A *ᵥ u = P *ᵥ b at hAu
  change 0 < vnorm x at hx
  change vnorm (x-u) ≤ vnorm x * ε at htail
  change vnorm u ≤ vnorm x at hle
  change vnorm u ≤ α*r at hret
  change ∀ t : ℝ, t < α⁻¹ → svProjRight A (Set.Icc 0 t) *ᵥ u = 0 at hsupp
  have hkeep : vnorm x / 2 ≤ vnorm u := by
    have hh := vp_vdiff_lip x u
    have h := le_trans (le_abs_self _) (hh.trans htail)
    have hp := mul_le_mul_of_nonneg_left (show ε ≤ 1/2 by linarith) hx.le
    linarith
  have hu : 0 < vnorm u := (by positivity : 0 < vnorm x / 2).trans_le hkeep
  have hbound : vnorm x ≤ 2*α*r := by linarith
  have hdelta : vnorm (b - P *ᵥ b) ≤ r := by
    have ht := (le_div_iff₀ hα0).mp (show vnorm (b-P *ᵥ b) ≤ ε*vnorm x/α from hδ)
    have ht1 := mul_le_mul_of_nonneg_left hbound hε.le
    have ht2 := mul_le_mul_of_nonneg_right (show ε ≤ 1/2 by linarith)
      (show 0 ≤ 2*α*r by positivity)
    have hh : vnorm (b-P *ᵥ b) * α ≤ r*α := by linarith
    exact (mul_le_mul_iff_of_pos_right hα0).mp hh
  have hrstat : r^2 + vnorm (b-P *ᵥ b)^2 = 1 := (projector_stats P hPH hPP b hb hp0).2
  have hr1 : r ≤ 1 := by nlinarith [sq_nonneg (vnorm (b-P *ᵥ b))]
  have hr2 : 1/2 ≤ r := by
    have hsq := (sq_le_sq₀ (norm_nonneg_v _) hr.le).mpr hdelta
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hb' : vnorm b' = 1 := vnorm_normalize _ hp0
  have hPb' : P *ᵥ b' = b' := by
    change P *ᵥ (((r : ℂ)⁻¹) • (P *ᵥ b)) = ((r : ℂ)⁻¹) • (P *ᵥ b)
    rw [mulVec_smul, mulVec_mulVec, hPP]
  have hx' : x' = ((r : ℂ)⁻¹) • u := by
    change A⁻¹ *ᵥ (((r : ℂ)⁻¹) • (P *ᵥ b)) = _
    rw [mulVec_smul, ← hAu, mulVec_mulVec,
      A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
  have hxn : vnorm x' = vnorm u / r := by
    rw [hx', vnorm_smul_eq, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, div_eq_mul_inv, mul_comm]
  have hxle : vnorm x' ≤ 2 * vnorm x := by
    rw [hxn, div_le_iff₀ hr]
    exact hle.trans (by nlinarith [mul_nonneg hx.le (show 0 ≤ r-1/2 by linarith)])
  have hxge : vnorm x / 2 ≤ vnorm x' := by
    rw [hxn, le_div_iff₀ hr]
    refine le_trans ?_ hkeep
    simpa using mul_le_mul_of_nonneg_left hr1 (show 0 ≤ vnorm x / 2 by positivity)
  have hx'0 : 0 < vnorm x' := (by positivity : 0 < vnorm x / 2).trans_le hxge
  have happrox' : IsNormApprox (2*μ) αx x' := by
    obtain ⟨ha, hb⟩ := happrox
    change 1/μ ≤ αx/vnorm x at ha
    change αx/vnorm x ≤ μ at hb
    have hax := (le_div_iff₀ hx).mp ha
    have hbx := (div_le_iff₀ hx).mp hb
    have hxμ : vnorm x ≤ αx*μ := by
      have h := (div_le_iff₀ hμ0).mp (show vnorm x / μ ≤ αx by simpa [div_eq_mul_inv, mul_comm] using hax)
      exact h
    refine ⟨(le_div_iff₀ hx'0).mpr ?_, (div_le_iff₀ hx'0).mpr ?_⟩
    · have hh : vnorm x' / (2*μ) ≤ αx := (div_le_iff₀ hμ20).mpr (by linarith)
      simpa [div_eq_mul_inv, mul_comm] using hh
    · have hm := mul_le_mul_of_nonneg_left hxge hμ0.le
      linarith
  have hnormalize : BeyondKappaQLS.normalize x' = BeyondKappaQLS.normalize u := by
    rw [hx', ← Complex.ofReal_inv]
    exact vp_normalize_pos_scale u hu _ (inv_pos.mpr hr)
  have heff' : effCond A b' ε ≤ α := by
    unfold effCond
    by_cases hn : ({k : ℝ | ∃ t : ℝ, 0 < t ∧ k = t⁻¹ ∧
      ε < vnorm (svProjRight A (Set.Icc 0 t) *ᵥ BeyondKappaQLS.normalize (BeyondKappaQLS.solution A b'))} : Set ℝ).Nonempty
    · apply csSup_le hn
      rintro k ⟨t,ht,rfl,hcut⟩
      have hlow : α⁻¹ ≤ t := by
        by_contra! hnot
        change ε < vnorm (svProjRight A (Set.Icc 0 t) *ᵥ BeyondKappaQLS.normalize x') at hcut
        rw [hnormalize, BeyondKappaQLS.normalize, mulVec_smul, hsupp t hnot, smul_zero] at hcut
        have hh : ε < 0 := by simpa [vnorm] using hcut
        linarith
      simpa using inv_anti₀ (inv_pos.mpr hα0) hlow
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
      exact hα0.le
  obtain ⟨hpal, hprep, -, hObBound⟩ := vp_cor6 A hA hAn b hb Ob hOb ε hε hε1 α hα
  have hOb'u : Ob' ∈ unitaryGroup (Fin N) ℂ := by
    by_cases he : b' = b
    · simpa [Ob', obEff, show bEff A b α = b from he] using hOb.1
    · simpa [Ob', obEff, show bEff A b α ≠ b from he] using mul_mem (hpal he).1 hOb.1
  have hinst' : IsQLSInstance A b' OA Ob' := ⟨hA,hAn,hb',hOA,hOb'u,hprep⟩
  let v := U.output N nA (α,αx,ε) OA Ob
  let w := U.output N nA (α,αx,ε) OA Ob'
  have hmarg : 1/2+c ≤ vnorm w ^ 2 := hm N nA A b' OA Ob' hinst' αx happrox' α ε hε hε1 heff' hPb'
  have hwapprox : vnorm (BeyondKappaQLS.normalize w - BeyondKappaQLS.normalize x') ≤ Cw*ε :=
    ((hw N nA A b' OA Ob' hinst' αx happrox').2 α ε hε hε1 heff' hPb').2
  have hquery := hq N nA A b OA Ob ⟨hA,hAn,hb,hOA,hOb⟩ αx happrox α ε hε hε1 hα
  change (U.queriesB N nA (α,αx,ε) : ℝ) ≤ Cq * α / vnorm x at hquery
  obtain ⟨hv1, hw1, hd⟩ := vp_output_hybrid U (α,αx,ε) OA Ob Ob' hOA.1 hOb.1 hOb'u
  change vnorm v ≤ 1 at hv1
  change vnorm w ≤ 1 at hw1
  have hdist : vnorm (v-w) ≤ K*ε := by
    refine hd.trans ?_
    rw [norm_sub_rev Ob Ob']
    have hB : ‖Ob' - Ob‖ ≤ Real.sqrt 2 * ε * vnorm x / α := by
      rwa [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (mul_le_mul hquery hB (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp [K]
    field_simp [hα0.ne', hx.ne']
  have hnorm : vnorm w - vnorm v ≤ K*ε :=
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact (vp_vdiff_lip v w).trans hdist)
  have hprob : 1/2 < vnorm v^2 := by
    have ha := mul_le_mul_of_nonneg_right hnorm (show 0 ≤ vnorm w+vnorm v by exact add_nonneg (norm_nonneg_v _) (norm_nonneg_v _))
    have hb := mul_le_mul_of_nonneg_left (show vnorm w+vnorm v ≤ 2 by linarith) (show 0 ≤ K*ε by positivity)
    nlinarith
  have hv0 : 0 < vnorm v := by
    by_contra! h
    have hh : vnorm v = 0 := le_antisymm h (norm_nonneg_v _)
    norm_num [hh] at hprob
  have hw0 : 1/2 ≤ vnorm w := by
    nlinarith [norm_nonneg_v w, mul_nonneg (norm_nonneg_v w) (show 0 ≤ 1-vnorm w by linarith)]
  have hnormed : vnorm (BeyondKappaQLS.normalize v - BeyondKappaQLS.normalize w) ≤ 4*K*ε := by
    refine (vp_normalize_vnorm v w hv0 (by linarith)).trans ?_
    apply (div_le_iff₀ (by linarith : 0 < vnorm w)).mpr
    have hh := mul_le_mul_of_nonneg_left hw0 (show 0 ≤ 4*K*ε by positivity)
    nlinarith
  have hfinal : vnorm (BeyondKappaQLS.normalize x' - BeyondKappaQLS.normalize x) ≤ 2*ε := by
    rw [hnormalize]
    refine (vp_normalize_vnorm u x hu hx).trans ?_
    rw [div_le_iff₀ hx]
    have ht : vnorm (u-x) ≤ vnorm x*ε := by
      simpa only [vnorm, WithLp.toLp_sub, norm_sub_rev] using htail
    linarith
  refine ⟨hprob, ?_⟩
  change vnorm (BeyondKappaQLS.normalize v - BeyondKappaQLS.normalize x) ≤ _
  have htel : BeyondKappaQLS.normalize v - BeyondKappaQLS.normalize x =
      (BeyondKappaQLS.normalize v - BeyondKappaQLS.normalize w) +
        ((BeyondKappaQLS.normalize w - BeyondKappaQLS.normalize x') +
          (BeyondKappaQLS.normalize x' - BeyondKappaQLS.normalize x)) := by abel
  calc
    _ ≤ vnorm (BeyondKappaQLS.normalize v - BeyondKappaQLS.normalize w) +
          vnorm (BeyondKappaQLS.normalize w - BeyondKappaQLS.normalize x' +
            (BeyondKappaQLS.normalize x' - BeyondKappaQLS.normalize x)) := by
      rw [htel]
      exact vp_triangle _ _
    _ ≤ (4*K*ε) + (Cw*ε + 2*ε) :=
      add_le_add hnormed ((vp_triangle _ _).trans (add_le_add hwapprox hfinal))
    _ = _ := by ring

