-- Prove2me | solution 1 for BeyondKappaQLS.corollary_4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T22:09:25.071284+00:00
-- url     : https://prove2.me/submissions/74ff84ba-de41-48ca-bc6a-04f3893df059

import Mathlib
import Definitions.hex_30.hex_2e.Def_BeyondKappaQLS_SVD

set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator ComplexOrder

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

private theorem normalize_scale_inv {n : Type*} [Fintype n] (x : n → ℂ)
    (r : ℝ) (hr : 0 < r) : BeyondKappaQLS.normalize ((r : ℂ)⁻¹ • x) = BeyondKappaQLS.normalize x := by
  simp only [BeyondKappaQLS.normalize, vnorm_smul_eq, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.ofReal_mul, Complex.ofReal_inv, smul_smul]
  congr 1
  rw [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne'), mul_one]

private theorem normalization_shift {n : Type*} [Fintype n] (x : n → ℂ) (hx : x ≠ 0) :
    vnorm (BeyondKappaQLS.normalize x - x) = |1 - vnorm x| := by
  have hp : 0 < vnorm x := lt_of_le_of_ne (norm_nonneg_v x)
    (Ne.symm fun h => hx ((vnorm_zero_iff x).mp h))
  have hs : BeyondKappaQLS.normalize x - x = (((vnorm x : ℂ)⁻¹) - 1) • x := by
    rw [sub_smul, one_smul, BeyondKappaQLS.normalize]
  rw [hs]
  rw [vnorm_smul_eq, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    |(vnorm x)⁻¹ - 1| * vnorm x =
        |((vnorm x)⁻¹ - 1) * vnorm x| := by rw [abs_mul, abs_of_pos hp]
    _ = |1 - vnorm x| := by
      congr 1
      rw [sub_mul, inv_mul_cancel₀ hp.ne', one_mul]

theorem solution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A) (hA1 : opNorm A ≤ 1)
    (b : Fin N → ℂ) (hb : vnorm b = 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (α : ℝ) (hα : effCond A b ε ≤ α) :
    vnorm (BeyondKappaQLS.normalize (svProjRight A (Set.Icc α⁻¹ 1) *ᵥ BeyondKappaQLS.solution A b) -
      BeyondKappaQLS.normalize (BeyondKappaQLS.solution A b)) ≤ 2 * ε := by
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
  have hp' : vnorm (p - z) ≤ ε := by
    unfold vnorm at *
    rw [WithLp.toLp_sub] at hp ⊢
    simpa [norm_sub_rev] using hp
  have hshift : vnorm (BeyondKappaQLS.normalize p - p) ≤ ε := by
    rw [normalization_shift p hp0]
    have hrev := abs_norm_sub_norm_le (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin N))
      (WithLp.toLp 2 p : EuclideanSpace ℂ (Fin N))
    rw [← WithLp.toLp_sub] at hrev
    change |vnorm z - vnorm p| ≤ vnorm (z - p) at hrev
    rw [hz] at hrev
    exact hrev.trans hp
  have hscale : BeyondKappaQLS.normalize p = BeyondKappaQLS.normalize (svProjRight A R *ᵥ x) := by
    rw [show p = svProjRight A R *ᵥ (((vnorm x : ℂ)⁻¹) • x) from rfl, mulVec_smul]
    apply normalize_scale_inv
    exact lt_of_le_of_ne (norm_nonneg_v x) (Ne.symm fun h => hx ((vnorm_zero_iff x).mp h))
  change vnorm (BeyondKappaQLS.normalize (svProjRight A R *ᵥ x) - z) ≤ _
  rw [← hscale]
  have htr : vnorm (BeyondKappaQLS.normalize p - z) ≤ vnorm (BeyondKappaQLS.normalize p - p) + vnorm (p - z) := by
    unfold vnorm
    simp only [WithLp.toLp_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith
