-- Prove2me | solution 1 for QCatCVQC.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:11:08.359046+00:00
-- url     : https://prove2.me/submissions/edd1e0e6-6d2f-4fb4-ae85-2d753e29366b

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC
open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

set_option linter.unusedSectionVars false

namespace Lemma1Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma orthonormal_vecs {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) (i j : ι) :
    star (⇑(hH.eigenvectorBasis i)) ⬝ᵥ ⇑(hH.eigenvectorBasis j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [dotProduct_comm]
  exact h

lemma sum_proj {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    ∑ j, proj (⇑(hH.eigenvectorBasis j)) = (1 : Matrix ι ι ℂ) := by
  have hU := (hH.eigenvectorUnitary).2
  rw [Matrix.mem_unitaryGroup_iff] at hU
  rw [← hU]
  funext a b
  simp [proj, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.star_apply]

lemma decomp {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    ρ = ∑ j, ((hH.eigenvalues j : ℝ) : ℂ) • proj (⇑(hH.eigenvectorBasis j)) := by
  conv_lhs => rw [← Matrix.mul_one ρ, ← sum_proj hH]
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [proj, Matrix.mul_vecMulVec, hH.mulVec_eigenvectorBasis, Matrix.smul_vecMulVec,
    ← Complex.coe_smul]

lemma proj_mul_proj {u w : ι → ℂ} (h : star u ⬝ᵥ w = 0) : proj u * proj w = 0 := by
  rw [proj, proj, Matrix.vecMulVec_mul_vecMulVec, h, zero_smul]
  ext a b
  simp [Matrix.vecMulVec_apply]

lemma trace_proj (u : ι → ℂ) : (proj u).trace = star u ⬝ᵥ u := by
  simp [proj, Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]

lemma trace_mul_proj (E : Matrix ι ι ℂ) (u : ι → ℂ) :
    (E * proj u).trace = star u ⬝ᵥ (E *ᵥ u) := by
  rw [proj, Matrix.mul_vecMulVec]
  simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]

lemma expect_nonneg {E : Matrix ι ι ℂ} (hE : E.PosSemidef) (u : ι → ℂ) : 0 ≤ expect E u := by
  have h := hE.dotProduct_mulVec_nonneg u
  unfold expect
  have := (Complex.le_def.mp h).1
  simpa using this

lemma expect_le_one {E : Matrix ι ι ℂ} (hE : (1 - E).PosSemidef) (u : ι → ℂ)
    (hu : star u ⬝ᵥ u = 1) : expect E u ≤ 1 := by
  have h := hE.dotProduct_mulVec_nonneg u
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hu] at h
  have := (Complex.le_def.mp h).1
  unfold expect
  simp only [Complex.zero_re, Complex.sub_re, Complex.one_re] at this
  linarith

end Lemma1Aux

open Lemma1Aux in
/-- **Lemma 1 (Mixed to Pure)** (arXiv:2602.09282v2, p. 15, PDF 18). Let `V` be a binary-outcome
measurement (not necessarily projective) with accepting effect `E`. Every state `ρ` with
`Pr[Accept ← V(ρ)] ≥ 1 − γ` decomposes as `ρ = q_good ρ_good + q_bad ρ_bad`, a mixture over two
orthogonal mixed states with `q_bad ≤ √γ`, where `ρ_good` is a convex combination of pure states `|ψ⟩`
with `Pr[Accept ← V(|ψ⟩)] ≥ 1 − √γ`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (E ρ : Matrix ι ι ℂ) (γ : ℝ)
    (hE : IsEffect E) (hρ : IsDensity ρ) (hacc : 1 - γ ≤ accProb E ρ) :
    GoodBadDecomp ρ E (Real.sqrt γ) (1 - Real.sqrt γ) := by
  obtain ⟨hpsd, htr⟩ := hρ
  have hH : ρ.IsHermitian := hpsd.1
  set v : ι → ι → ℂ := fun j => ⇑(hH.eigenvectorBasis j) with hv
  set e : ι → ℝ := hH.eigenvalues with he
  have horth : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := orthonormal_vecs hH
  have hunit : ∀ j, star (v j) ⬝ᵥ v j = 1 := fun j => by rw [horth]; simp
  have hdec : ρ = ∑ j, ((e j : ℝ) : ℂ) • proj (v j) := decomp hH
  have he0 : ∀ j, 0 ≤ e j := fun j => hpsd.eigenvalues_nonneg j
  have hesum : ∑ j, e j = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  set a : ι → ℝ := fun j => expect E (v j) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => expect_nonneg hE.1 (v j)
  have ha1 : ∀ j, a j ≤ 1 := fun j => expect_le_one hE.2 (v j) (hunit j)
  -- acceptance probability in the eigenbasis
  have hacc' : accProb E ρ = ∑ j, e j * a j := by
    unfold accProb
    conv_lhs => rw [hdec]
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_proj, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  -- the good and bad index sets
  set G : Finset ι := Finset.univ.filter fun j => 1 - Real.sqrt γ ≤ a j with hG
  set Bd : Finset ι := Finset.univ.filter fun j => ¬ (1 - Real.sqrt γ ≤ a j) with hBd
  set qg : ℝ := ∑ j ∈ G, e j with hqg
  set qb : ℝ := ∑ j ∈ Bd, e j with hqb
  have hqg0 : 0 ≤ qg := Finset.sum_nonneg fun j _ => he0 j
  have hqb0 : 0 ≤ qb := Finset.sum_nonneg fun j _ => he0 j
  have hsum : qg + qb = 1 := by
    rw [hqg, hqb, Finset.sum_filter_add_sum_filter_not, hesum]
  set SG : Matrix ι ι ℂ := ∑ j ∈ G, ((e j : ℝ) : ℂ) • proj (v j) with hSG
  set SB : Matrix ι ι ℂ := ∑ j ∈ Bd, ((e j : ℝ) : ℂ) • proj (v j) with hSB
  set ρg : Matrix ι ι ℂ := ((qg⁻¹ : ℝ) : ℂ) • SG with hρg
  set ρb : Matrix ι ι ℂ := ((qb⁻¹ : ℝ) : ℂ) • SB with hρb
  -- a vanishing total weight forces a vanishing partial sum
  have hzero : ∀ S : Finset ι, ∑ j ∈ S, e j = 0 →
      ∑ j ∈ S, ((e j : ℝ) : ℂ) • proj (v j) = 0 := by
    intro S hS
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => he0 j)).mp hS
    exact Finset.sum_eq_zero fun j hj => by rw [hall j hj]; simp
  have hscale : ∀ (q : ℝ) (S : Finset ι), q = ∑ j ∈ S, e j →
      ((q : ℝ) : ℂ) • (((q⁻¹ : ℝ) : ℂ) • ∑ j ∈ S, ((e j : ℝ) : ℂ) • proj (v j)) =
        ∑ j ∈ S, ((e j : ℝ) : ℂ) • proj (v j) := by
    intro q S hq
    by_cases hq0 : q = 0
    · rw [hzero S (hq ▸ hq0), smul_zero, smul_zero]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hq0, Complex.ofReal_one, one_smul]
  have hgS : ((qg : ℝ) : ℂ) • ρg = SG := hscale qg G rfl
  have hbS : ((qb : ℝ) : ℂ) • ρb = SB := hscale qb Bd rfl
  refine ⟨qg, qb, ρg, ρb, hqg0, hqb0, hsum, ?_, ?_, ?_, ?_, ?_⟩
  · -- the mixture
    rw [hgS, hbS, hSG, hSB, hG, hBd, Finset.sum_filter_add_sum_filter_not]
    exact hdec
  · -- orthogonality
    rw [hgS, hbS, hSG, hSB, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := by
      intro h
      rw [h] at hi
      simp only [hG, hBd, Finset.mem_filter] at hi hj
      exact hj.2 hi.2
    rw [Matrix.smul_mul, Matrix.mul_smul, proj_mul_proj (by rw [horth, if_neg hij]), smul_zero,
      smul_zero]
  · -- the bad state is a density operator
    intro hqbpos
    refine ⟨?_, ?_⟩
    · rw [hρb]
      have hSBpsd : SB.PosSemidef := by
        rw [hSB]
        refine Matrix.posSemidef_sum _ fun j _ => ?_
        exact (Matrix.posSemidef_vecMulVec_self_star (v j)).smul
          (by exact_mod_cast he0 j)
      exact hSBpsd.smul (by exact_mod_cast (inv_nonneg.mpr hqb0))
    · rw [hρb, Matrix.trace_smul, hSB, Matrix.trace_sum]
      have : ∑ j ∈ Bd, (((e j : ℝ) : ℂ) • proj (v j)).trace = ((qb : ℝ) : ℂ) := by
        rw [hqb, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.trace_smul, trace_proj, hunit, smul_eq_mul, mul_one]
      rw [this, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hqbpos.ne', Complex.ofReal_one]
  · -- Markov's inequality
    have hdef : ∑ j, e j * (1 - a j) ≤ γ := by
      have : ∑ j, e j * (1 - a j) = 1 - accProb E ρ := by
        rw [hacc']
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hesum]
      linarith
    have hterm : ∀ j, 0 ≤ e j * (1 - a j) := fun j => mul_nonneg (he0 j) (by linarith [ha1 j])
    have hbad : ∑ j ∈ Bd, e j * (1 - a j) ≤ γ := by
      refine le_trans ?_ hdef
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hterm j
    by_cases hγ : 0 < γ
    · have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
      have hlow : Real.sqrt γ * qb ≤ ∑ j ∈ Bd, e j * (1 - a j) := by
        rw [hqb, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [hBd, Finset.mem_filter, not_le] at hj
        nlinarith [he0 j, hj.2]
      have h2 : Real.sqrt γ * qb ≤ Real.sqrt γ * Real.sqrt γ := by
        rw [Real.mul_self_sqrt hγ.le]
        linarith
      exact le_of_mul_le_mul_left h2 hs
    · have hγ' : γ ≤ 0 := not_lt.mp hγ
      rw [Real.sqrt_eq_zero'.mpr hγ']
      have hall : ∀ j ∈ Bd, e j * (1 - a j) = 0 := by
        have h0 : ∑ j ∈ Bd, e j * (1 - a j) = 0 :=
          le_antisymm (le_trans hbad hγ') (Finset.sum_nonneg fun j _ => hterm j)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).mp h0
      have : qb = 0 := by
        rw [hqb]
        refine Finset.sum_eq_zero fun j hj => ?_
        have h1 := hall j hj
        simp only [hBd, Finset.mem_filter, not_le] at hj
        rw [Real.sqrt_eq_zero'.mpr hγ'] at hj
        have hpos : 0 < 1 - a j := by linarith [hj.2]
        rcases mul_eq_zero.mp h1 with h | h
        · exact h
        · linarith
      rw [this]
  · -- the good part is a convex combination of good pure states
    intro hqgpos
    refine ⟨G.card, fun i => e (G.equivFin.symm i) / qg, fun i => v (G.equivFin.symm i),
      fun i => div_nonneg (he0 _) hqg0, ?_, fun i => hunit _, ?_, ?_⟩
    · rw [← Finset.sum_div, div_eq_one_iff_eq hqgpos.ne']
      rw [Equiv.sum_comp G.equivFin.symm (fun x => e x), hqg]
      exact Finset.sum_coe_sort G e
    · rw [hρg, hSG, Finset.smul_sum]
      rw [Equiv.sum_comp G.equivFin.symm
        (fun x : G => (((e x / qg : ℝ)) : ℂ) • proj (v x))]
      rw [← Finset.sum_coe_sort G]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul, div_eq_inv_mul]
    · intro i
      have hmem := (G.equivFin.symm i).2
      simp only [hG, Finset.mem_filter] at hmem
      exact hmem.2
