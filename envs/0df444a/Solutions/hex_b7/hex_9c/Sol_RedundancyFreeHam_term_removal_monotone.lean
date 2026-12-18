-- Prove2me | solution 1 for RedundancyFreeHam.term_removal_monotone
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:29:44.452749+00:00
-- url     : https://prove2.me/submissions/0493696c-3162-4c92-82f7-49a776de2629

import Mathlib
import Definitions.hex_04.hex_8e.Def_RedundancyFreeHam_Basic

open Matrix

open RedundancyFreeHam

namespace P2M_TRM

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma adj_dot (A : Matrix κ κ ℂ) (x v : κ → ℂ) : star x ⬝ᵥ (A *ᵥ v) = star (Aᴴ *ᵥ x) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

lemma exp_herm (X : Matrix κ κ ℂ) (hX : X.IsHermitian) :
    NormedSpace.exp X = (hX.eigenvectorUnitary : Matrix κ κ ℂ) *
      diagonal (fun k => ((Real.exp (hX.eigenvalues k) : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix κ κ ℂ) := by
  have hs := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U : Matrix κ κ ℂ := (hX.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUU
  have hunit : IsUnit U := ⟨⟨U, star U, hUU', hUU⟩, rfl⟩
  have hd : NormedSpace.exp (RCLike.ofReal ∘ hX.eigenvalues : κ → ℂ) =
      fun k => ((Real.exp (hX.eigenvalues k) : ℝ) : ℂ) := by
    rw [Pi.exp_def]
    funext k
    simp only [Function.comp_apply]
    rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    rfl
  conv_lhs => rw [hs, ← hinv]
  rw [Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, hinv, hd]

lemma re_quad_diag (U : Matrix κ κ ℂ) (hUU : star U * U = 1) (d : κ → ℝ) (v : κ → ℂ) :
    (star v ⬝ᵥ ((U * diagonal (fun k => ((d k : ℝ) : ℂ)) * star U) *ᵥ v)).re =
      ∑ k, d k * Complex.normSq ((star U *ᵥ v) k) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, adj_dot U, show Uᴴ = star U from rfl]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, show (starRingEnd ℂ) ((star U *ᵥ v) k) * ((d k : ℂ) * (star U *ᵥ v) k) =
    (d k : ℂ) * ((starRingEnd ℂ) ((star U *ᵥ v) k) * (star U *ᵥ v) k) by ring,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma normSq_sum (U : Matrix κ κ ℂ) (hUU' : U * star U = 1) (v : κ → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∑ k, Complex.normSq ((star U *ᵥ v) k) = 1 := by
  have h : star (star U *ᵥ v) ⬝ᵥ (star U *ᵥ v) = 1 := by
    rw [adj_dot (star U) (star U *ᵥ v) v]
    rw [show (star U)ᴴ = U from by rw [show star U = Uᴴ from rfl, conjTranspose_conjTranspose],
      mulVec_mulVec, hUU', one_mulVec, hv]
  have h2 := congrArg Complex.re h
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

lemma peierls (X : Matrix κ κ ℂ) (hX : X.IsHermitian) (v : κ → ℂ) (hv : star v ⬝ᵥ v = 1) :
    Real.exp (star v ⬝ᵥ (X *ᵥ v)).re ≤ (star v ⬝ᵥ (NormedSpace.exp X *ᵥ v)).re := by
  have hs := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U : Matrix κ κ ℂ := (hX.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hX' : X = U * diagonal (fun k => ((hX.eigenvalues k : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hs]
    rfl
  have e1 : (star v ⬝ᵥ (X *ᵥ v)).re = ∑ k, hX.eigenvalues k * Complex.normSq ((star U *ᵥ v) k) := by
    conv_lhs => rw [hX']
    exact re_quad_diag U hUU _ v
  have e2 : (star v ⬝ᵥ (NormedSpace.exp X *ᵥ v)).re =
      ∑ k, Real.exp (hX.eigenvalues k) * Complex.normSq ((star U *ᵥ v) k) := by
    rw [exp_herm X hX]
    exact re_quad_diag U hUU _ v
  have hw := normSq_sum U hUU' v hv
  rw [e1, e2]
  have := (convexOn_exp).map_sum_le (t := Finset.univ) (w := fun k => Complex.normSq ((star U *ᵥ v) k))
    (p := fun k => hX.eigenvalues k) (fun k _ => Complex.normSq_nonneg _) hw (fun k _ => Set.mem_univ _)
  simp only [smul_eq_mul] at this
  calc Real.exp (∑ k, hX.eigenvalues k * Complex.normSq ((star U *ᵥ v) k))
      = Real.exp (∑ k, Complex.normSq ((star U *ᵥ v) k) * hX.eigenvalues k) := by
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ ≤ ∑ k, Complex.normSq ((star U *ᵥ v) k) * Real.exp (hX.eigenvalues k) := this
    _ = ∑ k, Real.exp (hX.eigenvalues k) * Complex.normSq ((star U *ᵥ v) k) := by
        refine Finset.sum_congr rfl fun k _ => ?_; ring

lemma trace_basis (V : Matrix κ κ ℂ) (hVV : V * star V = 1) (Z : Matrix κ κ ℂ) :
    Z.trace = ∑ k, star (fun i => V i k) ⬝ᵥ (Z *ᵥ fun i => V i k) := by
  have h1 : Z.trace = (star V * Z * V).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hVV, Matrix.mul_one]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.diag, Matrix.mul_apply, dotProduct, mulVec, Pi.star_apply, Matrix.star_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma col_unit (V : Matrix κ κ ℂ) (hVV : star V * V = 1) (k : κ) :
    star (fun i => V i k) ⬝ᵥ (fun i => V i k) = 1 := by
  have := congrFun (congrFun hVV k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  rw [← this]
  simp only [dotProduct, Pi.star_apply, Matrix.star_apply]

lemma trace_exp_mid (X Y : Matrix κ κ ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (NormedSpace.exp ((1 / 2 : ℂ) • (X + Y))).trace.re ≤
      ((NormedSpace.exp X).trace.re + (NormedSpace.exp Y).trace.re) / 2 := by
  have hA : ((1 / 2 : ℂ) • (X + Y)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, (hX.add hY).eq]
    congr 1
    simp
  set A := (1 / 2 : ℂ) • (X + Y) with hAdef
  set V : Matrix κ κ ℂ := (hA.eigenvectorUnitary : Matrix κ κ ℂ) with hV
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self _
  have hVV' : V * star V = 1 := Unitary.coe_mul_star_self _
  set col : κ → κ → ℂ := fun k i => V i k with hcol
  have hcolb : ∀ k, (fun i => V i k) = ⇑(hA.eigenvectorBasis k) := by
    intro k; funext i; rfl
  -- trace of exp A
  have htA : (NormedSpace.exp A).trace.re = ∑ k, Real.exp (hA.eigenvalues k) := by
    rw [exp_herm A hA, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [show star (hA.eigenvectorUnitary : Matrix κ κ ℂ) * (hA.eigenvectorUnitary : Matrix κ κ ℂ) = 1 from
      Unitary.coe_star_mul_self _, Matrix.mul_one, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hμ : ∀ k, hA.eigenvalues k = ((star (col k) ⬝ᵥ (X *ᵥ col k)).re +
      (star (col k) ⬝ᵥ (Y *ᵥ col k)).re) / 2 := by
    intro k
    rw [hA.eigenvalues_eq k, ← hcolb k]
    show (star (col k) ⬝ᵥ (A *ᵥ col k)).re = _
    rw [hAdef, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, smul_eq_mul,
      Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im]
    norm_num
    ring
  have htX := trace_basis V hVV' (NormedSpace.exp X)
  have htY := trace_basis V hVV' (NormedSpace.exp Y)
  rw [htA, htX, htY, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hμ k]
  have hu := col_unit V hVV k
  have p1 := peierls X hX (col k) hu
  have p2 := peierls Y hY (col k) hu
  have hc := (convexOn_exp).2 (Set.mem_univ ((star (col k) ⬝ᵥ (X *ᵥ col k)).re))
    (Set.mem_univ ((star (col k) ⬝ᵥ (Y *ᵥ col k)).re)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have e : ((star (col k) ⬝ᵥ (X *ᵥ col k)).re + (star (col k) ⬝ᵥ (Y *ᵥ col k)).re) / 2 =
      1 / 2 * (star (col k) ⬝ᵥ (X *ᵥ col k)).re + 1 / 2 * (star (col k) ⬝ᵥ (Y *ᵥ col k)).re := by ring
  rw [e]
  linarith

section Even

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma word_cons (O : ι → Matrix κ κ ℂ) (i : ι) (l : List ι) :
    wordProd O (i :: l) = O i * wordProd O l := by
  simp [wordProd]

lemma pow_expand (O : ι → Matrix κ κ ℂ) (c : ι → ℂ) (N : ℕ) :
    (∑ i, c i • O i) ^ N = ∑ w : Fin N → ι, (∏ t, c (w t)) • wordProd O (List.ofFn w) := by
  induction N with
  | zero =>
    simp [wordProd]
  | succ N ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => ι)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
      word_cons, smul_mul_smul_comm, mul_smul]

lemma count_ofFn {N : ℕ} (w : Fin N → ι) (k : ι) :
    (List.ofFn w).count k = (Finset.univ.filter (fun t => w t = k)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun t => w t.succ), Finset.card_filter,
      Finset.card_filter, Fin.sum_univ_succ]
    by_cases h : w 0 = k
    · simp [h]; ring
    · have h' : ¬ (w 0 == k) = true := by simpa using h
      simp [h, h']

lemma trace_pow_even (O : ι → Matrix κ κ ℂ) (hRF : IsRedundancyFree O) (J : ι → ℝ) (k : ι) (x : ℝ)
    (N : ℕ) :
    ((∑ i, ((if i = k then (x : ℂ) else (J i : ℂ))) • O i) ^ N).trace =
      ((∑ i, ((if i = k then (-x : ℂ) else (J i : ℂ))) • O i) ^ N).trace := by
  rw [pow_expand, pow_expand, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  by_cases hodd : Odd ((List.ofFn w).count k)
  · rw [hRF (List.ofFn w) ⟨k, hodd⟩, mul_zero, mul_zero]
  · have heven : Even ((Finset.univ.filter (fun t => w t = k)).card) := by
      rw [← count_ofFn]; exact Nat.not_odd_iff_even.mp hodd
    congr 1
    have hprod : ∏ t, (if w t = k then (-x : ℂ) else (J (w t) : ℂ)) =
        (∏ t, (if w t = k then (-1 : ℂ) else 1)) * ∏ t, (if w t = k then (x : ℂ) else (J (w t) : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      split_ifs <;> ring
    have hsign : ∏ t, (if w t = k then (-1 : ℂ) else 1) = 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, heven.neg_one_pow]
    rw [hprod, hsign, one_mul]

end Even

section ExpTrace

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

lemma trace_exp_eq_of_pow (M M' : Matrix κ κ ℂ) (h : ∀ N : ℕ, (M ^ N).trace = (M' ^ N).trace) :
    (NormedSpace.exp M).trace = (NormedSpace.exp M').trace := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℚ)]
  let T : Matrix κ κ ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap κ ℂ ℂ)
  have hT : ∀ A, T A = A.trace := fun A => rfl
  simp only
  rw [← hT, ← hT, T.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℚ) M),
    T.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℚ) M')]
  congr 1
  funext N
  rw [hT, hT, Matrix.trace_smul, Matrix.trace_smul, h N]

end ExpTrace

lemma herm_real_smul (M : Matrix κ κ ℂ) (hM : M.IsHermitian) (r : ℝ) : ((r : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, hM.eq]
  congr 1
  simp

end P2M_TRM

open P2M_TRM

/-- **Term-removal monotonicity** (arXiv:2610.03697v1, Section IV F 2, p. 14). Let `O_i` be
Hermitian operators with `‖O_i‖ ≤ 1` forming a redundancy-free family, `J` real couplings and `k`
an index. Removing the term `O_k` cannot increase the partition function: for every real `x`,
`Tr exp(Σ_{i ≠ k} J_i O_i) ≤ Tr exp(Σ_{i ≠ k} J_i O_i + x O_k)`. -/
theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (O : ι → Matrix κ κ ℂ) (hHerm : ∀ i, (O i).IsHermitian)
    (hNorm : ∀ i, opNorm (O i) ≤ 1) (hRF : IsRedundancyFree O) (J : ι → ℝ) (k : ι) (x : ℝ) :
    (NormedSpace.exp (∑ i ∈ Finset.univ.erase k, (J i : ℂ) • O i)).trace.re ≤
      (NormedSpace.exp (∑ i ∈ Finset.univ.erase k, (J i : ℂ) • O i + (x : ℂ) • O k)).trace.re := by
  classical
  set A : Matrix κ κ ℂ := ∑ i ∈ Finset.univ.erase k, (J i : ℂ) • O i with hA
  have hsumc : ∀ y : ℝ, A + (y : ℂ) • O k = ∑ i, ((if i = k then (y : ℂ) else (J i : ℂ))) • O i := by
    intro y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl, add_comm, hA]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  have hAH : A.IsHermitian := by
    rw [hA]
    induction (Finset.univ.erase k) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (herm_real_smul (O a) (hHerm a) (J a)).add ih
  have hXH : (A + (x : ℂ) • O k).IsHermitian := hAH.add (herm_real_smul (O k) (hHerm k) x)
  have hYH : (A + ((-x : ℝ) : ℂ) • O k).IsHermitian := hAH.add (herm_real_smul (O k) (hHerm k) (-x))
  have heq : (NormedSpace.exp (A + (x : ℂ) • O k)).trace =
      (NormedSpace.exp (A + ((-x : ℝ) : ℂ) • O k)).trace := by
    apply trace_exp_eq_of_pow
    intro N
    rw [hsumc x, hsumc (-x)]
    have := trace_pow_even O hRF J k x N
    push_cast at this ⊢
    exact this
  have hmid := trace_exp_mid (A + (x : ℂ) • O k) (A + ((-x : ℝ) : ℂ) • O k) hXH hYH
  have hhalf : (1 / 2 : ℂ) • ((A + (x : ℂ) • O k) + (A + ((-x : ℝ) : ℂ) • O k)) = A := by
    have : (A + (x : ℂ) • O k) + (A + ((-x : ℝ) : ℂ) • O k) = (2 : ℂ) • A := by
      push_cast
      rw [neg_smul, two_smul]
      abel
    rw [this, smul_smul]
    norm_num
  rw [hhalf, ← heq] at hmid
  linarith
