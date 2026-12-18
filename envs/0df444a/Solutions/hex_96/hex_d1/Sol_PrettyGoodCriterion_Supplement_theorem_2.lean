-- Prove2me | solution 1 for PrettyGoodCriterion.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:43:02.23058+00:00
-- url     : https://prove2.me/submissions/7a3c8be1-425c-4b80-ba73-076753cbc468

import Mathlib
import Definitions.hex_9d.hex_de.Def_PrettyGoodCriterion_rateFunction
import Definitions.hex_95.hex_47.Def_HoneycombCodes_RMQC
import Definitions.hex_65.hex_a6.Def_HoneycombCodes_M2
import Theorems.hex_3c.hex_e3.Thm_PrettyGoodCriterion_theorem_1_pretty_good_criterion

open scoped ComplexOrder
open Matrix

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace S2

section CFC
variable {n : Type} [Fintype n] [DecidableEq n]

lemma herm_decomp {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
      * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

lemma cfc_decomp {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ)
      * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))
      * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

lemma eigU_conj_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self]

lemma eigU_mul_conj {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.mul_star_self_of_mem (hA.eigenvectorUnitary).2

lemma cfc_mulVec_eigen {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {v : n → ℂ} {lam : ℝ}
    (hv : A *ᵥ v = (lam : ℂ) • v) : cfc f A *ᵥ v = ((f lam : ℝ) : ℂ) • v := by
  set W := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have h1 : Wᴴ * W = 1 := eigU_conj_mul hA
  have h2 : W * Wᴴ = 1 := eigU_mul_conj hA
  set w := Wᴴ *ᵥ v with hw
  have hvw : W *ᵥ w = v := by rw [hw, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hD : diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *ᵥ w = (lam : ℂ) • w := by
    have := congrArg (fun z => Wᴴ *ᵥ z) hv
    rw [herm_decomp hA] at this
    rw [Matrix.mulVec_smul, ← hw] at this
    rw [← this, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [show Wᴴ * (W * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Wᴴ)
        = (Wᴴ * W) * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Wᴴ by
          simp only [Matrix.mul_assoc], h1, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  have hDf : diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *ᵥ w = ((f lam : ℝ) : ℂ) • w := by
    funext j
    have hj := congrFun hD j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj ⊢
    by_cases hwj : w j = 0
    · rw [hwj]; simp
    · have : ((hA.eigenvalues j : ℝ) : ℂ) = (lam : ℂ) := mul_right_cancel₀ hwj hj
      have : hA.eigenvalues j = lam := by exact_mod_cast this
      rw [this]
  rw [cfc_decomp hA f, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hw, hDf,
    Matrix.mulVec_smul, hvw]

lemma cfc_diagonal (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i => ((d i : ℝ) : ℂ))) = diagonal (fun i => ((f (d i) : ℝ) : ℂ)) := by
  have hH : (diagonal (fun i => ((d i : ℝ) : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp [Pi.star_apply])
  ext i j
  have hv : diagonal (fun i => ((d i : ℝ) : ℂ)) *ᵥ Pi.single j 1
      = ((d j : ℝ) : ℂ) • (Pi.single j 1 : n → ℂ) := by
    funext k
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_apply, hk]
  have := congrFun (cfc_mulVec_eigen hH f hv) i
  simp only [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul] at this
  rw [show cfc f (diagonal fun i => ((d i : ℝ) : ℂ)) i j
      = ((cfc f (diagonal fun i => ((d i : ℝ) : ℂ))).col j) i from rfl, this]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Pi.single_apply, hij, Matrix.diagonal_apply_ne _ hij]

end CFC

section Ent2
open HoneycombCodes

lemma trace_cfc {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp

lemma vnEntropy_eq {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    QAlgorithms.vnEntropy A = ∑ i, hA.eigenvalues i * (-Real.logb 2 (hA.eigenvalues i)) := by
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc hA, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma H2_symm (t : ℝ) : H2 (1 - t) = H2 t := by unfold H2; ring_nf

lemma H2_eq (t : ℝ) : H2 t = Real.binEntropy t / Real.log 2 := by
  unfold H2 Real.binEntropy Real.logb
  simp only [Real.log_inv]
  ring

lemma H2_continuous : Continuous H2 := by
  have : H2 = fun t => Real.binEntropy t / Real.log 2 := funext H2_eq
  rw [this]
  exact Real.binEntropy_continuous.div_const _

lemma Jmap_continuous : Continuous Jmap := by
  unfold Jmap; fun_prop

lemma g_continuous : Continuous g := by
  unfold g
  exact H2_continuous.comp Jmap_continuous

lemma H2_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ H2 t := by
  rw [H2_eq]
  exact div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_nonneg (by norm_num))

lemma H2_le_one (t : ℝ) : H2 t ≤ 1 := by
  rw [H2_eq, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

lemma Jmap_mem {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ Jmap q ∧ Jmap q ≤ 1 := by
  unfold Jmap
  have hs : Real.sqrt (1 - q) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hs0 : 0 ≤ Real.sqrt (1 - q) := Real.sqrt_nonneg _
  constructor <;> linarith

lemma g_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ g q := by
  unfold g
  exact H2_nonneg (Jmap_mem h0 h1).1 (Jmap_mem h0 h1).2

lemma g_le_one (q : ℝ) : g q ≤ 1 := H2_le_one _

lemma g_zero : g 0 = 0 := by
  unfold g Jmap H2; simp

lemma vnEntropy_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) (htr : A.trace = 1) :
    QAlgorithms.vnEntropy A = g (4 * A.det.re) := by
  set e := hA.1.eigenvalues with he
  have hsum : e 0 + e 1 = 1 := by
    have h := hA.1.trace_eq_sum_eigenvalues
    rw [htr, Fin.sum_univ_two] at h
    have h' := congrArg Complex.re h
    simp at h'
    rw [he]; linarith
  have hprod : e 0 * e 1 = A.det.re := by
    have h := hA.1.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_two] at h
    rw [h]
    simp [← Complex.ofReal_mul]
    rfl
  rw [vnEntropy_eq hA.1, Fin.sum_univ_two]
  have h1 : e 1 = 1 - e 0 := by linarith
  have hH : e 0 * (-Real.logb 2 (e 0)) + e 1 * (-Real.logb 2 (e 1)) = H2 (e 0) := by
    rw [h1]; unfold H2; ring
  rw [hH]
  unfold g Jmap
  have hdet : 4 * A.det.re = 1 - (1 - 2 * e 0) ^ 2 := by rw [← hprod, h1]; ring
  rw [hdet, show 1 - (1 - (1 - 2 * e 0) ^ 2) = (1 - 2 * e 0) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_total (e 0) (1 / 2) with h | h
  · rw [abs_of_nonneg (by linarith)]
    congr 1; ring
  · rw [abs_of_nonpos (by linarith), show (1 - -(1 - 2 * e 0)) / 2 = 1 - e 0 by ring, H2_symm]

end Ent2
section MQC
open HoneycombCodes PrettyGoodCriterion

/-- the column vector `(c, t s)ᵀ`. -/
def col2 (c t : ℝ) : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(c : ℂ)], ![(t : ℂ)]]

/-- the rank-one projector-like matrix `v vᴴ`. -/
noncomputable def P2 (c t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := col2 c t * (col2 c t)ᴴ

lemma P2_psd (c t : ℝ) : (P2 c t).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

lemma P2_eq (c t : ℝ) : P2 c t = !![((c ^ 2 : ℝ) : ℂ), ((c * t : ℝ) : ℂ); ((c * t : ℝ) : ℂ), ((t ^ 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P2, col2, Matrix.mul_apply, Matrix.conjTranspose_apply, sq] <;> ring

/-- sign of a bit. -/
def sg (b : Fin 2) : ℝ := if b = 0 then 1 else -1

/-- The mixed-qubit channel outputs `σ_b = (1-η) ψ_b ψ_bᴴ + η ψ_{b⊕1} ψ_{b⊕1}ᴴ`
with `ψ_b = (c, ±s)`. -/
noncomputable def mqc (c s η : ℝ) (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 - η : ℝ)) : ℂ) • P2 c (sg b * s) + ((η : ℝ) : ℂ) • P2 c (-(sg b * s))

lemma mqc_eq (c s η : ℝ) (b : Fin 2) : mqc c s η b =
    !![((c ^ 2 : ℝ) : ℂ), ((sg b * (1 - 2 * η) * c * s : ℝ) : ℂ);
      ((sg b * (1 - 2 * η) * c * s : ℝ) : ℂ), ((s ^ 2 : ℝ) : ℂ)] := by
  have hsg : sg b ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num
  unfold mqc
  rw [P2_eq, P2_eq]
  ext i j
  have hsgC : ((sg b : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hsg
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply] <;> push_cast
  · ring
  · ring
  · ring
  · linear_combination (s : ℂ) ^ 2 * hsgC

end MQC
section MQCprops
open HoneycombCodes PrettyGoodCriterion

lemma sg_sq (b : Fin 2) : sg b ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num

lemma mqc_density {c s η : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (b : Fin 2) :
    QAlgorithms.IsDensityMatrix (mqc c s η b) := by
  constructor
  · unfold mqc
    exact ((P2_psd _ _).smul (Complex.zero_le_real.mpr (by linarith))).add
      ((P2_psd _ _).smul (Complex.zero_le_real.mpr hη0))
  · rw [mqc_eq, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    rw [← Complex.ofReal_add, hcs, Complex.ofReal_one]

/-- `Z = diag(1, -1)`. -/
def Zm : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma mqc_sym (c s η : ℝ) : OutputSymmetric (mqc c s η) := by
  refine ⟨Zm, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Zm, Matrix.mul_apply, Matrix.star_apply]
  · rw [mqc_eq, mqc_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Zm, Matrix.mul_apply, Matrix.star_apply, sg] <;> ring
  · rw [mqc_eq, mqc_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Zm, Matrix.mul_apply, Matrix.star_apply, sg] <;> ring

lemma mqc_avg (c s η : ℝ) (p : Fin 2 → ℝ) (hp0 : p 0 = 1 / 2) (hp1 : p 1 = 1 / 2) :
    HolevoCQ.avgState (mqc c s η) p = diagonal (fun i => ((![c ^ 2, s ^ 2] i : ℝ) : ℂ)) := by
  unfold HolevoCQ.avgState
  rw [Fin.sum_univ_two, mqc_eq, mqc_eq, hp0, hp1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sg] <;> push_cast <;> ring

lemma invSqrt_avg {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    invSqrt (diagonal (fun i => ((![c ^ 2, s ^ 2] i : ℝ) : ℂ)))
      = diagonal (fun i => ((![c⁻¹, s⁻¹] i : ℝ) : ℂ)) := by
  unfold invSqrt
  rw [cfc_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [Real.sqrt_sq hc.le, Real.sqrt_sq hs.le]

end MQCprops
section MQCvalues
open HoneycombCodes PrettyGoodCriterion

lemma erase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
lemma erase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

lemma diag2 (a b : ℝ) : diagonal (fun i => ((![a, b] i : ℝ) : ℂ)) = !![(a : ℂ), 0; 0, (b : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma mqc_pe {c s η : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    pgmBitErrorUniform (mqc c s η) = (1 - (1 - 2 * η) ^ 2 * (2 * c * s)) / 2 := by
  unfold pgmBitErrorUniform pgmBitError pgmError pgm binPrior
  rw [mqc_avg c s η _ (by simp; norm_num) (by simp), invSqrt_avg hc hs, diag2]
  rw [Fin.sum_univ_two, erase0, erase1, Finset.sum_singleton, Finset.sum_singleton,
    mqc_eq, mqc_eq]
  have h0 : sg 0 = 1 := by simp [sg]
  have h1 : sg 1 = -1 := by simp [sg]
  rw [h0, h1]
  simp only [Matrix.mul_fin_two, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty,
    Matrix.trace_fin_two_of, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  field_simp
  ring_nf
  nlinarith [hcs]

lemma diag_psd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagonal (fun i => ((![a, b] i : ℝ) : ℂ))).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp [ha, hb]

lemma mqc_chi {c s η : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    holevoUniform (mqc c s η) = g (4 * (c ^ 2 * s ^ 2)) - g (4 * (c ^ 2 * s ^ 2 * (1 - (1 - 2 * η) ^ 2))) := by
  unfold holevoUniform HolevoCQ.holevoChi
  rw [mqc_avg c s η _ rfl rfl]
  have hd := diag_psd (c ^ 2) (s ^ 2) (sq_nonneg c) (sq_nonneg s)
  have hdtr : (diagonal (fun i => ((![c ^ 2, s ^ 2] i : ℝ) : ℂ))).trace = 1 := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Complex.ofReal_add, hcs, Complex.ofReal_one]
  rw [vnEntropy_fin_two hd hdtr, Fin.sum_univ_two]
  rw [vnEntropy_fin_two (mqc_density hcs hη0 hη1 0).1 (mqc_density hcs hη0 hη1 0).2,
    vnEntropy_fin_two (mqc_density hcs hη0 hη1 1).1 (mqc_density hcs hη0 hη1 1).2]
  rw [mqc_eq, mqc_eq, Matrix.det_fin_two_of, Matrix.det_fin_two_of, Matrix.det_fin_two]
  simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, mul_zero, sub_zero]
  have h0 : sg 0 = 1 := by simp [sg]
  have h1 : sg 1 = -1 := by simp [sg]
  rw [h0, h1]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  have e1 : 4 * (c ^ 2 * s ^ 2 - 1 * (1 - 2 * η) * c * s * (1 * (1 - 2 * η) * c * s))
      = 4 * (c ^ 2 * s ^ 2 * (1 - (1 - 2 * η) ^ 2)) := by ring
  have e2 : 4 * (c ^ 2 * s ^ 2 - -1 * (1 - 2 * η) * c * s * (-1 * (1 - 2 * η) * c * s))
      = 4 * (c ^ 2 * s ^ 2 * (1 - (1 - 2 * η) ^ 2)) := by ring
  rw [e1, e2]
  ring

end MQCvalues
section Analysis
open HoneycombCodes

lemma binEnt_incr {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    Real.binEntropy y - Real.binEntropy x ≤ (y - x) * (1 - Real.log x) := by
  unfold Real.binEntropy
  simp only [Real.log_inv]
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have hl1 : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hl2 : Real.log (1 - x) - Real.log (1 - y) ≤ (1 - x) / (1 - y) - 1 := by
    rw [← Real.log_div hx1.ne' hy1.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx1 hy1)
  have hl2' : (1 - y) * (Real.log (1 - x) - Real.log (1 - y)) ≤ y - x := by
    have e : (1 - y) * ((1 - x) / (1 - y) - 1) = y - x := by field_simp; ring
    calc (1 - y) * (Real.log (1 - x) - Real.log (1 - y)) ≤ (1 - y) * ((1 - x) / (1 - y) - 1) :=
          mul_le_mul_of_nonneg_left hl2 hy1.le
      _ = y - x := e
  have h1 : -(y * Real.log y) + x * Real.log x ≤ -((y - x) * Real.log x) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hx.le, mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hxy)]
  have h2 : -((1 - y) * Real.log (1 - y)) + (1 - x) * Real.log (1 - x) ≤ y - x := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) hl1]
  nlinarith

lemma Jmap_le_half {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : Jmap q ≤ 1 / 2 := by
  unfold Jmap
  have := Real.sqrt_nonneg (1 - q)
  linarith

lemma Jmap_pos {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) : 0 < Jmap q := by
  unfold Jmap
  have : Real.sqrt (1 - q) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  linarith

lemma Jmap_mono {q q' : ℝ} (h : q ≤ q') : Jmap q ≤ Jmap q' := by
  unfold Jmap
  have := Real.sqrt_le_sqrt (show 1 - q' ≤ 1 - q by linarith)
  linarith

/-- `J(q') - J(q) ≤ (q' - q) / (4 √(1 - q'))`. -/
lemma Jmap_incr {q q' : ℝ} (hq : q ≤ q') (hq' : q' < 1) :
    Jmap q' - Jmap q ≤ (q' - q) / (4 * Real.sqrt (1 - q')) := by
  unfold Jmap
  set α := Real.sqrt (1 - q)
  set β := Real.sqrt (1 - q')
  have hβ : 0 < β := Real.sqrt_pos.mpr (by linarith)
  have hαβ : β ≤ α := Real.sqrt_le_sqrt (by linarith)
  have hα2 : α ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hβ2 : β ^ 2 = 1 - q' := Real.sq_sqrt (by linarith)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hαβ hβ.le]

/-- Lower bound `g(w) ≥ (w/4) log(2/w) / log 2` for `0 < w ≤ 1`. -/
lemma g_lower {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    w / 4 * Real.log (2 / w) / Real.log 2 ≤ g w := by
  unfold g
  rw [H2_eq]
  set J := Jmap w with hJ
  have hJ0 : 0 < J := Jmap_pos hw0 hw1
  have hJh : J ≤ 1 / 2 := Jmap_le_half hw0.le hw1
  have hJlo : w / 4 ≤ J := by
    rw [hJ]; unfold Jmap
    have : Real.sqrt (1 - w) ≤ 1 - w / 2 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hJhi : J ≤ w / 2 := by
    rw [hJ]; unfold Jmap
    have : 1 - w ≤ Real.sqrt (1 - w) := by
      have h := Real.sqrt_le_sqrt (show (1 - w) ^ 2 ≤ 1 - w by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at h
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hlog2.le
  -- binEntropy J ≥ J * log (1/J) ≥ (w/4) log (2/w)
  have hbe : J * Real.log (1 / J) ≤ Real.binEntropy J := by
    unfold Real.binEntropy
    rw [one_div]
    have : 0 ≤ (1 - J) * Real.log (1 - J)⁻¹ := by
      apply mul_nonneg (by linarith)
      rw [Real.log_inv]
      have := Real.log_nonpos (by linarith : (0:ℝ) ≤ 1 - J) (by linarith)
      linarith
    linarith
  have hl1 : Real.log (2 / w) ≤ Real.log (1 / J) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hw0 hJ0]; linarith
  have hl0 : 0 ≤ Real.log (2 / w) := Real.log_nonneg (by rw [le_div_iff₀ hw0]; linarith)
  calc w / 4 * Real.log (2 / w) ≤ J * Real.log (2 / w) := mul_le_mul_of_nonneg_right hJlo hl0
    _ ≤ J * Real.log (1 / J) := mul_le_mul_of_nonneg_left hl1 hJ0.le
    _ ≤ Real.binEntropy J := hbe

/-- Upper bound on increments of `g` away from `1`. -/
lemma g_incr {q q' : ℝ} (hq0 : 0 < q) (hqq' : q ≤ q') (hq' : q' < 1) :
    g q' - g q ≤ (q' - q) / (4 * Real.sqrt (1 - q')) * (1 - Real.log (Jmap q)) / Real.log 2 := by
  unfold g
  rw [H2_eq, H2_eq, ← sub_div]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hlog2.le
  have hx : 0 < Jmap q := Jmap_pos hq0 (by linarith)
  have hxy : Jmap q ≤ Jmap q' := Jmap_mono hqq'
  have hy : Jmap q' < 1 := by linarith [Jmap_le_half (by linarith : (0:ℝ) ≤ q') hq'.le]
  have h1 := binEnt_incr hx hxy hy
  have h2 := Jmap_incr hqq' hq'
  have hfac : 0 ≤ 1 - Real.log (Jmap q) := by
    have := Real.log_nonpos hx.le (by linarith [Jmap_le_half hq0.le (by linarith : q ≤ 1)])
    linarith
  calc Real.binEntropy (Jmap q') - Real.binEntropy (Jmap q)
      ≤ (Jmap q' - Jmap q) * (1 - Real.log (Jmap q)) := h1
    _ ≤ (q' - q) / (4 * Real.sqrt (1 - q')) * (1 - Real.log (Jmap q)) :=
        mul_le_mul_of_nonneg_right h2 hfac

end Analysis
section Strict
open HoneycombCodes

lemma strict_gap (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ u, a < u ∧ u ≤ 1 ∧ g (u ^ 2) - g (u * (u - a)) < g (a ^ 2) := by
  set A := a ^ 2 with hA
  set B := ((1 + a) / 2) ^ 2 with hB
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 1 := by nlinarith
  have hB1 : B < 1 := by rw [hB]; nlinarith
  have hAB : A ≤ B := by rw [hA, hB]; nlinarith
  set x := Jmap A with hx
  have hx0 : 0 < x := Jmap_pos hA0 hA1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsB : 0 < Real.sqrt (1 - B) := Real.sqrt_pos.mpr (by linarith)
  have hfac : 0 ≤ 1 - Real.log x := by
    have := Real.log_nonpos hx0.le (by linarith [Jmap_le_half hA0.le hA1])
    linarith
  set C1 := 3 * (1 - Real.log x) / (4 * Real.sqrt (1 - B) * Real.log 2) with hC1
  have hC1nn : 0 ≤ C1 := by positivity
  set T := 4 * C1 / a + 1 with hT
  have hT0 : 0 < T := by positivity
  set ζ := min ((1 - a) / 2) ((2 : ℝ) ^ (-T)) with hζ
  have hζ0 : 0 < ζ := lt_min (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  have hζ1 : ζ ≤ (1 - a) / 2 := min_le_left _ _
  have hζ2 : ζ ≤ (2 : ℝ) ^ (-T) := min_le_right _ _
  refine ⟨a + ζ, by linarith, by linarith, ?_⟩
  set q' := (a + ζ) ^ 2 with hq'
  have hq'B : q' ≤ B := by rw [hq', hB]; nlinarith
  have hAq' : A ≤ q' := by rw [hq', hA]; nlinarith
  have hq'1 : q' < 1 := lt_of_le_of_lt hq'B hB1
  -- upper bound on the increment
  have hup : g q' - g A ≤ C1 * ζ := by
    have h := g_incr hA0 hAq' hq'1
    have hdiff : q' - A ≤ 3 * ζ := by rw [hq', hA]; nlinarith
    have hsq : Real.sqrt (1 - B) ≤ Real.sqrt (1 - q') := Real.sqrt_le_sqrt (by linarith)
    calc g q' - g A ≤ (q' - A) / (4 * Real.sqrt (1 - q')) * (1 - Real.log x) / Real.log 2 := h
      _ ≤ (3 * ζ) / (4 * Real.sqrt (1 - B)) * (1 - Real.log x) / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ hlog2.le
          apply mul_le_mul_of_nonneg_right _ hfac
          apply div_le_div₀ (by positivity) hdiff (by positivity)
          linarith
      _ = C1 * ζ := by rw [hC1]; field_simp
  -- lower bound
  set w := (a + ζ) * (a + ζ - a) with hw
  have hw' : w = (a + ζ) * ζ := by rw [hw]; ring
  have hw0 : 0 < w := by rw [hw']; positivity
  have hw1 : w ≤ 1 := by rw [hw']; nlinarith
  have hlow := g_lower hw0 hw1
  have hζinv : (2 : ℝ) ^ T ≤ 1 / ζ := by
    rw [le_div_iff₀ hζ0]
    calc (2 : ℝ) ^ T * ζ ≤ (2 : ℝ) ^ T * (2 : ℝ) ^ (-T) :=
          mul_le_mul_of_nonneg_left hζ2 (by positivity)
      _ = 1 := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hlogζ : T * Real.log 2 ≤ Real.log (1 / ζ) := by
    have := Real.log_le_log (by positivity) hζinv
    rwa [Real.log_rpow (by norm_num)] at this
  have h2w : 1 / ζ ≤ 2 / w := by
    rw [div_le_div_iff₀ hζ0 hw0, hw']; nlinarith
  have hlog2w : T * Real.log 2 ≤ Real.log (2 / w) :=
    le_trans hlogζ (Real.log_le_log (by positivity) h2w)
  have hlw : a * ζ / 4 * (T * Real.log 2) / Real.log 2 ≤ g w := by
    refine le_trans ?_ hlow
    apply div_le_div_of_nonneg_right _ hlog2.le
    have haw : a * ζ ≤ w := by rw [hw']; nlinarith
    have hl0 : 0 ≤ T * Real.log 2 := by positivity
    calc a * ζ / 4 * (T * Real.log 2) ≤ w / 4 * (T * Real.log 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hl0
      _ ≤ w / 4 * Real.log (2 / w) := mul_le_mul_of_nonneg_left hlog2w (by positivity)
  have hval : a * ζ / 4 * (T * Real.log 2) / Real.log 2 = C1 * ζ + a * ζ / 4 := by
    rw [hT]; field_simp
  rw [hval] at hlw
  have : 0 < a * ζ / 4 := by positivity
  rw [hw] at hlw
  linarith

end Strict

end S2

open S2 HoneycombCodes in
theorem solution (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    PrettyGoodCriterion.rateFunction δ ≤ HoneycombCodes.RMQC δ ∧
      HoneycombCodes.RMQC δ < HoneycombCodes.M1 δ := by
  set a := 1 - 2 * δ with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith
  set F : ℝ → ℝ := fun u => g (u ^ 2) - g (u * (u - (1 - 2 * δ))) with hF
  have hRMQC : RMQC δ = sInf (F '' Set.Icc (1 - 2 * δ) 1) := rfl
  have hFcont : Continuous F := by
    rw [hF]
    exact (g_continuous.comp (continuous_id.pow 2)).sub
      (g_continuous.comp (continuous_id.mul (continuous_id.sub continuous_const)))
  -- the bound from the pretty good criterion applied to the MQC
  have hbound : ∀ u, a < u → u ≤ 1 → PrettyGoodCriterion.rateFunction δ ≤ F u := by
    intro u hau hu1
    have hu0 : 0 < u := by linarith
    set r := Real.sqrt (1 - u ^ 2) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
    have hr1 : r < 1 := by
      rw [hr, Real.sqrt_lt' one_pos]; nlinarith
    set c := Real.sqrt ((1 + r) / 2) with hc
    set s := Real.sqrt ((1 - r) / 2) with hs
    have hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hc2 : c ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
    have hs2 : s ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
    have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc2, hs2]; ring
    have hcs2 : 2 * c * s = u := by
      have h1 : (c * s) ^ 2 = (u / 2) ^ 2 := by rw [mul_pow, hc2, hs2]; nlinarith
      have h2 : c * s = u / 2 := by
        have := (sq_eq_sq₀ (by positivity) (by positivity)).mp h1
        exact this
      linarith
    have h4 : 4 * (c ^ 2 * s ^ 2) = u ^ 2 := by
      have : c ^ 2 * s ^ 2 = (c * s) ^ 2 := by ring
      rw [this]; nlinarith
    set kstar := Real.sqrt (a / u) with hkstar
    have hks0 : 0 ≤ kstar := Real.sqrt_nonneg _
    have hks2 : kstar ^ 2 = a / u := Real.sq_sqrt (by positivity)
    have hks1 : kstar < 1 := by
      rw [hkstar, Real.sqrt_lt' one_pos, div_lt_iff₀ hu0]; linarith
    have key : ∀ k, kstar < k → k ≤ 1 →
        PrettyGoodCriterion.rateFunction δ ≤ g (u ^ 2) - g (u ^ 2 * (1 - k ^ 2)) := by
      intro k hk hk1
      set η := (1 - k) / 2 with hη
      have hk0 : 0 < k := lt_of_le_of_lt hks0 hk
      have hη0 : 0 ≤ η := by rw [hη]; linarith
      have hη1 : η ≤ 1 := by rw [hη]; linarith
      have hkη : 1 - 2 * η = k := by rw [hη]; ring
      have hk2 : a < k ^ 2 * u := by
        have : kstar ^ 2 < k ^ 2 := by nlinarith
        rw [hks2, div_lt_iff₀ hu0] at this
        linarith
      have hpe : PrettyGoodCriterion.pgmBitErrorUniform (mqc c s η) < δ := by
        rw [mqc_pe hc0 hs0 hcs, hkη, show 2 * c * s = u from hcs2]
        rw [ha] at hk2
        linarith
      have h := (PrettyGoodCriterion.theorem_1_pretty_good_criterion (mqc c s η)
        (mqc_density hcs hη0 hη1) (mqc_sym c s η) δ hδ0 hδ1 hpe).2
      rw [mqc_chi hcs hη0 hη1, hkη] at h
      have e1 : 4 * (c ^ 2 * s ^ 2 * (1 - k ^ 2)) = u ^ 2 * (1 - k ^ 2) := by
        rw [← h4]; ring
      rw [h4, e1] at h
      exact h
    have hlim : Filter.Tendsto (fun k : ℝ => g (u ^ 2) - g (u ^ 2 * (1 - k ^ 2)))
        (nhdsWithin kstar (Set.Ioi kstar)) (nhds (F u)) := by
      have hcont : Continuous (fun k : ℝ => g (u ^ 2) - g (u ^ 2 * (1 - k ^ 2))) :=
        continuous_const.sub (g_continuous.comp
          (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))))
      have hval : g (u ^ 2) - g (u ^ 2 * (1 - kstar ^ 2)) = F u := by
        rw [hF]
        simp only
        rw [hks2]
        congr 2
        field_simp
        ring
      rw [← hval]
      exact (hcont.tendsto kstar).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hks1)
      (fun k hk => key k hk.1 hk.2.le))
  have hbound' : ∀ u ∈ Set.Icc (1 - 2 * δ) 1, PrettyGoodCriterion.rateFunction δ ≤ F u := by
    rintro u ⟨hau, hu1⟩
    rcases hau.lt_or_eq with h | h
    · exact hbound u h hu1
    · rw [← h]
      have hlim := (hFcont.tendsto a).mono_left (nhdsWithin_le_nhds (s := Set.Ioi a))
      exact ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT ha1)
        (fun v hv => hbound v hv.1 hv.2.le))
  have hne : (F '' Set.Icc (1 - 2 * δ) 1).Nonempty :=
    ⟨F 1, 1, ⟨by linarith, le_refl 1⟩, rfl⟩
  constructor
  · rw [hRMQC]
    apply le_csInf hne
    rintro y ⟨u, hu, rfl⟩
    exact hbound' u hu
  · obtain ⟨u, hau, hu1, hlt⟩ := strict_gap a ha0 ha1
    have hBdd : BddBelow (F '' Set.Icc (1 - 2 * δ) 1) := by
      refine ⟨-1, ?_⟩
      rintro y ⟨v, ⟨hv0, hv1⟩, rfl⟩
      have hv0' : 0 ≤ v := by linarith
      have h1 : 0 ≤ g (v ^ 2) := g_nonneg (by positivity) (by nlinarith)
      have h2 := g_le_one (v * (v - (1 - 2 * δ)))
      simp only [hF]
      linarith
    have hM1 : M1 δ = g (a ^ 2) := by
      unfold M1 g Jmap
      congr 1
      have e : 1 - a ^ 2 = 4 * (δ * (1 - δ)) := by rw [ha]; ring
      rw [e, show (4 : ℝ) * (δ * (1 - δ)) = 2 ^ 2 * (δ * (1 - δ)) by norm_num,
        Real.sqrt_mul (show (0:ℝ) ≤ 2 ^ 2 by norm_num) (δ * (1 - δ)),
        Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)]
      ring
    calc RMQC δ ≤ F u := by
          rw [hRMQC]; exact csInf_le hBdd ⟨u, ⟨hau.le, hu1⟩, rfl⟩
      _ < g (a ^ 2) := by simp only [hF]; rw [← ha]; exact hlt
      _ = M1 δ := hM1.symm
