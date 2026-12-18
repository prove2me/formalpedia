-- Prove2me | solution 1 for PrettyGoodCriterion.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:25:10.984836+00:00
-- url     : https://prove2.me/submissions/a612a2bc-92dd-4b71-ab38-08906b51cf3d

import Mathlib
import Definitions.hex_9d.hex_de.Def_PrettyGoodCriterion_rateFunction
import Definitions.hex_95.hex_47.Def_HoneycombCodes_RMQC
import Definitions.hex_65.hex_a6.Def_HoneycombCodes_M2
import Definitions.hex_14.hex_b5.Def_HoneycombCodes_R2MQC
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

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section CFCmore
variable {n : Type} [Fintype n] [DecidableEq n]

lemma cfc_mul_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun t => f t * g t) A := by
  rw [hA.cfc_eq, hA.cfc_eq, hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  simp

lemma cfc_id_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) : cfc (fun t : ℝ => t) A = A :=
  cfc_id' ℝ A (hA : IsSelfAdjoint A)

lemma cfc_congr_psd {A : Matrix n n ℂ} (hA : A.PosSemidef) {f g : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → f t = g t) : cfc f A = cfc g A := by
  rw [hA.1.cfc_eq, hA.1.cfc_eq]
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  funext i
  simp [h _ (hA.eigenvalues_nonneg i)]

lemma cfc_herm (A : Matrix n n ℂ) (f : ℝ → ℝ) : (cfc f A).IsHermitian :=
  (cfc_predicate f A : IsSelfAdjoint (cfc f A))

lemma sqrt_mul_sqrt_psd {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    cfc Real.sqrt S * cfc Real.sqrt S = S := by
  rw [cfc_mul_cfc hS.1, cfc_congr_psd hS (g := fun t => t) (fun t ht => Real.mul_self_sqrt ht),
    cfc_id_eq hS.1]

lemma cfc_unitary_conj {U : Matrix n n ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (U * A * Uᴴ) = U * cfc f A * Uᴴ := by
  have hmem : U ∈ unitary (Matrix n n ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]; exact ⟨hU1, hU2⟩
  set u : unitary (Matrix n n ℂ) := ⟨U, hmem⟩
  have hφ : ∀ X, Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u X = U * X * Uᴴ := by
    intro X; rw [Unitary.conjStarAlgAut_apply]; rfl
  have hcont : Continuous (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) := by
    have : (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u : Matrix n n ℂ → Matrix n n ℂ)
        = fun X => U * X * Uᴴ := funext hφ
    rw [this]
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hsa : IsSelfAdjoint (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u A) := by
    rw [hφ]
    show (U * A * Uᴴ)ᴴ = U * A * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]
  have h := StarAlgHomClass.map_cfc (S := ℂ) (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) f A
    ((Matrix.finite_real_spectrum (A := A)).continuousOn f) hcont (hA : IsSelfAdjoint A) hsa
  rw [hφ, hφ] at h
  exact h.symm

lemma diag_herm (d : n → ℝ) : (diagonal (fun i => ((d i : ℝ) : ℂ))).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp [Pi.star_apply])

lemma cfc_unitary_diag {V : Matrix n n ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1) (d : n → ℝ)
    (f : ℝ → ℝ) :
    cfc f (V * diagonal (fun i => ((d i : ℝ) : ℂ)) * Vᴴ)
      = V * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * Vᴴ := by
  rw [cfc_unitary_conj hV1 hV2 (diag_herm d), cfc_diagonal]

lemma cfc_eq_on_eigs {A : Matrix n n ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) : cfc f A = cfc g A := by
  rw [cfc_decomp hA, cfc_decomp hA]
  simp only [h]

lemma cfc_affine {A : Matrix n n ℂ} (hA : A.IsHermitian) (β γ : ℝ) :
    cfc (fun t => β - γ * t) A = (β : ℂ) • (1 : Matrix n n ℂ) - (γ : ℂ) • A := by
  rw [cfc_decomp hA]
  conv_rhs => rw [herm_decomp hA]
  set W := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have h2 : W * Wᴴ = 1 := eigU_mul_conj hA
  have : diagonal (fun i => (((β - γ * hA.eigenvalues i) : ℝ) : ℂ))
      = (β : ℂ) • (1 : Matrix n n ℂ) - (γ : ℂ) • diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.one_apply_ne hij]
  rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_one, h2]

end CFCmore

section Block
variable {n : Type} [Fintype n] [DecidableEq n]

lemma blockDiag_unit {W : Fin 2 → Matrix n n ℂ} (hW : ∀ o, (W o)ᴴ * W o = 1) :
    (blockDiagonal W)ᴴ * blockDiagonal W = 1 := by
  rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  simp only [hW]
  exact Matrix.blockDiagonal_one

lemma blockDiag_unit' {W : Fin 2 → Matrix n n ℂ} (hW : ∀ o, W o * (W o)ᴴ = 1) :
    blockDiagonal W * (blockDiagonal W)ᴴ = 1 := by
  rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  simp only [hW]
  exact Matrix.blockDiagonal_one

lemma cfc_blockDiagonal (B : Fin 2 → Matrix n n ℂ) (hB : ∀ o, (B o).IsHermitian) (f : ℝ → ℝ) :
    cfc f (blockDiagonal B) = blockDiagonal (fun o => cfc f (B o)) := by
  set W : Fin 2 → Matrix n n ℂ := fun o => ((hB o).eigenvectorUnitary : Matrix n n ℂ)
  have hW1 : ∀ o, (W o)ᴴ * W o = 1 := fun o => eigU_conj_mul (hB o)
  have hW2 : ∀ o, W o * (W o)ᴴ = 1 := fun o => eigU_mul_conj (hB o)
  have hdec : blockDiagonal B = blockDiagonal W *
      diagonal (fun p : n × Fin 2 => (((hB p.2).eigenvalues p.1 : ℝ) : ℂ)) * (blockDiagonal W)ᴴ := by
    rw [Matrix.blockDiagonal_conjTranspose,
      ← Matrix.blockDiagonal_diagonal (fun o i => (((hB o).eigenvalues i : ℝ) : ℂ)),
      ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1
    funext o
    exact herm_decomp (hB o)
  rw [hdec, cfc_unitary_diag (blockDiag_unit hW1) (blockDiag_unit' hW2)
    (fun p : n × Fin 2 => (hB p.2).eigenvalues p.1) f]
  rw [Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_diagonal (fun o i => (((f ((hB o).eigenvalues i)) : ℝ) : ℂ)),
    ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  congr 1
  funext o
  exact (cfc_decomp (hB o) f).symm

lemma vnEntropy_blockDiag (B : Fin 2 → Matrix n n ℂ) (hB : ∀ o, (B o).IsHermitian) :
    QAlgorithms.vnEntropy (blockDiagonal B) = ∑ o, QAlgorithms.vnEntropy (B o) := by
  unfold QAlgorithms.vnEntropy
  rw [cfc_blockDiagonal B hB, Matrix.trace_blockDiagonal, Complex.re_sum, ← Finset.sum_neg_distrib]

lemma vnEntropy_smul {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {c : ℝ} (hc : 0 < c) :
    QAlgorithms.vnEntropy ((c : ℂ) • ρ) = c * QAlgorithms.vnEntropy ρ - c * Real.logb 2 c := by
  set W := (hρ.1.eigenvectorUnitary : Matrix n n ℂ)
  have h1 : Wᴴ * W = 1 := eigU_conj_mul hρ.1
  have h2 : W * Wᴴ = 1 := eigU_mul_conj hρ.1
  set lam := hρ.1.eigenvalues
  have hdec : (c : ℂ) • ρ = W * diagonal (fun i => ((c * lam i : ℝ) : ℂ)) * Wᴴ := by
    conv_lhs => rw [herm_decomp hρ.1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 3
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  have hsum : ∑ i, lam i = 1 := by
    have h := hρ.1.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h' := congrArg Complex.re h
    simp at h'
    exact h'.symm
  unfold QAlgorithms.vnEntropy
  rw [hdec, cfc_unitary_diag h1 h2, Matrix.trace_mul_cycle, h1, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  rw [cfc_decomp hρ.1, Matrix.trace_mul_cycle, h1, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  simp only [Complex.ofReal_re]
  have key : ∀ i, c * lam i * Real.logb 2 (c * lam i)
      = c * (lam i * Real.logb 2 (lam i)) + c * Real.logb 2 c * lam i := by
    intro i
    by_cases hl : lam i = 0
    · rw [hl]; simp
    · rw [Real.logb_mul hc.ne' hl]; ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  ring

lemma invSqrt_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) :
    invSqrt ((c : ℂ) • A) = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • invSqrt A := by
  set W := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have h1 : Wᴴ * W = 1 := eigU_conj_mul hA
  have h2 : W * Wᴴ = 1 := eigU_mul_conj hA
  have hdec : (c : ℂ) • A = W * diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ)) * Wᴴ := by
    conv_lhs => rw [herm_decomp hA]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 3
    funext i
    simp
  unfold invSqrt
  rw [hdec, cfc_unitary_diag h1 h2, cfc_decomp hA, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.diagonal_smul]
  congr 3
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Real.sqrt_mul hc.le, mul_inv]
  push_cast
  ring

end Block

end S3

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section InvSqrt2
/-- the symmetric real 2×2 matrix `[[c², j c s], [j c s, s²]]` (equal to `mqc c s ((1-j)/2) 0`). -/
lemma mqc_j_eq (c s j : ℝ) : mqc c s ((1 - j) / 2) 0 =
    !![((c ^ 2 : ℝ) : ℂ), ((j * c * s : ℝ) : ℂ); ((j * c * s : ℝ) : ℂ), ((s ^ 2 : ℝ) : ℂ)] := by
  rw [mqc_eq]
  have : sg 0 = 1 := by simp [sg]
  rw [this]
  ext i k
  fin_cases i <;> fin_cases k <;> simp <;> left <;> left <;> ring

lemma invSqrt_2x2 {c s j : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (hj : |j| < 1) :
    let m := c ^ 2 * s ^ 2 * (1 - j ^ 2)
    let γ := Real.sqrt (1 + 2 * Real.sqrt m) * Real.sqrt m
    invSqrt (mqc c s ((1 - j) / 2) 0)
      = (((1 + Real.sqrt m) / γ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        - ((1 / γ : ℝ) : ℂ) • mqc c s ((1 - j) / 2) 0 := by
  intro m γ
  have hj2 : j ^ 2 < 1 := by
    have := sq_abs j; nlinarith [abs_nonneg j]
  have hm : 0 < m := by
    show 0 < c ^ 2 * s ^ 2 * (1 - j ^ 2)
    have : 0 < 1 - j ^ 2 := by linarith
    positivity
  have hη0 : 0 ≤ (1 - j) / 2 := by
    have := neg_abs_le j; linarith [abs_lt.mp hj]
  have hη1 : (1 - j) / 2 ≤ 1 := by linarith [abs_lt.mp hj]
  set M := mqc c s ((1 - j) / 2) 0 with hMdef
  have hden := mqc_density hcs hη0 hη1 0
  have hM := hden.1
  set e := hM.1.eigenvalues with he
  have hsum : e 0 + e 1 = 1 := by
    have h := hM.1.trace_eq_sum_eigenvalues
    rw [hden.2, Fin.sum_univ_two] at h
    have h' := congrArg Complex.re h
    simp at h'
    rw [he]; linarith
  have hdetM : M.det.re = m := by
    rw [hMdef, mqc_j_eq, Matrix.det_fin_two_of]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    ring
  have hprod : e 0 * e 1 = m := by
    have h := hM.1.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_two] at h
    rw [← hdetM, h]
    simp [← Complex.ofReal_mul]
    rfl
  have he0 : ∀ i, 0 ≤ e i := fun i => hM.eigenvalues_nonneg i
  have hpt : ∀ i, e i * (1 - e i) = m := by
    intro i
    fin_cases i
    · show e 0 * (1 - e 0) = m
      rw [show 1 - e 0 = e 1 by linarith]; exact hprod
    · show e 1 * (1 - e 1) = m
      rw [show 1 - e 1 = e 0 by linarith, mul_comm]; exact hprod
  have hγ : 0 < γ := by
    show 0 < Real.sqrt (1 + 2 * Real.sqrt m) * Real.sqrt m
    have h1 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    have h2 : 0 < Real.sqrt (1 + 2 * Real.sqrt m) := Real.sqrt_pos.mpr (by linarith)
    positivity
  unfold invSqrt
  rw [show (((1 + Real.sqrt m) / γ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((1 / γ : ℝ) : ℂ) • M
      = cfc (fun t => (1 + Real.sqrt m) / γ - (1 / γ) * t) M from (cfc_affine hM.1 _ _).symm]
  apply cfc_eq_on_eigs hM.1
  intro i
  set t := e i with ht
  have hti : t * (1 - t) = m := hpt i
  have ht0 : 0 < t := by
    rcases (he0 i).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : t = 0 := by rw [ht, ← h]
      rw [h0] at hti
      simp at hti
      linarith
  have ht1 : 0 < 1 - t := by
    by_contra hc
    push Not at hc
    have : t * (1 - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le hc
    linarith
  set x := Real.sqrt t with hx
  set y := Real.sqrt (1 - t) with hy
  have hx0 : 0 < x := Real.sqrt_pos.mpr ht0
  have hy0 : 0 < y := Real.sqrt_pos.mpr ht1
  have hx2 : x ^ 2 = t := Real.sq_sqrt ht0.le
  have hy2 : y ^ 2 = 1 - t := Real.sq_sqrt ht1.le
  have hxy : Real.sqrt m = x * y := by
    rw [← hti, Real.sqrt_mul ht0.le]
  have hτ : Real.sqrt (1 + 2 * Real.sqrt m) = x + y := by
    rw [hxy]
    have : 1 + 2 * (x * y) = (x + y) ^ 2 := by nlinarith
    rw [this, Real.sqrt_sq (by positivity)]
  show (Real.sqrt t)⁻¹ = (1 + Real.sqrt m) / γ - 1 / γ * t
  have hγ' : γ = (x + y) * (x * y) := by
    show Real.sqrt (1 + 2 * Real.sqrt m) * Real.sqrt m = (x + y) * (x * y)
    rw [hτ, hxy]
  rw [hγ', hxy, ← hx]
  field_simp
  nlinarith

end InvSqrt2

end S3

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section TwoMQC

/-- blocks of the 2MQC outputs. -/
noncomputable def blk (c s η α : ℝ) : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(((1 - α) : ℝ) : ℂ) • mqc c s η 0, ((α : ℝ) : ℂ) • mqc c s η 1],
    ![((α : ℝ) : ℂ) • mqc c s η 1, (((1 - α) : ℝ) : ℂ) • mqc c s η 0]]

/-- the 2MQC outputs `σ₀ = (1-α)τ₀ ⊕ ατ₁`, `σ₁ = ατ₁ ⊕ (1-α)τ₀`. -/
noncomputable def tmq (c s η α : ℝ) (b : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  blockDiagonal (blk c s η α b)

lemma blockDiag_psd {B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hB : ∀ o, (B o).PosSemidef) :
    (blockDiagonal B).PosSemidef := by
  set R : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun o => cfc Real.sqrt (B o)
  have hR : ∀ o, (R o)ᴴ * R o = B o := by
    intro o
    have h1 : (R o).IsHermitian := cfc_herm (B o) _
    rw [h1.eq]
    exact sqrt_mul_sqrt_psd (hB o)
  have : blockDiagonal B = (blockDiagonal R)ᴴ * blockDiagonal R := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    congr 1; funext o; exact (hR o).symm
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma blk_psd {c s η α : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (b o : Fin 2) : (blk c s η α b o).PosSemidef := by
  have h0 := (mqc_density hcs hη0 hη1 0).1
  have h1 := (mqc_density hcs hη0 hη1 1).1
  have ha : (0 : ℂ) ≤ ((α : ℝ) : ℂ) := Complex.zero_le_real.mpr hα0
  have ha' : (0 : ℂ) ≤ (((1 - α) : ℝ) : ℂ) := Complex.zero_le_real.mpr (by linarith)
  fin_cases b <;> fin_cases o
  · exact h0.smul ha'
  · exact h1.smul ha
  · exact h1.smul ha
  · exact h0.smul ha'

lemma tmq_density {c s η α : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (b : Fin 2) : QAlgorithms.IsDensityMatrix (tmq c s η α b) := by
  refine ⟨blockDiag_psd (blk_psd hcs hη0 hη1 hα0 hα1 b), ?_⟩
  have t0 := (mqc_density hcs hη0 hη1 0).2
  have t1 := (mqc_density hcs hη0 hη1 1).2
  unfold tmq
  rw [Matrix.trace_blockDiagonal, Fin.sum_univ_two]
  fin_cases b <;> simp [blk, Matrix.trace_smul, t0, t1]

/-- the block swap. -/
def Usw : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 ≠ q.2 then 1 else 0

lemma Usw_unit : Usw ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨i, o⟩ ⟨j, o'⟩
  fin_cases i <;> fin_cases o <;> fin_cases j <;> fin_cases o' <;>
    simp [Usw, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.star_apply,
      Matrix.one_apply]

lemma Usw_conj (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Usw * blockDiagonal ![X, Y] * star Usw = blockDiagonal ![Y, X] := by
  ext ⟨i, o⟩ ⟨j, o'⟩
  fin_cases i <;> fin_cases o <;> fin_cases j <;> fin_cases o' <;>
    simp [Usw, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.star_apply,
      Matrix.blockDiagonal_apply]

lemma tmq_sym (c s η α : ℝ) : OutputSymmetric (tmq c s η α) := by
  refine ⟨Usw, Usw_unit, ?_, ?_⟩
  · exact Usw_conj _ _
  · exact Usw_conj _ _

/-- the average of the two MQC states with weights `1-α, α`. -/
noncomputable def tbar (c s η α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 - α) : ℝ) : ℂ) • mqc c s η 0 + ((α : ℝ) : ℂ) • mqc c s η 1

lemma tbar_eq (c s η α : ℝ) : tbar c s η α = mqc c s ((1 - (1 - 2 * α) * (1 - 2 * η)) / 2) 0 := by
  unfold tbar
  rw [mqc_eq, mqc_eq, mqc_eq]
  have h0 : sg 0 = 1 := by simp [sg]
  have h1 : sg 1 = -1 := by simp [sg]
  rw [h0, h1]
  ext i k
  fin_cases i <;> fin_cases k <;> simp <;> push_cast <;> ring

lemma tmq_avg (c s η α : ℝ) (p : Fin 2 → ℝ) (hp0 : p 0 = 1 / 2) (hp1 : p 1 = 1 / 2) :
    HolevoCQ.avgState (tmq c s η α) p
      = blockDiagonal (fun _ : Fin 2 => (((1 / 2 : ℝ)) : ℂ) • tbar c s η α) := by
  unfold HolevoCQ.avgState tmq
  rw [Fin.sum_univ_two, hp0, hp1, ← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_smul,
    ← Matrix.blockDiagonal_add]
  congr 1
  funext o
  unfold blk tbar
  fin_cases o <;> simp <;> module

end TwoMQC

end S3

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section TwoMQCvalues

lemma invSqrt_avg2 {c s η α : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    invSqrt (blockDiagonal (fun _ : Fin 2 => (((1 / 2 : ℝ)) : ℂ) • tbar c s η α))
      = blockDiagonal (fun _ : Fin 2 => (((Real.sqrt (1 / 2))⁻¹ : ℝ) : ℂ) • invSqrt (tbar c s η α)) := by
  have hTp : (tbar c s η α).PosSemidef := by
    unfold tbar
    have h0 := (mqc_density hcs hη0 hη1 0).1
    have h1 := (mqc_density hcs hη0 hη1 1).1
    exact (h0.smul (Complex.zero_le_real.mpr (by linarith))).add
      (h1.smul (Complex.zero_le_real.mpr hα0))
  have hT : (tbar c s η α).IsHermitian := hTp.1
  have hT2 : ((((1 / 2 : ℝ)) : ℂ) • tbar c s η α).IsHermitian :=
    (hTp.smul (Complex.zero_le_real.mpr (by norm_num))).1
  unfold invSqrt
  rw [cfc_blockDiagonal _ (fun _ => hT2)]
  congr 1
  funext o
  have := invSqrt_smul hT (show (0 : ℝ) < 1 / 2 by norm_num)
  unfold invSqrt at this
  exact this

lemma trace_cyc4 (X T Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (Y * T * X * T).trace = (X * T * Y * T).trace := by
  rw [show Y * T * X * T = (Y * T) * (X * T) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
    show (X * T) * (Y * T) = X * T * Y * T by simp only [Matrix.mul_assoc]]

lemma tmq_pe_aux {c s η α : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    pgmBitErrorUniform (tmq c s η α) = 2 * α * (1 - α) *
      (mqc c s η 0 * invSqrt (tbar c s η α) * mqc c s η 1 * invSqrt (tbar c s η α)).trace.re := by
  unfold pgmBitErrorUniform pgmBitError pgmError pgm binPrior
  rw [tmq_avg c s η α _ (by simp; norm_num) (by simp), invSqrt_avg2 hcs hη0 hη1 hα0 hα1]
  rw [Fin.sum_univ_two, erase0, erase1, Finset.sum_singleton, Finset.sum_singleton]
  set T := invSqrt (tbar c s η α)
  set r : ℝ := (Real.sqrt (1 / 2))⁻¹ with hr
  have hr2 : r ^ 2 = 2 := by
    rw [hr, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold tmq
  simp only [Matrix.mul_smul, Matrix.trace_smul, ← Matrix.blockDiagonal_mul,
    Matrix.trace_blockDiagonal, Fin.sum_univ_two]
  simp only [blk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have e0 : (mqc c s η 0 * (T * mqc c s η 1 * T)).trace = (mqc c s η 0 * T * mqc c s η 1 * T).trace := by
    simp only [Matrix.mul_assoc]
  have e1 : (mqc c s η 1 * (T * mqc c s η 0 * T)).trace = (mqc c s η 0 * T * mqc c s η 1 * T).trace := by
    rw [← trace_cyc4 (mqc c s η 0) T (mqc c s η 1)]; simp only [Matrix.mul_assoc]
  rw [e0, e1]
  set X := (mqc c s η 0 * T * mqc c s η 1 * T).trace
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_zero, add_zero, Complex.mul_im, Complex.add_im, zero_add]
  have hrr : r * r = 2 := by nlinarith [hr2]
  linear_combination (α * (1 - α) * X.re) * hrr

end TwoMQCvalues

end S3

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section TwoMQCformulas

lemma mqc0_eq (c s η : ℝ) : mqc c s η 0 =
    !![((c ^ 2 : ℝ) : ℂ), (((1 - 2 * η) * c * s : ℝ) : ℂ); (((1 - 2 * η) * c * s : ℝ) : ℂ), ((s ^ 2 : ℝ) : ℂ)] := by
  rw [mqc_eq]; ext i k; fin_cases i <;> fin_cases k <;> simp [sg]

lemma mqc1_eq (c s η : ℝ) : mqc c s η 1 =
    !![((c ^ 2 : ℝ) : ℂ), ((-((1 - 2 * η) * c * s) : ℝ) : ℂ); ((-((1 - 2 * η) * c * s) : ℝ) : ℂ), ((s ^ 2 : ℝ) : ℂ)] := by
  rw [mqc_eq]; ext i k; fin_cases i <;> fin_cases k <;> simp [sg] <;> ring

lemma N_eq (c s j β : ℝ) : (β : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - mqc c s ((1 - j) / 2) 0
    = !![((β - c ^ 2 : ℝ) : ℂ), ((-(j * c * s)) : ℝ); ((-(j * c * s)) : ℝ), ((β - s ^ 2 : ℝ) : ℂ)] := by
  rw [mqc_j_eq]; ext i k; fin_cases i <;> fin_cases k <;> simp

/-- the explicit trace polynomial. -/
def Tr0 (c s k j be : ℝ) : ℝ :=
  be^2*c^4 - 2*be^2*c^2*k^2*s^2 + be^2*s^4 - 2*be*c^6 + 2*be*c^4*k^2*s^2 + 2*be*c^2*k^2*s^4
    - 2*be*s^6 + c^8 - 2*c^4*j^2*k^2*s^4 + 2*c^4*j^2*s^4 - 2*c^4*k^2*s^4 + s^8

lemma trace_formula (c s η j β γ : ℝ) :
    (mqc c s η 0 * (((1 / γ : ℝ) : ℂ) • ((β : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - mqc c s ((1 - j) / 2) 0))
      * mqc c s η 1 * (((1 / γ : ℝ) : ℂ) • ((β : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        - mqc c s ((1 - j) / 2) 0))).trace.re
      = (1 / γ) ^ 2 * Tr0 c s (1 - 2 * η) j β := by
  rw [N_eq, mqc0_eq, mqc1_eq]
  simp only [Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul, Matrix.mul_fin_two,
    Matrix.trace_fin_two_of, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  unfold Tr0
  ring

lemma smul_aux (x y : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((x / y : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((1 / y : ℝ) : ℂ) • M
      = ((1 / y : ℝ) : ℂ) • ((x : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M) := by
  rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
  congr 3
  ring

lemma invSqrt_tbar {c s η α : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hj : |(1 - 2 * α) * (1 - 2 * η)| < 1) :
    let j := (1 - 2 * α) * (1 - 2 * η)
    let m := c ^ 2 * s ^ 2 * (1 - j ^ 2)
    let γ := Real.sqrt (1 + 2 * Real.sqrt m) * Real.sqrt m
    invSqrt (tbar c s η α) = (((1 / γ : ℝ)) : ℂ) • (((1 + Real.sqrt m : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      - mqc c s ((1 - j) / 2) 0) := by
  intro j m γ
  rw [tbar_eq, invSqrt_2x2 hc hs hcs hj, smul_aux]

lemma tmq_pe {c s η α : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hj : |(1 - 2 * α) * (1 - 2 * η)| < 1) :
    let j := (1 - 2 * α) * (1 - 2 * η)
    let m := c ^ 2 * s ^ 2 * (1 - j ^ 2)
    let γ := Real.sqrt (1 + 2 * Real.sqrt m) * Real.sqrt m
    pgmBitErrorUniform (tmq c s η α)
      = 2 * α * (1 - α) * ((1 / γ) ^ 2 * Tr0 c s (1 - 2 * η) j (1 + Real.sqrt m)) := by
  intro j m γ
  rw [tmq_pe_aux hcs hη0 hη1 hα0 hα1, invSqrt_tbar hc hs hcs hj]
  rw [trace_formula]

lemma vnEntropy_mqc {c s η : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (b : Fin 2) :
    QAlgorithms.vnEntropy (mqc c s η b) = g (4 * (c ^ 2 * s ^ 2 * (1 - (1 - 2 * η) ^ 2))) := by
  rw [vnEntropy_fin_two (mqc_density hcs hη0 hη1 b).1 (mqc_density hcs hη0 hη1 b).2, mqc_eq,
    Matrix.det_fin_two_of]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  have := sg_sq b
  congr 1
  linear_combination (-4 * (1 - 2 * η) ^ 2 * c ^ 2 * s ^ 2) * this

lemma tmq_chi {c s η α : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hα0 : 0 < α)
    (hα1 : α < 1) :
    holevoUniform (tmq c s η α) = 1 + g (4 * (c ^ 2 * s ^ 2 * (1 - ((1 - 2 * α) * (1 - 2 * η)) ^ 2)))
      - H2 α - g (4 * (c ^ 2 * s ^ 2 * (1 - (1 - 2 * η) ^ 2))) := by
  have hjη0 : 0 ≤ (1 - (1 - 2 * α) * (1 - 2 * η)) / 2 := by nlinarith
  have hjη1 : (1 - (1 - 2 * α) * (1 - 2 * η)) / 2 ≤ 1 := by nlinarith
  have hTd := mqc_density hcs hjη0 hjη1 0
  have hTd' : QAlgorithms.IsDensityMatrix (tbar c s η α) := by rw [tbar_eq]; exact hTd
  have h0 := mqc_density hcs hη0 hη1 0
  have h1 := mqc_density hcs hη0 hη1 1
  unfold holevoUniform HolevoCQ.holevoChi
  rw [tmq_avg c s η α _ rfl rfl, Fin.sum_univ_two]
  have hherm : ∀ o : Fin 2, ((((1 / 2 : ℝ)) : ℂ) • tbar c s η α).IsHermitian := fun _ =>
    (hTd'.1.smul (Complex.zero_le_real.mpr (by norm_num))).1
  rw [vnEntropy_blockDiag _ hherm, Fin.sum_univ_two, vnEntropy_smul hTd'.1 hTd'.2 (by norm_num)]
  unfold tmq
  have hb : ∀ b o, (blk c s η α b o).IsHermitian := fun b o =>
    (blk_psd hcs hη0 hη1 hα0.le hα1.le b o).1
  rw [vnEntropy_blockDiag _ (hb 0), vnEntropy_blockDiag _ (hb 1), Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [blk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [vnEntropy_smul h0.1 h0.2 (by linarith), vnEntropy_smul h1.1 h1.2 hα0]
  rw [vnEntropy_mqc hcs hη0 hη1 0, vnEntropy_mqc hcs hη0 hη1 1, tbar_eq,
    vnEntropy_mqc hcs hjη0 hjη1 0]
  have e : 1 - 2 * ((1 - (1 - 2 * α) * (1 - 2 * η)) / 2) = (1 - 2 * α) * (1 - 2 * η) := by ring
  rw [e]
  have hl : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  rw [hl]
  unfold H2
  ring

end TwoMQCformulas

end S3

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section Coords

lemma key_identity (c s k sA S : ℝ) (h1 : c ^ 2 + s ^ 2 = 1)
    (h2 : S ^ 2 = c ^ 2 * s ^ 2 * (1 - sA ^ 2 * k ^ 2)) :
    4 * (1 - sA ^ 2) * Tr0 c s k (sA * k) (1 + S)
      = (1 - sA ^ 2) * ((2 * S) ^ 2 * (1 - 4 * (c ^ 2 * s ^ 2 * (1 - k ^ 2)))
          + 4 * (c ^ 2 * s ^ 2 * (1 - k ^ 2)) * (2 * S + 4 * (c ^ 2 * s ^ 2 * (1 - k ^ 2))))
        - ((2 * S) ^ 2 - 4 * (c ^ 2 * s ^ 2 * (1 - k ^ 2))) ^ 2 := by
  unfold Tr0
  linear_combination (16*S^2 - 4*c^4*sA^2 + 4*c^4 + 8*c^2*k^2*s^2*sA^2 + 8*c^2*k^2*s^2
    - 16*c^2*s^2*sA^2 - 4*s^4*sA^2 + 4*s^4 + 4*sA^2 - 4) * h2
    + (8*S*c^4*sA^2 - 8*S*c^4 - 8*S*c^2*k^2*s^2*sA^2 + 8*S*c^2*k^2*s^2 - 8*S*c^2*s^2*sA^2
      + 8*S*c^2*s^2 + 8*S*s^4*sA^2 - 8*S*s^4 - 4*c^6*sA^2 + 4*c^6 + 4*c^4*k^2*s^2*sA^4
      - 4*c^4*k^2*s^2*sA^2 + 4*c^4*sA^2 - 4*c^4 + 4*c^2*k^2*s^4*sA^4 - 4*c^2*k^2*s^4*sA^2
      + 4*c^2*k^2*s^2*sA^4 - 12*c^2*k^2*s^2*sA^2 + 8*c^2*k^2*s^2 - 4*c^2*s^2*sA^2 + 4*c^2*s^2
      - 4*s^6*sA^2 + 4*s^6 + 4*s^4*sA^2 - 4*s^4) * h1

lemma cs_of_w {w2 : ℝ} (h0 : 0 < w2) (h1 : w2 ≤ 1) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧ 4 * (c ^ 2 * s ^ 2) = w2 := by
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ r ^ 2 = 1 - w2 :=
    ⟨Real.sqrt (1 - w2), Real.sqrt_nonneg _, by rw [Real.sqrt_lt' one_pos]; linarith,
      Real.sq_sqrt (by linarith)⟩
  refine ⟨Real.sqrt ((1 + r) / 2), Real.sqrt ((1 - r) / 2), Real.sqrt_pos.mpr (by linarith),
    Real.sqrt_pos.mpr (by linarith), ?_, ?_⟩
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; nlinarith

lemma pe_formula {c s k sA u v A : ℝ} (hu0 : 0 < u) (hcs : c ^ 2 + s ^ 2 = 1)
    (hm : c ^ 2 * s ^ 2 * (1 - (sA * k) ^ 2) = (u / 2) ^ 2)
    (hV : 4 * (c ^ 2 * s ^ 2 * (1 - k ^ 2)) = v ^ 2) (hsA2 : sA ^ 2 = 1 - A) :
    2 * ((1 - sA) / 2) * (1 - (1 - sA) / 2) *
      ((1 / (Real.sqrt (1 + 2 * (u / 2)) * (u / 2))) ^ 2 * Tr0 c s k (sA * k) (1 + u / 2))
      = Efun u v A := by
  have h2 : (u / 2) ^ 2 = c ^ 2 * s ^ 2 * (1 - sA ^ 2 * k ^ 2) := by rw [← hm]; ring
  have hkey := key_identity c s k sA (u / 2) hcs h2
  rw [show 2 * (u / 2) = u by ring, hV, hsA2] at hkey
  have hsq : Real.sqrt (1 + 2 * (u / 2)) ^ 2 = 1 + u := by
    rw [Real.sq_sqrt (by linarith)]; ring
  have h2α : 2 * ((1 - sA) / 2) * (1 - (1 - sA) / 2) = A / 2 := by
    linear_combination (-1 / 2 : ℝ) * hsA2
  rw [h2α]
  unfold Efun Dfun
  rw [div_pow, one_pow, mul_pow, hsq]
  have hu1 : (1 + u) ≠ 0 := by positivity
  have hu2 : u ≠ 0 := hu0.ne'
  generalize Tr0 c s k (sA * k) (1 + u / 2) = T at hkey ⊢
  rw [show (1 - (1 - A)) = A by ring] at hkey
  rw [← hkey]
  field_simp
  ring

lemma coords {u v A : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hvu : v ≤ u)
    (hA0 : 0 < A) (hA1 : A ≤ 1) (hAmin : u ^ 2 - v ^ 2 ≤ A * (1 - v ^ 2)) :
    ∃ c s η α : ℝ, 0 < c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧ 0 < α ∧ α < 1 ∧
      pgmBitErrorUniform (tmq c s η α) = Efun u v A ∧
      holevoUniform (tmq c s η α) = 1 + g (u ^ 2) - g A - g (v ^ 2) := by
  have huv : 0 ≤ u ^ 2 - v ^ 2 := by nlinarith
  obtain ⟨w2, hw2⟩ : ∃ w2 : ℝ, w2 = v ^ 2 + (u ^ 2 - v ^ 2) / A := ⟨_, rfl⟩
  have hw2u : u ^ 2 ≤ w2 := by
    rw [hw2]
    have : u ^ 2 - v ^ 2 ≤ (u ^ 2 - v ^ 2) / A := by
      rw [le_div_iff₀ hA0]; nlinarith
    linarith
  have hw2v : v ^ 2 ≤ w2 := by rw [hw2]; have := div_nonneg huv hA0.le; linarith
  have hw2pos : 0 < w2 := lt_of_lt_of_le (by positivity) hw2u
  have hw21 : w2 ≤ 1 := by
    rw [hw2]
    have : (u ^ 2 - v ^ 2) / A ≤ 1 - v ^ 2 := by rw [div_le_iff₀ hA0]; linarith
    linarith
  have hAw : A * w2 = A * v ^ 2 + (u ^ 2 - v ^ 2) := by
    rw [hw2, mul_add, mul_div_cancel₀ _ hA0.ne']
  obtain ⟨c, s, hc0, hs0, hcs, h4cs⟩ := cs_of_w hw2pos hw21
  obtain ⟨k, hk0, hk1, hk2⟩ : ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ k ^ 2 = 1 - v ^ 2 / w2 := by
    have hq : 0 ≤ 1 - v ^ 2 / w2 := by rw [sub_nonneg, div_le_one hw2pos]; exact hw2v
    refine ⟨Real.sqrt (1 - v ^ 2 / w2), Real.sqrt_nonneg _, ?_, Real.sq_sqrt hq⟩
    rw [Real.sqrt_le_one]; have := div_nonneg (sq_nonneg v) hw2pos.le; linarith
  obtain ⟨sA, hsA0, hsA1, hsA2⟩ : ∃ sA : ℝ, 0 ≤ sA ∧ sA < 1 ∧ sA ^ 2 = 1 - A :=
    ⟨Real.sqrt (1 - A), Real.sqrt_nonneg _, by rw [Real.sqrt_lt' one_pos]; linarith,
      Real.sq_sqrt (by linarith)⟩
  have hkη : 1 - 2 * ((1 - k) / 2) = k := by ring
  have hsAα : 1 - 2 * ((1 - sA) / 2) = sA := by ring
  have hj : |(1 - 2 * ((1 - sA) / 2)) * (1 - 2 * ((1 - k) / 2))| < 1 := by
    rw [hsAα, hkη, abs_of_nonneg (mul_nonneg hsA0 hk0)]
    calc sA * k ≤ sA * 1 := mul_le_mul_of_nonneg_left hk1 hsA0
      _ = sA := mul_one _
      _ < 1 := hsA1
  have hV : 4 * (c ^ 2 * s ^ 2 * (1 - k ^ 2)) = v ^ 2 := by
    rw [hk2, show 4 * (c ^ 2 * s ^ 2 * (1 - (1 - v ^ 2 / w2))) = 4 * (c ^ 2 * s ^ 2) * (v ^ 2 / w2) by ring,
      h4cs]
    field_simp
  have hm : c ^ 2 * s ^ 2 * (1 - (sA * k) ^ 2) = (u / 2) ^ 2 := by
    have e1 : c ^ 2 * s ^ 2 * (1 - (sA * k) ^ 2) = (4 * (c ^ 2 * s ^ 2)) * (1 - sA ^ 2 * k ^ 2) / 4 := by ring
    rw [e1, h4cs, hsA2, hk2]
    have : w2 * (1 - (1 - A) * (1 - v ^ 2 / w2)) = A * w2 + (1 - A) * v ^ 2 := by
      field_simp; ring
    rw [this, hAw]; ring
  have hη0 : 0 ≤ (1 - k) / 2 := by linarith
  have hη1 : (1 - k) / 2 ≤ 1 := by linarith
  have hα0 : 0 < (1 - sA) / 2 := by linarith
  have hα1 : (1 - sA) / 2 < 1 := by linarith
  refine ⟨c, s, (1 - k) / 2, (1 - sA) / 2, hc0, hs0, hcs, hη0, hη1, hα0, hα1, ?_, ?_⟩
  · rw [tmq_pe hc0 hs0 hcs hη0 hη1 hα0.le hα1.le hj]
    rw [hsAα, hkη, hm, Real.sqrt_sq (by linarith)]
    exact pe_formula hu0 hcs hm hV hsA2
  · rw [tmq_chi hcs hη0 hη1 hα0 hα1, hsAα, hkη, hm, hV]
    have hg : H2 ((1 - sA) / 2) = g A := by
      unfold g Jmap
      have : Real.sqrt (1 - A) = sA := by
        rw [← hsA2, Real.sqrt_sq hsA0]
      rw [this]
    rw [hg]
    ring_nf

end Coords

end S3

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section Bound

lemma lam_eq (δ : ℝ) {u v : ℝ} (hu : u ≠ 0) :
    lamDelta δ u v = ((u ^ 2 - v ^ 2) ^ 2 + 2 * δ * u ^ 2 * (1 + u)) / Dfun u v := by
  unfold lamDelta
  rw [if_neg (by tauto)]

lemma D_pos {u v : ℝ} (hu0 : 0 < u) (hv0 : 0 ≤ v) (hv1 : v < 1) : 0 < Dfun u v := by
  unfold Dfun
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  have h2 : 0 ≤ v ^ 2 * (u + v ^ 2) := by positivity
  have h3 : 0 < u ^ 2 * (1 - v ^ 2) := by positivity
  linarith

lemma E_lt_iff (δ : ℝ) {u v A : ℝ} (hu0 : 0 < u) (hD : 0 < Dfun u v) :
    Efun u v A < δ ↔ A < lamDelta δ u v := by
  rw [lam_eq δ hu0.ne']
  unfold Efun
  rw [div_lt_iff₀ (by positivity), lt_div_iff₀ hD]
  constructor <;> intro h <;> linarith

lemma feas_facts {δ u v : ℝ} (hF : StrictFeasible2MQC δ u v) :
    0 < u ∧ v < 1 ∧ 0 ≤ v ∧ v ≤ u ∧ u ≤ 1 := by
  obtain ⟨hv0, hvu, hu1, hlt⟩ := hF
  have hu0 : 0 < u := by
    rcases (le_trans hv0 hvu).lt_or_eq with h | h
    · exact h
    · exfalso
      have hv : v = 0 := le_antisymm (h ▸ hvu) hv0
      rw [← h, hv] at hlt; simp at hlt
  have hv1 : v < 1 := by
    by_contra hc
    push Not at hc
    have hv : v = 1 := le_antisymm (hvu.trans hu1) hc
    have hu : u = 1 := le_antisymm hu1 (hv ▸ hvu)
    rw [hv, hu] at hlt; simp at hlt
  exact ⟨hu0, hv1, hv0, hvu, hu1⟩

lemma Amin_lt {δ u v : ℝ} (hF : StrictFeasible2MQC δ u v) :
    (u ^ 2 - v ^ 2) / (1 - v ^ 2) < lamDelta δ u v := by
  obtain ⟨hu0, hv1, hv0, hvu, hu1⟩ := feas_facts hF
  have hlt := hF.2.2.2
  have hD := D_pos hu0 hv0 hv1
  rw [← E_lt_iff δ hu0 hD]
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  unfold Efun Dfun
  rw [div_lt_iff₀ (by positivity)]
  have e : (u ^ 2 - v ^ 2) / (1 - v ^ 2) * (u ^ 2 * (1 - v ^ 2) + v ^ 2 * (u + v ^ 2)) - (u ^ 2 - v ^ 2) ^ 2
      = (u ^ 2 - v ^ 2) * v ^ 2 * (1 + u) / (1 - v ^ 2) := by
    field_simp; ring
  rw [e, div_lt_iff₀ h1]
  have : 0 < 1 + u := by linarith
  nlinarith [mul_lt_mul_of_pos_right hlt this]

lemma bound_A {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {u v A : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hvu : v ≤ u) (hA0 : 0 < A) (hA1 : A ≤ 1) (hAmin : u ^ 2 - v ^ 2 ≤ A * (1 - v ^ 2))
    (hE : Efun u v A < δ) :
    rateFunction δ ≤ 1 + g (u ^ 2) - g A - g (v ^ 2) := by
  obtain ⟨c, s, η, α, hc0, hs0, hcs, hη0, hη1, hα0, hα1, hpe, hchi⟩ :=
    coords hu0 hu1 hv0 hvu hA0 hA1 hAmin
  have h := (theorem_1_pretty_good_criterion (tmq c s η α) (tmq_density hcs hη0 hη1 hα0.le hα1.le)
    (tmq_sym c s η α) δ hδ0 hδ1 (by rw [hpe]; exact hE)).2
  rw [hchi] at h
  exact h

lemma bound_point {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {u v : ℝ} (hF : StrictFeasible2MQC δ u v) :
    rateFunction δ ≤ PsiDelta δ u v := by
  obtain ⟨hu0, hv1, hv0, hvu, hu1⟩ := feas_facts hF
  have hD := D_pos hu0 hv0 hv1
  have hAm := Amin_lt hF
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hAm0 : 0 ≤ (u ^ 2 - v ^ 2) / (1 - v ^ 2) := div_nonneg (by nlinarith) h1v.le
  unfold PsiDelta Adelta
  by_cases hl : 1 < lamDelta δ u v
  · rw [min_eq_left hl.le]
    exact bound_A hδ0 hδ1 hu0 hu1 hv0 hvu one_pos le_rfl (by nlinarith) ((E_lt_iff δ hu0 hD).mpr hl)
  · push Not at hl
    rw [min_eq_right hl]
    set L := lamDelta δ u v with hL
    have hLpos : 0 < L := lt_of_le_of_lt hAm0 hAm
    set a0 := max ((u ^ 2 - v ^ 2) / (1 - v ^ 2)) (L / 2) with ha0
    have ha0L : a0 < L := max_lt hAm (by linarith)
    have key : ∀ A ∈ Set.Ioo a0 L, rateFunction δ ≤ 1 + g (u ^ 2) - g A - g (v ^ 2) := by
      rintro A ⟨hA1, hA2⟩
      have hA0 : 0 < A := by
        have := le_max_right ((u ^ 2 - v ^ 2) / (1 - v ^ 2)) (L / 2)
        linarith
      have hAm' : (u ^ 2 - v ^ 2) / (1 - v ^ 2) ≤ A :=
        (le_max_left _ _).trans hA1.le
      refine bound_A hδ0 hδ1 hu0 hu1 hv0 hvu hA0 (hA2.le.trans hl) ?_ ((E_lt_iff δ hu0 hD).mpr hA2)
      rw [div_le_iff₀ h1v] at hAm'
      linarith
    have hcont : Filter.Tendsto (fun A => 1 + g (u ^ 2) - g A - g (v ^ 2))
        (nhdsWithin L (Set.Iio L)) (nhds (1 + g (u ^ 2) - g L - g (v ^ 2))) := by
      have hc : Continuous (fun A => 1 + g (u ^ 2) - g A - g (v ^ 2)) :=
        ((continuous_const.sub g_continuous).sub continuous_const)
      exact (hc.tendsto L).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hcont (Filter.eventually_of_mem (Ioo_mem_nhdsLT ha0L) key)

lemma part1 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) : rateFunction δ ≤ R2MQC δ := by
  unfold R2MQC
  apply le_csInf
  · refine ⟨PsiDelta δ 1 0, 1, 0, ⟨le_rfl, zero_le_one, le_rfl, ?_⟩, rfl⟩
    norm_num; linarith
  · rintro r ⟨u, v, hF, rfl⟩
    exact bound_point hδ0 hδ1 hF

end Bound

end S3

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section Analysis

lemma g_mono {q q' : ℝ} (h0 : 0 ≤ q) (hqq' : q ≤ q') (h1 : q' ≤ 1) : g q ≤ g q' := by
  unfold g
  rw [H2_eq, H2_eq]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  have hJ := Jmap_mono hqq'
  have hm0 := (Jmap_mem h0 (hqq'.trans h1)).1
  have hm1 := Jmap_le_half (h0.trans hqq') h1
  have hm0' := (Jmap_mem (h0.trans hqq') h1).1
  have hmq1 := Jmap_le_half h0 (hqq'.trans h1)
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hm0, by linarith⟩ ⟨hm0', by linarith⟩ hJ

lemma g_one : g 1 = 1 := by
  unfold g Jmap H2
  norm_num
  rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_one,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

lemma g_pos {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) : 0 < g w := by
  have h := g_lower hw0 hw1
  have h2 : 0 < Real.log (2 / w) := Real.log_pos (by rw [lt_div_iff₀ hw0]; linarith)
  have h3 : 0 < w / 4 * Real.log (2 / w) / Real.log 2 :=
    div_pos (mul_pos (by positivity) h2) (Real.log_pos (by norm_num))
  linarith

/-- concavity lower bound for the binary entropy. -/
lemma binEnt_lower {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    (y - x) * (Real.log (1 - y) - Real.log y) ≤ Real.binEntropy y - Real.binEntropy x := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  unfold Real.binEntropy
  simp only [Real.log_inv]
  have k1 : x * (1 - y / x) ≤ x * Real.log (x / y) := by
    apply mul_le_mul_of_nonneg_left _ hx.le
    have := Real.one_sub_inv_le_log_of_pos (div_pos hx hy0)
    rw [inv_div] at this; exact this
  have k2 : (1 - x) * (1 - (1 - y) / (1 - x)) ≤ (1 - x) * Real.log ((1 - x) / (1 - y)) := by
    apply mul_le_mul_of_nonneg_left _ h1x.le
    have := Real.one_sub_inv_le_log_of_pos (div_pos h1x h1y)
    rw [inv_div] at this; exact this
  rw [Real.log_div hx.ne' hy0.ne'] at k1
  rw [Real.log_div h1x.ne' h1y.ne'] at k2
  have e1 : x * (1 - y / x) = x - y := by field_simp
  have e2 : (1 - x) * (1 - (1 - y) / (1 - x)) = y - x := by field_simp; ring
  rw [e1] at k1; rw [e2] at k2
  nlinarith

lemma Jmap_incr_lower {q q' : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ q') (hq' : q' ≤ 1) :
    (q' - q) / 4 ≤ Jmap q' - Jmap q := by
  unfold Jmap
  have h1 : Real.sqrt (1 - q) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have h2 : Real.sqrt (1 - q') ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have h3 : 0 ≤ Real.sqrt (1 - q) := Real.sqrt_nonneg _
  have h4 : 0 ≤ Real.sqrt (1 - q') := Real.sqrt_nonneg _
  have s1 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have s2 : Real.sqrt (1 - q') ^ 2 = 1 - q' := Real.sq_sqrt (by linarith)
  -- (√(1-q) - √(1-q')) (√(1-q) + √(1-q')) = q' - q, and the sum is ≤ 2
  have hdiff : (Real.sqrt (1 - q) - Real.sqrt (1 - q')) * (Real.sqrt (1 - q) + Real.sqrt (1 - q'))
      = q' - q := by nlinarith
  have hnn : 0 ≤ Real.sqrt (1 - q) - Real.sqrt (1 - q') :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  nlinarith

/-- lower bound for the increment of `g`. -/
lemma g_incr_lower {q q' Q : ℝ} (hq0 : 0 < q) (hqq' : q ≤ q') (hq'Q : q' ≤ Q) (hQ : Q < 1) :
    (q' - q) / 4 * (Real.log (1 - Jmap Q) - Real.log (Jmap Q)) / Real.log 2 ≤ g q' - g q := by
  unfold g
  rw [H2_eq, H2_eq, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  have hJq : 0 < Jmap q := Jmap_pos hq0 (by linarith)
  have hJ : Jmap q ≤ Jmap q' := Jmap_mono hqq'
  have hJQ : Jmap q' ≤ Jmap Q := Jmap_mono hq'Q
  have hJQh : Jmap Q < 1 / 2 := by
    unfold Jmap
    have : 0 < Real.sqrt (1 - Q) := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hJq'1 : Jmap q' < 1 := by linarith
  have hb := binEnt_lower hJq hJ hJq'1
  have hinc := Jmap_incr_lower hq0.le hqq' (by linarith)
  -- log((1-y)/y) is antitone in y on (0, 1/2]
  have hJq'0 : 0 < Jmap q' := lt_of_lt_of_le hJq hJ
  have hl : Real.log (1 - Jmap Q) - Real.log (Jmap Q) ≤ Real.log (1 - Jmap q') - Real.log (Jmap q') := by
    have a1 : Real.log (1 - Jmap Q) ≤ Real.log (1 - Jmap q') :=
      Real.log_le_log (by linarith) (by linarith)
    have a2 : Real.log (Jmap q') ≤ Real.log (Jmap Q) := Real.log_le_log hJq'0 hJQ
    linarith
  have hlpos : 0 ≤ Real.log (1 - Jmap Q) - Real.log (Jmap Q) := by
    have : Real.log (Jmap Q) ≤ Real.log (1 - Jmap Q) :=
      Real.log_le_log (lt_of_lt_of_le hJq'0 hJQ) (by linarith)
    linarith
  calc (q' - q) / 4 * (Real.log (1 - Jmap Q) - Real.log (Jmap Q))
      ≤ (Jmap q' - Jmap q) * (Real.log (1 - Jmap Q) - Real.log (Jmap Q)) :=
        mul_le_mul_of_nonneg_right hinc hlpos
    _ ≤ (Jmap q' - Jmap q) * (Real.log (1 - Jmap q') - Real.log (Jmap q')) :=
        mul_le_mul_of_nonneg_left hl (by linarith)
    _ ≤ _ := hb

/-- upper bound for `g` near `0`. -/
lemma g_upper {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    g w ≤ (w / 2) * (Real.log (2 / w) + 1) / Real.log 2 := by
  have hJ : Jmap w ≤ w / 2 := by
    unfold Jmap
    have : 1 - w ≤ Real.sqrt (1 - w) := by
      have h := Real.sqrt_le_sqrt (show (1 - w) ^ 2 ≤ 1 - w by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at h
    linarith
  have hJ0 := (Jmap_mem hw0.le hw1).1
  have hmono : g w ≤ H2 (w / 2) := by
    unfold g
    rw [H2_eq, H2_eq]
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hJ0, by linarith⟩ ⟨by linarith, by linarith⟩ hJ
  refine hmono.trans ?_
  rw [H2_eq]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  set t := w / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by linarith
  unfold Real.binEntropy
  simp only [Real.log_inv]
  have h1t : 0 < 1 - t := by linarith
  -- -(1-t) log(1-t) ≤ t
  have hb : -((1 - t) * Real.log (1 - t)) ≤ t := by
    have := Real.one_sub_inv_le_log_of_pos h1t
    have e : (1 - t) * (1 - (1 - t)⁻¹) = -t := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left this h1t.le]
  have hlog : Real.log (2 / w) = -Real.log t := by
    rw [ht, ← Real.log_inv, inv_div]
  rw [hlog]
  nlinarith

end Analysis

end S3

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section Cases

lemma caseC {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ u v : ℝ, StrictFeasible2MQC δ u v ∧ PsiDelta δ u v < 1 - g (2 * δ) := by
  set Q := (1 + 2 * δ) / 2 with hQ
  have hQ1 : Q < 1 := by rw [hQ]; linarith
  have hQ0 : 0 < Q := by rw [hQ]; linarith
  have hJQ0 : 0 < Jmap Q := Jmap_pos hQ0 hQ1.le
  have hJQh : Jmap Q < 1 / 2 := by
    unfold Jmap
    have : 0 < Real.sqrt (1 - Q) := Real.sqrt_pos.mpr (by linarith)
    linarith
  set ℓ := Real.log (1 - Jmap Q) - Real.log (Jmap Q) with hℓ
  have hℓ0 : 0 < ℓ := by
    have : Real.log (Jmap Q) < Real.log (1 - Jmap Q) := Real.log_lt_log hJQ0 (by linarith)
    linarith
  set u := min ((1 - 2 * δ) / 8) ((δ * ℓ / 7) ^ 2) with hu
  have hu0 : 0 < u := lt_min (by linarith) (by positivity)
  have hu1 : u ≤ (1 - 2 * δ) / 8 := min_le_left _ _
  have hu2 : u ≤ (δ * ℓ / 7) ^ 2 := min_le_right _ _
  have hu1' : u ≤ 1 := by linarith
  refine ⟨u, 0, ⟨le_rfl, hu0.le, hu1', by simp; positivity⟩, ?_⟩
  have hlam : lamDelta δ u 0 = u ^ 2 + 2 * δ * u + 2 * δ := by
    rw [lam_eq δ hu0.ne']
    unfold Dfun
    field_simp
    ring
  have hq' : u ^ 2 + 2 * δ * u + 2 * δ ≤ Q := by
    rw [hQ]; nlinarith
  unfold PsiDelta Adelta
  rw [hlam, min_eq_right (by linarith), show (0 : ℝ) ^ 2 = 0 by norm_num, g_zero]
  have hinc := g_incr_lower (q := 2 * δ) (q' := u ^ 2 + 2 * δ * u + 2 * δ) (by linarith)
    (by nlinarith) hq' hQ1
  rw [← hℓ] at hinc
  have hup := g_upper (w := u ^ 2) (by positivity) (by nlinarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- r = √u
  set r := Real.sqrt u with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hu0
  have hr2 : r ^ 2 = u := Real.sq_sqrt hu0.le
  have hr1 : r ≤ 1 := by rw [hr, Real.sqrt_le_one]; exact hu1'
  have hrℓ : r ≤ δ * ℓ / 7 := by
    rw [hr]
    calc Real.sqrt u ≤ Real.sqrt ((δ * ℓ / 7) ^ 2) := Real.sqrt_le_sqrt hu2
      _ = δ * ℓ / 7 := Real.sqrt_sq (by positivity)
  have hlogr : -Real.log r ≤ 1 / r - 1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    rw [Real.log_inv] at this
    rw [one_div]; exact this
  have hlogu : Real.log (2 / u ^ 2) = Real.log 2 - 4 * Real.log r := by
    rw [Real.log_div (by norm_num) (by positivity), ← hr2, Real.log_pow, Real.log_pow]; push_cast; ring
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hmain : u ^ 2 / 2 * (Real.log (2 / u ^ 2) + 1) < (2 * δ * u) / 4 * ℓ := by
    rw [hlogu]
    have h1 : u * (Real.log 2 - 4 * Real.log r + 1) ≤ 6 * r := by
      have e : u * (Real.log 2 - 4 * Real.log r + 1) ≤ r ^ 2 * (2 + 4 * (1 / r - 1)) := by
        rw [hr2]
        have : Real.log 2 - 4 * Real.log r + 1 ≤ 2 + 4 * (1 / r - 1) := by linarith
        exact mul_le_mul_of_nonneg_left this hu0.le
      have e2 : r ^ 2 * (2 + 4 * (1 / r - 1)) = 4 * r - 2 * r ^ 2 := by field_simp; ring
      nlinarith
    have h2 : 6 * r < δ * ℓ := by nlinarith
    have : u ^ 2 / 2 * (Real.log 2 - 4 * Real.log r + 1) = u / 2 * (u * (Real.log 2 - 4 * Real.log r + 1)) := by
      ring
    rw [this]
    have : u / 2 * (u * (Real.log 2 - 4 * Real.log r + 1)) ≤ u / 2 * (6 * r) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hfin : g (u ^ 2) < g (u ^ 2 + 2 * δ * u + 2 * δ) - g (2 * δ) := by
    calc g (u ^ 2) ≤ u ^ 2 / 2 * (Real.log (2 / u ^ 2) + 1) / Real.log 2 := hup
      _ < (2 * δ * u) / 4 * ℓ / Real.log 2 := by
          apply div_lt_div_of_pos_right hmain hlog2
      _ ≤ ((u ^ 2 + 2 * δ * u + 2 * δ) - 2 * δ) / 4 * ℓ / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ hlog2.le
          apply mul_le_mul_of_nonneg_right _ hℓ0.le
          nlinarith
      _ ≤ _ := hinc
  linarith

end Cases

end S3

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section CaseB

lemma lam_diff {δ u V : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hu0 : 0 < u) (hu1 : u < 1)
    (hV0 : 0 < V) (hVa : V ≤ 1 / 2) (hl01 : u ^ 2 + 2 * δ * u + 2 * δ < 1) :
    (u ^ 2 + 2 * δ * u + 2 * δ) - ((u ^ 2 - V) ^ 2 + 2 * δ * u ^ 2 * (1 + u)) / (u ^ 2 * (1 - V) + V * (u + V))
      ≤ 8 * V / u ^ 2 := by
  set l0 := u ^ 2 + 2 * δ * u + 2 * δ with hl0
  have hl00 : 0 < l0 := by rw [hl0]; positivity
  set D' := u ^ 2 * (1 - V) + V * (u + V) with hD'
  have hu2 : 0 < u ^ 2 := by positivity
  have hDlow : u ^ 2 / 2 ≤ D' := by
    rw [hD']
    have h1 : u ^ 2 / 2 ≤ u ^ 2 * (1 - V) := by nlinarith
    have h2 : 0 ≤ V * (u + V) := by positivity
    linarith
  have hD : 0 < D' := by linarith
  have hB : l0 * (u - u ^ 2 + V) + 2 * u ^ 2 - V ≤ 4 := by
    have h1 : u - u ^ 2 + V ≤ 1 := by nlinarith
    have h2 : 0 ≤ u - u ^ 2 + V := by nlinarith
    have h3 : l0 * (u - u ^ 2 + V) ≤ 1 * 1 := mul_le_mul hl01.le h1 h2 zero_le_one
    have h4 : 2 * u ^ 2 ≤ 2 := by nlinarith
    linarith
  have key : l0 * D' - ((u ^ 2 - V) ^ 2 + 2 * δ * u ^ 2 * (1 + u))
      = V * (l0 * (u - u ^ 2 + V) + 2 * u ^ 2 - V) := by rw [hD', hl0]; ring
  have e : l0 - ((u ^ 2 - V) ^ 2 + 2 * δ * u ^ 2 * (1 + u)) / D'
      = V * (l0 * (u - u ^ 2 + V) + 2 * u ^ 2 - V) / D' := by
    rw [← key]; field_simp
  rw [e, div_le_div_iff₀ hD hu2]
  have h1 : V * (l0 * (u - u ^ 2 + V) + 2 * u ^ 2 - V) * u ^ 2 ≤ V * 4 * u ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hu2.le
    exact mul_le_mul_of_nonneg_left hB hV0.le
  have h2 : 8 * V * (u ^ 2 / 2) ≤ 8 * V * D' := mul_le_mul_of_nonneg_left hDlow (by positivity)
  have h3 : 8 * V * (u ^ 2 / 2) = V * 4 * u ^ 2 := by ring
  linarith

lemma caseB {δ u : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hu0 : 0 < u) (hua : u < 1 - 2 * δ) :
    ∃ v : ℝ, StrictFeasible2MQC δ u v ∧ PsiDelta δ u v < Fdelta δ u := by
  set l0 := u ^ 2 + 2 * δ * u + 2 * δ with hl0
  have hu1 : u < 1 := by linarith
  have hl01 : l0 < 1 := by
    have : u ^ 2 + 2 * δ * u + 2 * δ < (1 - 2 * δ) ^ 2 + 2 * δ * (1 - 2 * δ) + 2 * δ := by nlinarith
    rw [hl0]; nlinarith
  have hl00 : 0 < l0 := by rw [hl0]; positivity
  have hJ0 : 0 < Jmap (l0 / 2) := Jmap_pos (by positivity) (by linarith)
  set M := 1 - Real.log (Jmap (l0 / 2)) with hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs1 : 0 < Real.sqrt (1 - l0) := Real.sqrt_pos.mpr (by linarith)
  have hM0 : 0 < M := by
    have : Real.log (Jmap (l0 / 2)) < 0 :=
      Real.log_neg hJ0 (by have := Jmap_le_half (q := l0 / 2) (by positivity) (by linarith); linarith)
    rw [hM]; linarith
  set K := 2 * M / (u ^ 2 * Real.sqrt (1 - l0) * Real.log 2) with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  set V := min (min (1 / 2) (l0 * u ^ 2 / 16)) (min δ (Real.exp (-(4 * K * Real.log 2)))) with hV
  have hV0 : 0 < V := lt_min (lt_min (by norm_num) (by positivity)) (lt_min hδ0 (Real.exp_pos _))
  have hVa : V ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hVb : V ≤ l0 * u ^ 2 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hVc : V ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hVd : V ≤ Real.exp (-(4 * K * Real.log 2)) := (min_le_right _ _).trans (min_le_right _ _)
  set v := Real.sqrt V with hv
  have hv0 : 0 < v := Real.sqrt_pos.mpr hV0
  have hv2 : v ^ 2 = V := Real.sq_sqrt hV0.le
  have hVu : V ≤ u ^ 2 := by nlinarith
  have hvu : v ≤ u := by
    rw [hv]
    calc Real.sqrt V ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hVu
      _ = u := Real.sqrt_sq hu0.le
  have hfeas : StrictFeasible2MQC δ u v := by
    refine ⟨hv0.le, hvu, hu1.le, ?_⟩
    rw [hv2]
    have h1 : V * (u ^ 2 - V) < V * u ^ 2 := by nlinarith
    have h2 : V * u ^ 2 ≤ δ * u ^ 2 := mul_le_mul_of_nonneg_right hVc (by positivity)
    have h3 : δ * u ^ 2 ≤ 2 * δ * u ^ 2 * (1 - V) := by
      have := mul_nonneg (mul_nonneg hδ0.le (sq_nonneg u)) (show (0:ℝ) ≤ 1 - 2 * V by linarith)
      nlinarith
    linarith
  refine ⟨v, hfeas, ?_⟩
  set L := lamDelta δ u v with hL
  have hD : 0 < Dfun u v := D_pos hu0 hv0.le (by nlinarith)
  have hgV : 0 < g V := g_pos hV0 (by linarith)
  unfold PsiDelta Adelta Fdelta
  rw [hv2]
  rw [← hl0]
  by_cases hLl : l0 ≤ L
  · have hmin : l0 ≤ min 1 L := le_min hl01.le hLl
    have := g_mono hl00.le hmin (min_le_left _ _)
    linarith
  · push Not at hLl
    rw [min_eq_right (by linarith)]
    -- λ0 - L ≤ 8 V / u²
    have hdiff : l0 - L ≤ 8 * V / u ^ 2 := by
      rw [hL, lam_eq δ hu0.ne']
      have hDV : Dfun u v = u ^ 2 * (1 - V) + V * (u + V) := by unfold Dfun; rw [hv2]
      rw [hDV, hv2, hl0]
      exact lam_diff hδ0 hδ1 hu0 hu1 hV0 hVa (by rw [← hl0]; exact hl01)
    have hLpos : l0 / 2 ≤ L := by
      have hu2 : 0 < u ^ 2 := by positivity
      have : 8 * V / u ^ 2 ≤ l0 / 2 := by
        calc 8 * V / u ^ 2 ≤ 8 * (l0 * u ^ 2 / 16) / u ^ 2 := by
              apply div_le_div_of_nonneg_right _ hu2.le; linarith
          _ = l0 / 2 := by field_simp; ring
      linarith
    have hL0 : 0 < L := by linarith
    have hinc := g_incr hL0 hLl.le hl01
    have hJL : Real.log (Jmap (l0 / 2)) ≤ Real.log (Jmap L) :=
      Real.log_le_log hJ0 (Jmap_mono hLpos)
    have hbound : g l0 - g L ≤ K * V := by
      refine hinc.trans ?_
      rw [hK]
      have h1 : 1 - Real.log (Jmap L) ≤ M := by rw [hM]; linarith
      have h2 : (l0 - L) / (4 * Real.sqrt (1 - l0)) ≤ 8 * V / u ^ 2 / (4 * Real.sqrt (1 - l0)) :=
        div_le_div_of_nonneg_right hdiff (by positivity)
      have h3 : 0 ≤ 1 - Real.log (Jmap L) := by
        have : Real.log (Jmap L) ≤ 0 :=
          Real.log_nonpos (Jmap_mem hL0.le (by linarith)).1 (by have := Jmap_le_half hL0.le (by linarith : L ≤ 1); linarith)
        linarith
      calc (l0 - L) / (4 * Real.sqrt (1 - l0)) * (1 - Real.log (Jmap L)) / Real.log 2
          ≤ 8 * V / u ^ 2 / (4 * Real.sqrt (1 - l0)) * M / Real.log 2 := by
            apply div_le_div_of_nonneg_right _ hlog2.le
            exact mul_le_mul h2 h1 h3 (by positivity)
        _ = 2 * M / (u ^ 2 * Real.sqrt (1 - l0) * Real.log 2) * V := by
            field_simp; ring
    have hgVl : K * V < g V := by
      have hl := g_lower hV0 (by linarith)
      have hlog : 4 * K * Real.log 2 < Real.log (2 / V) := by
        have : Real.log V ≤ -(4 * K * Real.log 2) := by
          have := Real.log_le_log hV0 hVd
          rwa [Real.log_exp] at this
        rw [Real.log_div (by norm_num) hV0.ne']
        linarith
      have : K * V < V / 4 * Real.log (2 / V) / Real.log 2 := by
        rw [lt_div_iff₀ hlog2]
        nlinarith
      linarith
    linarith

end CaseB

end S3

namespace S3
open S2 HoneycombCodes PrettyGoodCriterion

section CaseA

lemma caseA {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ u v : ℝ, StrictFeasible2MQC δ u v ∧ PsiDelta δ u v < g ((1 - 2 * δ) ^ 2) := by
  set a := 1 - 2 * δ with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith
  obtain ⟨u, hau, hu1, hgap⟩ := strict_gap a ha0 ha1
  have hu0 : 0 < u := by linarith
  set kstar := Real.sqrt (a / u) with hkstar
  have hks0 : 0 ≤ kstar := Real.sqrt_nonneg _
  have hks2 : kstar ^ 2 = a / u := Real.sq_sqrt (by positivity)
  have hks1 : kstar < 1 := by
    rw [hkstar, Real.sqrt_lt' one_pos, div_lt_iff₀ hu0]; linarith
  have hlim : Filter.Tendsto (fun k : ℝ => g (u ^ 2) - g (u ^ 2 * (1 - k ^ 2)))
      (nhdsWithin kstar (Set.Ioi kstar)) (nhds (g (u ^ 2) - g (u * (u - a)))) := by
    have hcont : Continuous (fun k : ℝ => g (u ^ 2) - g (u ^ 2 * (1 - k ^ 2))) :=
      continuous_const.sub (g_continuous.comp
        (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))))
    have hval : g (u ^ 2) - g (u ^ 2 * (1 - kstar ^ 2)) = g (u ^ 2) - g (u * (u - a)) := by
      rw [hks2]
      congr 2
      field_simp
      try ring
    rw [← hval]
    exact (hcont.tendsto kstar).mono_left nhdsWithin_le_nhds
  have hev := (hlim.eventually_lt_const hgap).and (Ioo_mem_nhdsGT hks1)
  obtain ⟨k, hk, hkk, hk1⟩ := hev.exists
  have hk0 : 0 < k := lt_of_le_of_lt hks0 hkk
  have hk2 : a < u * k ^ 2 := by
    have : kstar ^ 2 < k ^ 2 := by nlinarith
    rw [hks2, div_lt_iff₀ hu0] at this
    linarith
  set v := u * Real.sqrt (1 - k ^ 2) with hv
  have hsk : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by nlinarith)
  have hv2 : v ^ 2 = u ^ 2 * (1 - k ^ 2) := by rw [hv, mul_pow, hsk]
  have hv0 : 0 ≤ v := mul_nonneg hu0.le (Real.sqrt_nonneg _)
  have hvu : v ≤ u := by
    rw [hv]
    have : Real.sqrt (1 - k ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
    nlinarith
  have hfeas : StrictFeasible2MQC δ u v := by
    refine ⟨hv0, hvu, hu1, ?_⟩
    rw [hv2]
    have h2δ : 2 * δ = 1 - a := by rw [ha]; ring
    rw [show 2 * δ * u ^ 2 * (1 - u ^ 2 * (1 - k ^ 2)) = (1 - a) * u ^ 2 * (1 - u ^ 2 * (1 - k ^ 2)) by
      rw [← h2δ]]
    have hpos : 0 < 1 - u ^ 2 * (1 - k ^ 2) := by nlinarith
    have hA : (1 - u * k ^ 2) * u ^ 2 * (1 - u ^ 2 * (1 - k ^ 2)) < (1 - a) * u ^ 2 * (1 - u ^ 2 * (1 - k ^ 2)) := by
      apply mul_lt_mul_of_pos_right _ hpos
      apply mul_lt_mul_of_pos_right _ (by positivity)
      linarith
    have hB : u ^ 2 * (1 - k ^ 2) * (u ^ 2 - u ^ 2 * (1 - k ^ 2)) ≤ (1 - u * k ^ 2) * u ^ 2 * (1 - u ^ 2 * (1 - k ^ 2)) := by
      have e : (1 - u * k ^ 2) * u ^ 2 * (1 - u ^ 2 * (1 - k ^ 2)) - u ^ 2 * (1 - k ^ 2) * (u ^ 2 - u ^ 2 * (1 - k ^ 2))
          = u ^ 2 * ((1 - u ^ 2) * (1 - u * k ^ 2) + u ^ 2 * k ^ 4 * (1 - u)) := by ring
      have : 0 ≤ u ^ 2 * ((1 - u ^ 2) * (1 - u * k ^ 2) + u ^ 2 * k ^ 4 * (1 - u)) := by
        apply mul_nonneg (sq_nonneg u)
        apply add_nonneg
        · apply mul_nonneg <;> nlinarith
        · apply mul_nonneg (by positivity); linarith
      linarith
    linarith
  refine ⟨u, v, hfeas, ?_⟩
  have hv1 : v < 1 := (feas_facts hfeas).2.1
  have hD := D_pos hu0 hv0 hv1
  have hl1 : 1 < lamDelta δ u v := by
    rw [← E_lt_iff δ hu0 hD]
    unfold Efun Dfun
    rw [hv2]
    have e : (1 * (u ^ 2 * (1 - u ^ 2 * (1 - k ^ 2)) + u ^ 2 * (1 - k ^ 2) * (u + u ^ 2 * (1 - k ^ 2)))
        - (u ^ 2 - u ^ 2 * (1 - k ^ 2)) ^ 2) / (2 * u ^ 2 * (1 + u)) = (1 - u * k ^ 2) / 2 := by
      field_simp; ring
    rw [e, ha] at *
    linarith
  unfold PsiDelta Adelta
  rw [min_eq_left hl1.le, g_one, hv2]
  linarith

end CaseA

end S3

open S3 HoneycombCodes PrettyGoodCriterion in
theorem solution (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    PrettyGoodCriterion.rateFunction δ ≤ HoneycombCodes.R2MQC δ ∧
      HoneycombCodes.R2MQC δ < HoneycombCodes.M2 δ := by
  refine ⟨part1 hδ0 hδ1, ?_⟩
  have hcont : ContinuousOn (Fdelta δ) (Set.Icc 0 (1 - 2 * δ)) := by
    unfold Fdelta
    exact (Continuous.continuousOn ((continuous_const.add (S2.g_continuous.comp (continuous_id.pow 2))).sub
      (S2.g_continuous.comp (((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add
        continuous_const))))
  obtain ⟨τ, hτ, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, le_rfl, by linarith⟩ : (Set.Icc (0 : ℝ) (1 - 2 * δ)).Nonempty) hcont
  have hM2 : M2 δ = Fdelta δ τ := by
    unfold M2
    apply IsLeast.csInf_eq
    refine ⟨⟨τ, hτ, rfl⟩, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact hmin ht
  have hBdd : BddBelow {r : ℝ | ∃ u v : ℝ, StrictFeasible2MQC δ u v ∧ r = PsiDelta δ u v} := by
    refine ⟨-1, ?_⟩
    rintro r ⟨u, v, hF, rfl⟩
    obtain ⟨hu0, hv1, hv0, hvu, hu1⟩ := feas_facts hF
    unfold PsiDelta
    have h1 : 0 ≤ g (u ^ 2) := S2.g_nonneg (by positivity) (by nlinarith)
    have h2 := S2.g_le_one (Adelta δ u v)
    have h3 := S2.g_le_one (v ^ 2)
    linarith
  have key : ∃ u v : ℝ, StrictFeasible2MQC δ u v ∧ PsiDelta δ u v < Fdelta δ τ := by
    obtain ⟨hτ0, hτa⟩ := hτ
    rcases hτa.lt_or_eq with hlt | heq
    · rcases hτ0.lt_or_eq with hpos | hzero
      · obtain ⟨v, hF, h⟩ := caseB hδ0 hδ1 hpos hlt
        exact ⟨τ, v, hF, h⟩
      · obtain ⟨u, v, hF, h⟩ := caseC hδ0 hδ1
        refine ⟨u, v, hF, ?_⟩
        rw [← hzero]
        unfold Fdelta
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
          S2.g_zero, add_zero]
        exact h
    · obtain ⟨u, v, hF, h⟩ := caseA hδ0 hδ1
      refine ⟨u, v, hF, ?_⟩
      rw [heq]
      unfold Fdelta
      have e : (1 - 2 * δ) ^ 2 + 2 * δ * (1 - 2 * δ) + 2 * δ = 1 := by ring
      rw [e, g_one]
      linarith
  obtain ⟨u, v, hF, hlt⟩ := key
  calc R2MQC δ ≤ PsiDelta δ u v := csInf_le hBdd ⟨u, v, hF, rfl⟩
    _ < Fdelta δ τ := hlt
    _ = M2 δ := hM2.symm

