-- Prove2me | solution 1 for LeftoverQKD.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:12:43.36421+00:00
-- url     : https://prove2.me/submissions/bffe666e-89c4-42b4-898f-45005f223748

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_81.hex_52.Def_WildeQIT_hsNorm
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

open Matrix
open scoped MatrixOrder ComplexOrder ENNReal

set_option autoImplicit false

open LeftoverQKD

namespace LQ5

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `Re Tr(Y† Y) = Σ |Y_ij|²`. -/
lemma re_trace_conj_mul_self (Y : Matrix d d ℂ) :
    (Yᴴ * Y).trace.re = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma hsNorm_sq (Y : Matrix d d ℂ) : WildeQIT.hsNorm Y ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  unfold WildeQIT.hsNorm
  rw [Real.sq_sqrt, re_trace_conj_mul_self]
  rw [re_trace_conj_mul_self]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

lemma hsNorm_nonneg (Y : Matrix d d ℂ) : 0 ≤ WildeQIT.hsNorm Y := Real.sqrt_nonneg _

/-- Cauchy–Schwarz for the Hilbert–Schmidt pairing. -/
lemma re_trace_mul_le (Y Z : Matrix d d ℂ) :
    (Y * Z).trace.re ≤ WildeQIT.hsNorm Y * WildeQIT.hsNorm Z := by
  have h1 : (Y * Z).trace.re ≤ ∑ p : d × d, ‖Y p.1 p.2‖ * ‖Z p.2 p.1‖ := by
    simp only [trace, diag, mul_apply, Complex.re_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    exact (Complex.re_le_norm _).trans (norm_mul_le _ _)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (d × d))
    (fun p => ‖Y p.1 p.2‖) (fun p => ‖Z p.2 p.1‖)
  have e1 : ∑ p : d × d, ‖Y p.1 p.2‖ ^ 2 = WildeQIT.hsNorm Y ^ 2 := by
    rw [hsNorm_sq, Fintype.sum_prod_type]
  have e2 : ∑ p : d × d, ‖Z p.2 p.1‖ ^ 2 = WildeQIT.hsNorm Z ^ 2 := by
    rw [hsNorm_sq, Fintype.sum_prod_type, Finset.sum_comm]
  rw [e1, e2, Real.sqrt_sq (hsNorm_nonneg _), Real.sqrt_sq (hsNorm_nonneg _)] at h2
  exact h1.trans h2

/-- Injectivity of `J_σ` for `σ > 0`. -/
lemma buresJ_inj {σ : Matrix d d ℂ} (hσ : σ.PosDef) {B : Matrix d d ℂ} (h : buresJ σ B = 0) :
    B = 0 := by
  unfold buresJ at h
  have h2 : σ * B + B * σ = 0 := by
    have := congrArg (fun M => (2 : ℂ) • M) h
    simpa [smul_smul] using this
  -- `Tr(B† σ B) + Tr(B† B σ) = 0`, both terms are nonnegative
  have e : (Bᴴ * σ * B).trace + (B * σ * Bᴴ).trace = 0 := by
    have : Bᴴ * (σ * B + B * σ) = 0 := by rw [h2, Matrix.mul_zero]
    rw [Matrix.mul_add] at this
    have h3 := congrArg Matrix.trace this
    rw [trace_add, trace_zero] at h3
    rw [Matrix.mul_assoc, ← h3]
    congr 1
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have p1 : 0 ≤ (Bᴴ * σ * B).trace := (hσ.posSemidef.conjTranspose_mul_mul_same B).trace_nonneg
  have p2 : 0 ≤ (B * σ * Bᴴ).trace := (hσ.posSemidef.mul_mul_conjTranspose_same B).trace_nonneg
  have z1 : (Bᴴ * σ * B).trace = 0 := by
    have := add_eq_zero_iff_of_nonneg p1 p2
    exact (this.mp e).1
  -- each column of `B` vanishes
  ext i j
  have hcol : star (fun k => B k j) ⬝ᵥ (σ *ᵥ fun k => B k j) = 0 := by
    have hsum : (Bᴴ * σ * B).trace = ∑ j, star (fun k => B k j) ⬝ᵥ (σ *ᵥ fun k => B k j) := by
      simp only [trace, diag, mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    have hnn : ∀ j, 0 ≤ star (fun k => B k j) ⬝ᵥ (σ *ᵥ fun k => B k j) :=
      fun j => hσ.posSemidef.dotProduct_mulVec_nonneg _
    rw [hsum] at z1
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp z1 j (Finset.mem_univ _)
  by_contra hne
  have hv : (fun k => B k j) ≠ 0 := by
    intro h0; exact hne (by simpa using congrFun h0 i)
  have := hσ.dotProduct_mulVec_pos hv
  rw [hcol] at this
  exact lt_irrefl _ this


/-- `J_σ` as a linear map. -/
noncomputable def Jlin (σ : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun B := buresJ σ B
  map_add' B B' := by
    unfold buresJ; rw [Matrix.mul_add, Matrix.add_mul]; simp only [smul_add]; abel
  map_smul' c B := by
    unfold buresJ
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add, smul_smul, mul_comm c]

lemma buresJ_sub (σ B B' : Matrix d d ℂ) : buresJ σ (B - B') = buresJ σ B - buresJ σ B' :=
  (Jlin σ).map_sub B B'

lemma buresJ_exists {σ : Matrix d d ℂ} (hσ : σ.PosDef) (R : Matrix d d ℂ) :
    ∃ B, buresJ σ B = R := by
  have hinj : Function.Injective (Jlin σ) := by
    intro B B' h
    have h2 : buresJ σ (B - B') = 0 := by
      rw [buresJ_sub]; exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp (buresJ_inj hσ h2)
  obtain ⟨B, hB⟩ := (LinearMap.injective_iff_surjective.mp hinj) R
  exact ⟨B, hB⟩

lemma buresJ_unique {σ : Matrix d d ℂ} (hσ : σ.PosDef) {R B B' : Matrix d d ℂ}
    (hB : buresJ σ B = R) (hB' : buresJ σ B' = R) : B = B' := by
  have h2 : buresJ σ (B - B') = 0 := by rw [buresJ_sub, hB, hB', sub_self]
  exact sub_eq_zero.mp (buresJ_inj hσ h2)

lemma buresJ_conjT {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) (B : Matrix d d ℂ) :
    buresJ σ Bᴴ = (buresJ σ B)ᴴ := by
  unfold buresJ
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hσ.eq]
  simp only [star_div₀, star_one, star_ofNat]
  rw [add_comm]

lemma buresJ_herm {σ : Matrix d d ℂ} (hσ : σ.PosDef) {R B : Matrix d d ℂ} (hR : R.IsHermitian)
    (hB : buresJ σ B = R) : B.IsHermitian := by
  have : buresJ σ Bᴴ = R := by rw [buresJ_conjT hσ.1, hB, hR.eq]
  exact buresJ_unique hσ this hB

lemma buresSqAt_eq {σ : Matrix d d ℂ} (hσ : σ.PosDef) {R B : Matrix d d ℂ} (hB : buresJ σ B = R) :
    buresSqAt σ R = ENNReal.ofReal (R * B).trace.re := by
  unfold buresSqAt
  apply le_antisymm
  · exact iInf₂_le B hB
  · refine le_iInf₂ (fun B' hB' => ?_)
    rw [buresJ_unique hσ hB' hB]

/-- `Tr(R B) = Tr(B σ B) + τ Tr(B B)` when `J_{σ + τ}(B) = R`. -/
lemma trace_RB {σ R B : Matrix d d ℂ} (τ : ℝ) (hB : buresJ (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) B = R) :
    (R * B).trace = (B * σ * B).trace + (τ : ℂ) * (B * B).trace := by
  rw [← hB]
  unfold buresJ
  have h1 : (σ * B * B).trace = (B * σ * B).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul, smul_add, h1]
  ring


lemma posDef_shift {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) {τ : ℝ} (hτ : 0 < τ) :
    (σ + (τ : ℂ) • (1 : Matrix d d ℂ)).PosDef :=
  Matrix.PosDef.posSemidef_add hσ (Matrix.PosDef.one.smul (by exact_mod_cast hτ))

lemma re_trace_BσB_nonneg {σ B : Matrix d d ℂ} (hσ : σ.PosSemidef) (hB : B.IsHermitian) :
    0 ≤ (B * σ * B).trace.re := by
  have h := (hσ.conjTranspose_mul_mul_same B).trace_nonneg
  rw [hB.eq] at h
  exact (Complex.nonneg_iff.mp h).1

lemma re_trace_BB {B : Matrix d d ℂ} (hB : B.IsHermitian) :
    (B * B).trace.re = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  have := re_trace_conj_mul_self B
  rw [hB.eq] at this
  exact this


/-- General Bures bound: if `Tr(R B_τ) = Tr(W V B_τ)` for the solutions `B_τ`, and `V² ≤ λσ`
(tested against Hermitian `B`), then `‖R‖²_σ ≤ λ ‖W‖₂²`. -/
lemma bures_bound {σ R V W : Matrix d d ℂ} (hσ : σ.PosSemidef) (hR : R.IsHermitian)
    (hV : V.IsHermitian) (lam : ℝ)
    (hVσ : ∀ B : Matrix d d ℂ, B.IsHermitian →
      (B * (V * V) * B).trace.re ≤ lam * (B * σ * B).trace.re)
    (hP : ∀ τ : ℝ, 0 < τ → ∀ B, buresJ (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) B = R →
      (R * B).trace.re = (W * (V * B)).trace.re) :
    buresSq σ R ≤ ENNReal.ofReal (lam * WildeQIT.hsNorm W ^ 2) := by
  unfold buresSq
  refine iSup₂_le (fun τ hτ => ?_)
  obtain ⟨B, hB⟩ := buresJ_exists (posDef_shift hσ hτ) R
  rw [buresSqAt_eq (posDef_shift hσ hτ) hB]
  have hBh : B.IsHermitian := buresJ_herm (posDef_shift hσ hτ) hR hB
  have ht : (R * B).trace.re = (B * σ * B).trace.re + τ * (B * B).trace.re := by
    rw [trace_RB τ hB]; simp [Complex.add_re, Complex.mul_re]
  have h0 := re_trace_BσB_nonneg hσ hBh
  have hBB : 0 ≤ (B * B).trace.re := by rw [re_trace_BB hBh]; positivity
  have hle1 : (R * B).trace.re ≤ WildeQIT.hsNorm W * WildeQIT.hsNorm (V * B) := by
    rw [hP τ hτ B hB]; exact re_trace_mul_le W (V * B)
  have hVB : WildeQIT.hsNorm (V * B) ^ 2 = (B * (V * V) * B).trace.re := by
    unfold WildeQIT.hsNorm
    rw [Real.sq_sqrt (by rw [re_trace_conj_mul_self]; positivity)]
    rw [conjTranspose_mul, hBh.eq, hV.eq]
    simp only [Matrix.mul_assoc]
  have hle2 := hVσ B hBh
  have ha := hsNorm_nonneg W
  have hb := hsNorm_nonneg (V * B)
  rw [ENNReal.ofReal_le_ofReal_iff']
  by_cases hlam : lam ≤ 0
  · right
    have : WildeQIT.hsNorm (V * B) ^ 2 ≤ 0 := by
      rw [hVB]; nlinarith
    have hz : WildeQIT.hsNorm (V * B) = 0 := by nlinarith
    rw [hz, mul_zero] at hle1
    exact hle1
  · left
    push_neg at hlam
    set t := (R * B).trace.re with htdef
    set a := WildeQIT.hsNorm W
    set b := WildeQIT.hsNorm (V * B)
    have hτB : 0 ≤ τ * (B * B).trace.re := mul_nonneg hτ.le hBB
    have ht0 : 0 ≤ t := by linarith
    have hl : 0 ≤ lam * (τ * (B * B).trace.re) := mul_nonneg hlam.le hτB
    have h3 : b ^ 2 ≤ lam * t := by
      rw [hVB, ht]; nlinarith
    have h4 : t * t ≤ lam * a ^ 2 * t := by
      calc t * t ≤ (a * b) * (a * b) := mul_self_le_mul_self ht0 hle1
        _ = a ^ 2 * b ^ 2 := by ring
        _ ≤ a ^ 2 * (lam * t) := by gcongr
        _ = lam * a ^ 2 * t := by ring
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_right h4 h

/-- `Re Tr(R B) = Re Tr(W V B)` when `R = Re(W V)` and `B`, `V` are Hermitian. -/
lemma re_trace_ReWV {W V B : Matrix d d ℂ} (hV : V.IsHermitian) (hB : B.IsHermitian) :
    (((1 / 2 : ℂ) • (W * V + (W * V)ᴴ)) * B).trace.re = (W * (V * B)).trace.re := by
  have hc : ((W * V)ᴴ * B).trace = star ((W * (V * B)).trace) := by
    rw [← trace_conjTranspose]
    simp only [conjTranspose_mul, hB.eq, hV.eq]
    rw [Matrix.trace_mul_comm (V * Wᴴ) B, Matrix.mul_assoc]
  rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add, hc]
  simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re,
    Complex.add_im, Complex.conj_im]
  norm_num
  rw [Matrix.mul_assoc]
  ring


/-- Polar unitary: `Tr(√ρ U √ρ') = ‖√ρ √ρ'‖₁`. -/
lemma polar (ρ ρ' : Matrix d d ℂ) : ∃ U : Matrix d d ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    (CFC.sqrt ρ * U * CFC.sqrt ρ').trace = (WildeQIT.traceNorm (CFC.sqrt ρ * CFC.sqrt ρ') : ℂ) := by
  set S := CFC.sqrt ρ
  set T := CFC.sqrt ρ'
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1
  have hT : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')).1
  obtain ⟨U₀, hU₀, hf⟩ := (BenyOreshkov.AQEC.traceNorm_dual (S * T)).1.1
  set z := (S * T * U₀).trace with hz
  have hU1 : U₀ * U₀ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hU₀
    simpa [Matrix.star_eq_conjTranspose] using this
  have hU2 : U₀ᴴ * U₀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU₀
    simpa [Matrix.star_eq_conjTranspose] using this
  -- `Tr(S U₀† T) = conj z`
  have hconj : (S * U₀ᴴ * T).trace = star z := by
    calc (S * U₀ᴴ * T).trace = (U₀ᴴ * T * S).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((S * T * U₀)ᴴ).trace := by
          rw [conjTranspose_mul, conjTranspose_mul, hS.eq, hT.eq, Matrix.mul_assoc]
      _ = star z := by rw [trace_conjTranspose]
  have hzz : star z * z = ((‖z‖ : ℂ)) ^ 2 := by rw [Complex.star_def, Complex.conj_mul']
  by_cases hz0 : z = 0
  · refine ⟨U₀ᴴ, ?_, ?_, ?_⟩
    · rw [conjTranspose_conjTranspose]; exact hU1
    · rw [conjTranspose_conjTranspose]; exact hU2
    · rw [hconj, hf, hz0, star_zero, norm_zero]; simp
  · set c : ℂ := z / (‖z‖ : ℂ) with hc
    have hnz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz0)
    have hsc : star c = star z / (‖z‖ : ℂ) := by
      rw [hc, star_div₀]; simp
    have hcc : star c * c = 1 := by
      rw [hsc, hc, div_mul_div_comm, hzz]
      field_simp
    have hcc' : c * star c = 1 := by rw [mul_comm]; exact hcc
    refine ⟨c • U₀ᴴ, ?_, ?_, ?_⟩
    · rw [conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hU1, hcc, one_smul]
    · rw [conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hU2, hcc', one_smul]
    · rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, hconj, hf, smul_eq_mul, hc]
      rw [div_mul_eq_mul_div, mul_comm z (star z), hzz]
      field_simp


lemma traceNorm_nonneg' (M : Matrix d d ℂ) : 0 ≤ WildeQIT.traceNorm M := by
  unfold WildeQIT.traceNorm
  have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᴴ * M))).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

lemma trace_re_nonneg {ρ : Matrix d d ℂ} (h : ρ.PosSemidef) : 0 ≤ ρ.trace.re :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

/-- The construction in the proof of Lemma 5 (A16)–(A22). -/
lemma core (ρ ρ' : Matrix d d ℂ) (hρ : IsSubnorm ρ) (hρ' : IsSubnorm ρ') :
    ∃ W Q : Matrix d d ℂ, Q.PosSemidef ∧
      ρ - Q = (1 / 2 : ℂ) • (W * CFC.sqrt ρ' + (W * CFC.sqrt ρ')ᴴ) ∧
      Q.trace.re ≤ 1 - genFidelity ρ ρ' ^ 2 ∧
      WildeQIT.hsNorm W ^ 2 ≤ genFidelity ρ ρ' ^ 2 * (4 - 3 * genFidelity ρ ρ' ^ 2) := by
  set S := CFC.sqrt ρ with hSdef
  set T := CFC.sqrt ρ' with hTdef
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')
  have hSS : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
  have hTT : T * T = ρ' := CFC.sqrt_mul_sqrt_self ρ' hρ'.1.nonneg
  obtain ⟨U, hUU, hUU', htr⟩ := polar ρ ρ'
  set f := WildeQIT.traceNorm (S * T) with hfdef
  set a := ρ.trace.re with hadef
  set b := ρ'.trace.re with hbdef
  have hf0 : 0 ≤ f := traceNorm_nonneg' _
  have ha0 : 0 ≤ a := trace_re_nonneg hρ.1
  have hb0 : 0 ≤ b := trace_re_nonneg hρ'.1
  have ha1 : a ≤ 1 := hρ.2
  have hb1 : b ≤ 1 := hρ'.2
  set p := Real.sqrt (1 - a) with hpdef
  set q := Real.sqrt (1 - b) with hqdef
  have hp2 : p ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hg : genFidelity ρ ρ' = f + p * q := by
    unfold genFidelity
    rw [Real.sqrt_mul (by linarith)]
  set g := genFidelity ρ ρ' with hgdef
  -- traces of the cross terms
  have hSUT : (S * U * T).trace = (f : ℂ) := htr
  have hTUS : (T * Uᴴ * S).trace = (f : ℂ) := by
    have : (T * Uᴴ * S) = (S * U * T)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, hS.1.eq, hT.1.eq, Matrix.mul_assoc]
    rw [this, trace_conjTranspose, hSUT]; simp
  set Q := (S - (g : ℂ) • (U * T))ᴴ * (S - (g : ℂ) • (U * T)) with hQdef
  set W := ((2 * g : ℝ) : ℂ) • (S * U) - ((g ^ 2 : ℝ) : ℂ) • T with hWdef
  have hQ : Q = ρ - (g : ℂ) • (S * U * T) - (g : ℂ) • (T * Uᴴ * S) + ((g ^ 2 : ℝ) : ℂ) • ρ' := by
    have hTUUT : T * Uᴴ * (U * T) = ρ' := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, hTT]
    rw [hQdef, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, hS.1.eq, hT.1.eq]
    simp only [Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, hSS, hTUUT, Matrix.mul_assoc]
    push_cast
    rw [show (g : ℂ) * g = (g : ℂ) ^ 2 by ring]
    abel
  have hRW : ρ - Q = (1 / 2 : ℂ) • (W * T + (W * T)ᴴ) := by
    rw [hQ, hWdef]
    simp only [Matrix.sub_mul, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
      hS.1.eq, hT.1.eq, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_assoc]
    push_cast
    rw [← hTT]
    module
  refine ⟨W, Q, Matrix.posSemidef_conjTranspose_mul_self _, hRW, ?_, ?_⟩
  · -- `Tr Q = a − 2 g f + g² b ≤ 1 − g²`
    have htrQ : Q.trace.re = a - 2 * g * f + g ^ 2 * b := by
      rw [hQ]
      simp only [trace_add, trace_sub, trace_smul, smul_eq_mul, hSUT, hTUS, Complex.add_re,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hadef, hbdef]
      ring
    rw [htrQ, hg]
    nlinarith [sq_nonneg (p - (f + p * q) * q)]
  · -- `‖W‖₂² = 4g²a − 4g³f + g⁴b ≤ g²(4 − 3g²)`
    have hW2 : WildeQIT.hsNorm W ^ 2 = 4 * g ^ 2 * a - 4 * g ^ 3 * f + g ^ 4 * b := by
      unfold WildeQIT.hsNorm
      rw [Real.sq_sqrt (by rw [LQ5.re_trace_conj_mul_self]; positivity)]
      have hTSU : (T * (S * U)).trace = (f : ℂ) := by
        rw [Matrix.trace_mul_comm]; exact hSUT
      have hUST : (Uᴴ * (S * T)).trace = (f : ℂ) := by
        have : Uᴴ * (S * T) = (T * (S * U))ᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul, hS.1.eq, hT.1.eq, Matrix.mul_assoc]
        rw [this, trace_conjTranspose, hTSU]; simp
      have hUρU : (Uᴴ * (S * (S * U))).trace = ρ.trace := by
        rw [← Matrix.mul_assoc S S U, hSS, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU',
          Matrix.mul_one]
      rw [hWdef]
      simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, hS.1.eq, hT.1.eq,
        Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, trace_sub, trace_smul, smul_eq_mul, Matrix.mul_assoc,
        hTT, hTSU, hUST, hUρU]
      rw [← hTT]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hadef,
        hbdef]
      rw [hTT]
      ring
    rw [hW2, hg]
    have ha' : a = 1 - p ^ 2 := by linarith
    have hb' : b = 1 - q ^ 2 := by linarith
    rw [ha', hb']
    nlinarith [mul_nonneg (sq_nonneg (f + p * q)) (sq_nonneg (2 * p - (f + p * q) * q))]


lemma traceNorm_psd {Q : Matrix d d ℂ} (hQ : Q.PosSemidef) : WildeQIT.traceNorm Q = Q.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hQ.1.eq, CFC.sqrt_mul_self Q hQ.nonneg]

lemma loewner_trace {ρ' σ : Matrix d d ℂ} {lam : ℝ} (h : ρ' ≤ (lam : ℂ) • σ) (B : Matrix d d ℂ)
    (hB : B.IsHermitian) : (B * ρ' * B).trace.re ≤ lam * (B * σ * B).trace.re := by
  have hpsd : ((lam : ℂ) • σ - ρ').PosSemidef := Matrix.le_iff.mp h
  have h2 := (hpsd.conjTranspose_mul_mul_same B).trace_nonneg
  rw [hB.eq] at h2
  have h3 := (Complex.nonneg_iff.mp h2).1
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re] at h3
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h3
  linarith

/-- Lemma 5 (i), with the extra information needed for the CQ clause. -/
lemma part_i_strong (ρ ρ' σ : Matrix d d ℂ) (lam : ℝ) (hρ : IsSubnorm ρ) (hρ' : IsSubnorm ρ')
    (hσ : σ.PosSemidef) (hle : ρ' ≤ (lam : ℂ) • σ) :
    ∃ W Q : Matrix d d ℂ, Q.PosSemidef ∧
      ρ - Q = (1 / 2 : ℂ) • (W * CFC.sqrt ρ' + (W * CFC.sqrt ρ')ᴴ) ∧
      Q.trace.re ≤ 1 - genFidelity ρ ρ' ^ 2 ∧
      ENNReal.ofReal (lam * WildeQIT.hsNorm W ^ 2) ≤
        ENNReal.ofReal (lam * genFidelity ρ ρ' ^ 2 * (4 - 3 * genFidelity ρ ρ' ^ 2)) := by
  obtain ⟨W, Q, hQ, hRW, htr, hW⟩ := core ρ ρ' hρ hρ'
  refine ⟨W, Q, hQ, hRW, htr, ?_⟩
  by_cases hlam : 0 ≤ lam
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hW hlam
  · push_neg at hlam
    rw [ENNReal.ofReal_of_nonpos (by nlinarith [sq_nonneg (WildeQIT.hsNorm W)])]
    simp

lemma bures_of_core {ρ' σ W R : Matrix d d ℂ} (lam : ℝ) (hρ' : ρ'.PosSemidef) (hσ : σ.PosSemidef)
    (hle : ρ' ≤ (lam : ℂ) • σ) (hR : R.IsHermitian)
    (hP : ∀ τ : ℝ, 0 < τ → ∀ B, buresJ (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) B = R →
      (R * B).trace.re = (W * (CFC.sqrt ρ' * B)).trace.re) :
    buresSq σ R ≤ ENNReal.ofReal (lam * WildeQIT.hsNorm W ^ 2) := by
  have hT : (CFC.sqrt ρ').PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')
  have hTT : CFC.sqrt ρ' * CFC.sqrt ρ' = ρ' := CFC.sqrt_mul_sqrt_self ρ' hρ'.nonneg
  refine bures_bound hσ hR hT.1 lam (fun B hB => ?_) hP
  rw [hTT]
  exact loewner_trace hle B hB


section CQ

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

/-- The diagonal blocks of a matrix on `X × E`. -/
def blk (M : Matrix (X × E) (X × E) ℂ) : X → Matrix E E ℂ := fun x i j => M (x, i) (x, j)

/-- Pinching onto the blocks. -/
def pinch (M : Matrix (X × E) (X × E) ℂ) : Matrix (X × E) (X × E) ℂ := cqOp (blk M)

lemma cqOp_apply (A : X → Matrix E E ℂ) (p q : X × E) :
    cqOp A p q = if p.1 = q.1 then A p.1 p.2 q.2 else 0 := rfl

lemma pinch_apply (M : Matrix (X × E) (X × E) ℂ) (p q : X × E) :
    pinch M p q = if p.1 = q.1 then M (p.1, p.2) (p.1, q.2) else 0 := rfl

lemma pinch_cqOp (A : X → Matrix E E ℂ) : pinch (cqOp A) = cqOp A := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [pinch_apply, cqOp_apply]
  split_ifs with h <;> simp_all

lemma pinch_add (A B : Matrix (X × E) (X × E) ℂ) : pinch (A + B) = pinch A + pinch B := by
  ext p q; simp only [pinch_apply, Matrix.add_apply]; split_ifs <;> simp

lemma pinch_sub (A B : Matrix (X × E) (X × E) ℂ) : pinch (A - B) = pinch A - pinch B := by
  ext p q; simp only [pinch_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma pinch_smul (c : ℂ) (A : Matrix (X × E) (X × E) ℂ) : pinch (c • A) = c • pinch A := by
  ext p q; simp only [pinch_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma pinch_conjT (A : Matrix (X × E) (X × E) ℂ) : pinch Aᴴ = (pinch A)ᴴ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [pinch_apply, conjTranspose_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

lemma pinch_pinch (A : Matrix (X × E) (X × E) ℂ) : pinch (pinch A) = pinch A := pinch_cqOp _

lemma pinch_mul_cq (M : Matrix (X × E) (X × E) ℂ) (C : X → Matrix E E ℂ) :
    pinch (M * cqOp C) = pinch M * cqOp C := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [pinch_apply, mul_apply, cqOp_apply, Fintype.sum_prod_type]
  by_cases h : x = y
  · subst h
    simp only [if_true]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [hx', Ne.symm hx']
    · simp
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero (fun x' _ => Finset.sum_eq_zero (fun e _ => ?_))
    by_cases h1 : x = x'
    · subst h1; simp [h]
    · simp [h1]

lemma cq_mul_pinch (M : Matrix (X × E) (X × E) ℂ) (C : X → Matrix E E ℂ) :
    pinch (cqOp C * M) = cqOp C * pinch M := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [pinch_apply, mul_apply, cqOp_apply, Fintype.sum_prod_type]
  by_cases h : x = y
  · subst h
    simp only [if_true]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [hx', Ne.symm hx']
    · simp
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero (fun x' _ => Finset.sum_eq_zero (fun e _ => ?_))
    by_cases h1 : x = x'
    · subst h1; simp [h]
    · simp [h1]

lemma trace_pinch (M : Matrix (X × E) (X × E) ℂ) : (pinch M).trace = M.trace := by
  simp only [trace, diag, pinch_apply, if_true]

lemma trace_pinch_mul (A B : Matrix (X × E) (X × E) ℂ) :
    (pinch A * B).trace = (A * pinch B).trace := by
  simp only [trace, diag, mul_apply, pinch_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ => ?_))
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

lemma one_eq_cqOp : (1 : Matrix (X × E) (X × E) ℂ) = cqOp (fun _ => 1) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [cqOp_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

lemma cqOp_add (A B : X → Matrix E E ℂ) : cqOp A + cqOp B = cqOp (fun x => A x + B x) := by
  ext p q; simp only [Matrix.add_apply, cqOp_apply]; split_ifs <;> simp

lemma cqOp_smul (c : ℂ) (A : X → Matrix E E ℂ) : c • cqOp A = cqOp (fun x => c • A x) := by
  ext p q; simp only [Matrix.smul_apply, cqOp_apply, smul_eq_mul]; split_ifs <;> simp

lemma cqOp_mul (A B : X → Matrix E E ℂ) : cqOp A * cqOp B = cqOp (fun x => A x * B x) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [mul_apply, cqOp_apply, Fintype.sum_prod_type]
  by_cases h : x = y
  · subst h
    simp only [if_true]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [Ne.symm hx']
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun x' _ => Finset.sum_eq_zero (fun e _ => ?_))
    by_cases h1 : x = x'
    · subst h1; simp [h]
    · simp [h1]

lemma cqOp_conjT (A : X → Matrix E E ℂ) : (cqOp A)ᴴ = cqOp (fun x => (A x)ᴴ) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [conjTranspose_apply, cqOp_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma cqOp_psd {A : X → Matrix E E ℂ} (hA : ∀ x, (A x).PosSemidef) : (cqOp A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
  · rw [Matrix.IsHermitian, cqOp_conjT]
    congr 1; funext x; exact (hA x).1.eq
  · have : star v ⬝ᵥ (cqOp A *ᵥ v) = ∑ x, star (fun e => v (x, e)) ⬝ᵥ (A x *ᵥ fun e => v (x, e)) := by
      simp only [dotProduct, mulVec, cqOp_apply, Fintype.sum_prod_type, Pi.star_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ => ?_))
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [Ne.symm hx']
      · simp
    rw [this]
    exact Finset.sum_nonneg (fun x _ => (hA x).dotProduct_mulVec_nonneg _)

lemma blk_psd {M : Matrix (X × E) (X × E) ℂ} (hM : M.PosSemidef) (x : X) : (blk M x).PosSemidef :=
  hM.submatrix (fun e => (x, e))

lemma pinch_psd {M : Matrix (X × E) (X × E) ℂ} (hM : M.PosSemidef) : (pinch M).PosSemidef :=
  cqOp_psd (blk_psd hM)

lemma pinch_herm {M : Matrix (X × E) (X × E) ℂ} (hM : M.IsHermitian) : (pinch M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← pinch_conjT, hM.eq]

lemma hsNorm_pinch_le (W : Matrix (X × E) (X × E) ℂ) :
    WildeQIT.hsNorm (pinch W) ^ 2 ≤ WildeQIT.hsNorm W ^ 2 := by
  rw [hsNorm_sq, hsNorm_sq]
  refine Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => ?_))
  obtain ⟨x, i⟩ := p
  obtain ⟨y, j⟩ := q
  rw [pinch_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, if_false, norm_zero]
    norm_num

lemma sqrt_cqOp {A : X → Matrix E E ℂ} (hA : ∀ x, (A x).PosSemidef) :
    CFC.sqrt (cqOp A) = cqOp (fun x => CFC.sqrt (A x)) := by
  apply CFC.sqrt_unique
  · rw [cqOp_mul]
    congr 1; funext x
    exact CFC.sqrt_mul_sqrt_self (A x) (hA x).nonneg
  · exact (cqOp_psd (fun x => Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A x)))).nonneg


lemma blk_cqOp (A : X → Matrix E E ℂ) : blk (cqOp A) = A := by
  funext x; ext i j; simp [blk, cqOp_apply]

lemma buresJ_pinch {C : X → Matrix E E ℂ} (B : Matrix (X × E) (X × E) ℂ) :
    buresJ (cqOp C) (pinch B) = pinch (buresJ (cqOp C) B) := by
  unfold buresJ
  rw [pinch_smul, pinch_add, pinch_mul_cq, cq_mul_pinch]

lemma part_ii (ρb : X → Matrix E E ℂ) (ρ' σ : Matrix (X × E) (X × E) ℂ) (lam : ℝ)
    (hρ : IsSubnormCQ ρb) (hρ' : IsSubnorm ρ') (hσ : σ.PosSemidef) (hle : ρ' ≤ (lam : ℂ) • σ)
    (hcq : (∃ ρ'b : X → Matrix E E ℂ, ρ' = cqOp ρ'b) ∨ (∃ σb : X → Matrix E E ℂ, σ = cqOp σb)) :
    ∃ R : X → Matrix E E ℂ, (cqOp R).IsHermitian ∧ cqOp R ≤ cqOp ρb ∧
      WildeQIT.traceNorm (cqOp ρb - cqOp R) = (cqOp ρb - cqOp R).trace.re ∧
      (cqOp ρb - cqOp R).trace.re ≤ 1 - genFidelity (cqOp ρb) ρ' ^ 2 ∧
      buresSq σ (cqOp R) ≤
        ENNReal.ofReal (lam * genFidelity (cqOp ρb) ρ' ^ 2 *
          (4 - 3 * genFidelity (cqOp ρb) ρ' ^ 2)) := by
  set ρ := cqOp ρb with hρdef
  have hρS : IsSubnorm ρ := ⟨cqOp_psd hρ.1, hρ.2⟩
  obtain ⟨W, Q, hQ, hRW, htr, hWb⟩ := part_i_strong ρ ρ' σ lam hρS hρ' hσ hle
  set T := CFC.sqrt ρ' with hTdef
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')
  have hR0h : (ρ - Q).IsHermitian := hρS.1.1.sub hQ.1
  refine ⟨blk (ρ - Q), ?_, ?_, ?_, ?_, ?_⟩
  · exact pinch_herm hR0h
  · rw [Matrix.le_iff]
    have : cqOp ρb - cqOp (blk (ρ - Q)) = pinch Q := by
      show ρ - pinch (ρ - Q) = pinch Q
      rw [pinch_sub, hρdef, pinch_cqOp]; abel
    rw [this]; exact pinch_psd hQ
  · have : cqOp ρb - cqOp (blk (ρ - Q)) = pinch Q := by
      show ρ - pinch (ρ - Q) = pinch Q
      rw [pinch_sub, hρdef, pinch_cqOp]; abel
    rw [this]; exact traceNorm_psd (pinch_psd hQ)
  · have : cqOp ρb - cqOp (blk (ρ - Q)) = pinch Q := by
      show ρ - pinch (ρ - Q) = pinch Q
      rw [pinch_sub, hρdef, pinch_cqOp]; abel
    rw [this, trace_pinch]; exact htr
  · refine le_trans ?_ hWb
    show buresSq σ (pinch (ρ - Q)) ≤ ENNReal.ofReal (lam * WildeQIT.hsNorm W ^ 2)
    rcases hcq with ⟨ρ'b, hρ'b⟩ | ⟨σb, hσb⟩
    · -- `ρ'` classical–quantum: `√ρ'` is block diagonal
      have hblk : ∀ x, (ρ'b x).PosSemidef := by
        intro x
        have := blk_psd hρ'.1 x
        rwa [hρ'b, blk_cqOp] at this
      have hTcq : T = cqOp (fun x => CFC.sqrt (ρ'b x)) := by
        rw [hTdef, hρ'b, sqrt_cqOp hblk]
      have hpin : pinch (ρ - Q) = (1 / 2 : ℂ) • (pinch W * T + (pinch W * T)ᴴ) := by
        rw [hRW, pinch_smul, pinch_add, pinch_conjT, hTcq, pinch_mul_cq]
      have hb := bures_of_core (W := pinch W) lam hρ'.1 hσ hle (pinch_herm hR0h)
        (fun τ hτ B hB => by
          have hBh := buresJ_herm (posDef_shift hσ hτ) (pinch_herm hR0h) hB
          rw [hpin]
          exact re_trace_ReWV hT.1 hBh)
      refine hb.trans ?_
      by_cases hlam : 0 ≤ lam
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsNorm_pinch_le W) hlam)
      · push_neg at hlam
        rw [ENNReal.ofReal_of_nonpos (by nlinarith [sq_nonneg (WildeQIT.hsNorm (pinch W))])]
        simp
    · -- `σ` classical–quantum: the solutions `B_τ` are block diagonal
      refine bures_of_core (W := W) lam hρ'.1 hσ hle (pinch_herm hR0h) (fun τ hτ B hB => ?_)
      have hBh := buresJ_herm (posDef_shift hσ hτ) (pinch_herm hR0h) hB
      have hστ : σ + (τ : ℂ) • (1 : Matrix (X × E) (X × E) ℂ) =
          cqOp (fun x => σb x + (τ : ℂ) • (1 : Matrix E E ℂ)) := by
        rw [hσb, one_eq_cqOp, cqOp_smul, cqOp_add]
      have hBp : pinch B = B := by
        apply buresJ_unique (posDef_shift hσ hτ) _ hB
        rw [hστ, buresJ_pinch, ← hστ, hB, pinch_pinch]
      rw [trace_pinch_mul, hBp, hRW]
      exact re_trace_ReWV hT.1 hBh

end CQ

end LQ5

/-- **Lemma 5** (Hermitian approximation of purified distance; arXiv:2609.38306v1, p. 17;
corrected CQ clause). Let `ρ, ρ'` be subnormalised with generalised root fidelity
`g = F(ρ, ρ')` (so `P(ρ, ρ') = √(1 − g²)`), and let `σ ≥ 0` and `λ` satisfy `ρ' ≤ λσ`.

(i) There is a Hermitian `R ≤ ρ` with `‖ρ − R‖₁ = Tr(ρ − R) ≤ 1 − g²` and
`‖R‖²_σ ≤ λ g² (4 − 3g²)` (A15).

(ii) (CQ clause, corrected) If `ρ` is classical–quantum on `X × E` **and `ρ'` or `σ` is
classical–quantum (block diagonal in `X`)**, `R` can be taken classical–quantum too. -/
theorem solution :
    (∀ {d : Type} [Fintype d] [DecidableEq d] (ρ ρ' σ : Matrix d d ℂ) (lam : ℝ),
      IsSubnorm ρ → IsSubnorm ρ' → σ.PosSemidef → ρ' ≤ (lam : ℂ) • σ →
      ∃ R : Matrix d d ℂ, R.IsHermitian ∧ R ≤ ρ ∧
        WildeQIT.traceNorm (ρ - R) = (ρ - R).trace.re ∧
        (ρ - R).trace.re ≤ 1 - genFidelity ρ ρ' ^ 2 ∧
        buresSq σ R ≤
          ENNReal.ofReal (lam * genFidelity ρ ρ' ^ 2 * (4 - 3 * genFidelity ρ ρ' ^ 2))) ∧
    (∀ {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
      (ρ : X → Matrix E E ℂ) (ρ' σ : Matrix (X × E) (X × E) ℂ) (lam : ℝ),
      IsSubnormCQ ρ → IsSubnorm ρ' → σ.PosSemidef → ρ' ≤ (lam : ℂ) • σ →
      ((∃ ρ'b : X → Matrix E E ℂ, ρ' = cqOp ρ'b) ∨ (∃ σb : X → Matrix E E ℂ, σ = cqOp σb)) →
      ∃ R : X → Matrix E E ℂ, (cqOp R).IsHermitian ∧ cqOp R ≤ cqOp ρ ∧
        WildeQIT.traceNorm (cqOp ρ - cqOp R) = (cqOp ρ - cqOp R).trace.re ∧
        (cqOp ρ - cqOp R).trace.re ≤ 1 - genFidelity (cqOp ρ) ρ' ^ 2 ∧
        buresSq σ (cqOp R) ≤
          ENNReal.ofReal (lam * genFidelity (cqOp ρ) ρ' ^ 2 *
            (4 - 3 * genFidelity (cqOp ρ) ρ' ^ 2))) := by
  refine ⟨fun ρ ρ' σ lam hρ hρ' hσ hle => ?_,
    fun ρ ρ' σ lam hρ hρ' hσ hle hcq => LQ5.part_ii ρ ρ' σ lam hρ hρ' hσ hle hcq⟩
  obtain ⟨W, Q, hQ, hRW, htr, hWb⟩ := LQ5.part_i_strong ρ ρ' σ lam hρ hρ' hσ hle
  have hR0h : (ρ - Q).IsHermitian := hρ.1.1.sub hQ.1
  have hT : (CFC.sqrt ρ').PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ')
  have hsub : ρ - (ρ - Q) = Q := sub_sub_cancel ρ Q
  refine ⟨ρ - Q, hR0h, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.le_iff, hsub]; exact hQ
  · rw [hsub]; exact LQ5.traceNorm_psd hQ
  · rw [hsub]; exact htr
  · refine le_trans ?_ hWb
    refine LQ5.bures_of_core lam hρ'.1 hσ hle hR0h (fun τ hτ B hB => ?_)
    have hBh := LQ5.buresJ_herm (LQ5.posDef_shift hσ hτ) hR0h hB
    rw [hRW]
    exact LQ5.re_trace_ReWV hT.1 hBh
