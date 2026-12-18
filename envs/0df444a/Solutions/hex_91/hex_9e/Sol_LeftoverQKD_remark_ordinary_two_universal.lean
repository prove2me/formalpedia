-- Prove2me | solution 1 for LeftoverQKD.remark_ordinary_two_universal
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:10:43.312683+00:00
-- url     : https://prove2.me/submissions/34c0a3da-bf8a-483c-8bb2-c799e176eb2e

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_81.hex_52.Def_WildeQIT_hsNorm
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence
import Definitions.hex_4b.hex_6c.Def_LeftoverQKD_Hashing
import Theorems.hex_96.hex_73.Thm_LeftoverQKD_lemma_5
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder ENNReal Kronecker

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

namespace LQT1

open LQ5

lemma kappa_pos (ε : ℝ) (hε : 0 ≤ ε) : 0 < kappa ε := by
  unfold kappa
  split_ifs with h
  · have h3 : ε ^ 2 ≤ 1 / 3 := by
      have hs : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc ε ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by gcongr
        _ = 1 / 3 := hs
    have : 0 < 1 - ε ^ 2 := by linarith
    positivity
  · norm_num

lemma kappa_le (ε : ℝ) : kappa ε ≤ 4 / 3 := by
  unfold kappa
  split_ifs
  · nlinarith [sq_nonneg (ε ^ 2 - 1 / 3)]
  · exact le_refl _

lemma kappa_bound (ε x : ℝ) (hε : 0 ≤ ε) (hx : 1 - ε ^ 2 ≤ x) : x * (4 - 3 * x) ≤ kappa ε := by
  unfold kappa
  split_ifs with h
  · have h3 : ε ^ 2 ≤ 1 / 3 := by
      have hs : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc ε ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by gcongr
        _ = 1 / 3 := hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show (0 : ℝ) ≤ 3 * x + 3 * (1 - ε ^ 2) - 4 by nlinarith)]
  · nlinarith [sq_nonneg (x - 2 / 3)]

lemma ereal_coe_aux (y c : ℝ) : -(y : EReal) + (c : EReal) = ((-y + c : ℝ) : EReal) := by
  rw [EReal.coe_add, EReal.coe_neg]

lemma ereal_aux (I : EReal) (c : ℝ) (A : Set EReal) (h : ∀ y ∈ A, I ≤ -y + c) :
    I ≤ -sSup A + c := by
  induction I using EReal.rec with
  | bot => exact bot_le
  | top =>
    have hA : ∀ y ∈ A, y = ⊥ := by
      intro y hy
      have h1 := h y hy
      revert h1
      induction y using EReal.rec with
      | bot => intro _; rfl
      | top => intro h1; rw [EReal.neg_top, EReal.bot_add] at h1; exact absurd h1 (by simp)
      | coe y =>
        intro h1
        rw [ereal_coe_aux] at h1
        exact absurd h1 (not_le.mpr (EReal.coe_lt_top _))
    rw [sSup_eq_bot.mpr hA, EReal.neg_bot, EReal.top_add_coe]
  | coe i =>
    have hA : ∀ y ∈ A, y ≤ ((c - i : ℝ) : EReal) := by
      intro y hy
      have h1 := h y hy
      revert h1
      induction y using EReal.rec with
      | bot => intro _; exact bot_le
      | top =>
        intro h1
        rw [EReal.neg_top, EReal.bot_add] at h1
        exact absurd h1 (not_le.mpr (EReal.bot_lt_coe i))
      | coe y =>
        intro h1
        rw [ereal_coe_aux, EReal.coe_le_coe_iff] at h1
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hs : sSup A ≤ ((c - i : ℝ) : EReal) := sSup_le hA
    revert hs
    generalize sSup A = z
    induction z using EReal.rec with
    | bot => intro _; rw [EReal.neg_bot, EReal.top_add_coe]; exact le_top
    | top => intro hs; exact absurd hs (not_le.mpr (EReal.coe_lt_top _))
    | coe z =>
      intro hs
      rw [EReal.coe_le_coe_iff] at hs
      rw [ereal_coe_aux, EReal.coe_le_coe_iff]
      linarith




section TN

variable {d : Type} [Fintype d] [DecidableEq d]

lemma tn_add_le (A B : Matrix d d ℂ) :
    WildeQIT.traceNorm (A + B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
  obtain ⟨U, hU, hval⟩ := (BenyOreshkov.AQEC.traceNorm_dual (A + B)).1.1
  have hUU : Uᴴ * U ≤ 1 := by
    have : Uᴴ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp hU
      rwa [Matrix.star_eq_conjTranspose] at this
    rw [this]
  have h1 := (BenyOreshkov.AQEC.traceNorm_dual A).2 U hUU
  have h2 := (BenyOreshkov.AQEC.traceNorm_dual B).2 U hUU
  rw [hval, Matrix.add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma tn_neg (A : Matrix d d ℂ) : WildeQIT.traceNorm (-A) = WildeQIT.traceNorm A := by
  unfold WildeQIT.traceNorm
  rw [conjTranspose_neg, neg_mul_neg]

lemma tn_sub_le (A B : Matrix d d ℂ) :
    WildeQIT.traceNorm (A - B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
  rw [sub_eq_add_neg]
  exact (tn_add_le A (-B)).trans (by rw [tn_neg])

/-- Cauchy–Schwarz between the trace norm and the Bures seminorm. -/
lemma tn_cs {τ X B : Matrix d d ℂ} (hτ : τ.PosSemidef) (hB : B.IsHermitian)
    (hJ : buresJ τ B = X) :
    WildeQIT.traceNorm X ^ 2 ≤ τ.trace.re * (X * B).trace.re := by
  obtain ⟨U, hU, hval⟩ := (BenyOreshkov.AQEC.traceNorm_dual X).1.1
  have hU1 : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hU2 : U * Uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  set c := (X * U).trace with hc
  -- rotate the phase
  have hrot : ∃ U' : Matrix d d ℂ, U'ᴴ * U' = 1 ∧ U' * U'ᴴ = 1 ∧
      ((X * U').trace.re = WildeQIT.traceNorm X) := by
    by_cases h0 : c = 0
    · refine ⟨U, hU1, hU2, ?_⟩
      rw [hval, ← hc, h0]; simp
    · set ω : ℂ := star c / (‖c‖ : ℂ) with hω
      have hcn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
      have hωω : star ω * ω = 1 := by
        rw [hω, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_div_comm, Complex.mul_conj', div_eq_one_iff_eq (mul_ne_zero hcn hcn)]
        ring
      refine ⟨ω • U, ?_, ?_, ?_⟩
      · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU1, hωω, one_smul]
      · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU2, mul_comm, hωω,
          one_smul]
      · rw [Matrix.mul_smul, trace_smul, ← hc, hval, smul_eq_mul, hω]
        have e : star c / (‖c‖ : ℂ) * c = ((‖c‖ : ℝ) : ℂ) := by
          rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', div_eq_iff hcn]
          ring
        rw [e, Complex.ofReal_re]
  obtain ⟨V, hV1, hV2, hVval⟩ := hrot
  set s := CFC.sqrt τ with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)
  have hss : s * s = τ := CFC.sqrt_mul_sqrt_self τ hτ.nonneg
  -- `Re Tr(XB) = Re Tr(BτB)`
  have hXB : (X * B).trace.re = (B * τ * B).trace.re := by
    rw [← hJ]
    unfold buresJ
    rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add]
    rw [show (τ * B * B).trace = (B * τ * B).trace by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]]
    simp only [smul_eq_mul]
    rw [show (1 / 2 : ℂ) * ((B * τ * B).trace + (B * τ * B).trace) = (B * τ * B).trace by ring]
  have hBτB : 0 ≤ (B * τ * B).trace.re := by
    have := (hτ.conjTranspose_mul_mul_same B).trace_nonneg
    rw [hB.eq] at this
    exact (Complex.nonneg_iff.mp this).1
  have hτtr : 0 ≤ τ.trace.re := (Complex.nonneg_iff.mp hτ.trace_nonneg).1
  have hsn : WildeQIT.hsNorm s = Real.sqrt τ.trace.re := by
    unfold WildeQIT.hsNorm; rw [hs.1.eq, hss]
  -- the two Cauchy–Schwarz estimates
  have e1 : (τ * B * V).trace.re ≤ Real.sqrt τ.trace.re * Real.sqrt (B * τ * B).trace.re := by
    have := re_trace_mul_le s (s * B * V)
    rw [← hsn]
    have hh : WildeQIT.hsNorm (s * B * V) = Real.sqrt (B * τ * B).trace.re := by
      unfold WildeQIT.hsNorm
      congr 1
      rw [conjTranspose_mul, conjTranspose_mul, hs.1.eq, hB.eq]
      rw [show Vᴴ * (B * s) * (s * B * V) = Vᴴ * (B * (s * s) * B * V) by simp only [Matrix.mul_assoc],
        hss, Matrix.trace_mul_comm, show B * τ * B * V * Vᴴ = B * τ * B * (V * Vᴴ) by
          simp only [Matrix.mul_assoc], hV2, Matrix.mul_one]
    rw [← hh]
    rw [show τ * B * V = s * (s * B * V) by rw [← hss]; simp only [Matrix.mul_assoc]]
    exact this
  have e2 : (B * τ * V).trace.re ≤ Real.sqrt τ.trace.re * Real.sqrt (B * τ * B).trace.re := by
    have := re_trace_mul_le s (V * B * s)
    rw [← hsn]
    have hh : WildeQIT.hsNorm (V * B * s) = Real.sqrt (B * τ * B).trace.re := by
      unfold WildeQIT.hsNorm
      congr 1
      rw [conjTranspose_mul, conjTranspose_mul, hs.1.eq, hB.eq]
      rw [show s * (B * Vᴴ) * (V * B * s) = s * (B * (Vᴴ * V) * B * s) by
          simp only [Matrix.mul_assoc],
        hV1, Matrix.mul_one, Matrix.trace_mul_comm, show B * B * s * s = B * (B * (s * s)) by
          simp only [Matrix.mul_assoc], hss, Matrix.trace_mul_comm]
    rw [← hh]
    have htr2 : (B * τ * V).trace = (s * (V * B * s)).trace := by
      rw [← hss, show B * (s * s) * V = (B * s) * (s * V) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [htr2]
    exact this
  have htn : WildeQIT.traceNorm X ≤ Real.sqrt τ.trace.re * Real.sqrt (B * τ * B).trace.re := by
    rw [← hVval, ← hJ]
    unfold buresJ
    rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add, smul_eq_mul]
    have : ((1 / 2 : ℂ) * ((τ * B * V).trace + (B * τ * V).trace)).re =
        (1 / 2) * ((τ * B * V).trace.re + (B * τ * V).trace.re) := by
      simp [Complex.mul_re]
    rw [this]
    linarith
  have hn0 : 0 ≤ WildeQIT.traceNorm X := traceNorm_nonneg' X
  calc WildeQIT.traceNorm X ^ 2
      ≤ (Real.sqrt τ.trace.re * Real.sqrt (B * τ * B).trace.re) ^ 2 := by
        exact pow_le_pow_left₀ hn0 htn 2
    _ = τ.trace.re * (X * B).trace.re := by
        rw [mul_pow, Real.sq_sqrt hτtr, Real.sq_sqrt hBτB, hXB]

end TN


section Hash

variable {X Z S E : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [Fintype E] [DecidableEq E]

/-- Coefficients of the centred hashed blocks. -/
noncomputable def cf (h : S → X → Z) (s : S) (z : Z) (x : X) : ℝ :=
  (if h s x = z then 1 else 0) - 1 / (Fintype.card Z : ℝ)

lemma centred_eq (R : X → Matrix E E ℂ) (h : S → X → Z) (s : S) (z : Z) :
    hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R =
      ∑ x, ((cf h s z x : ℝ) : ℂ) • R x := by
  unfold hashBlocks margE cf
  rw [Finset.sum_filter, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs <;> simp [sub_smul]

lemma sum_cf (h : S → X → Z) (s : S) (x x' : X) [Nonempty Z] :
    ∑ z, cf h s z x * cf h s z x' = (if h s x = h s x' then 1 else 0) - 1 / (Fintype.card Z : ℝ) := by
  unfold cf
  have hZ : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  field_simp
  ring

lemma quad_id [Nonempty Z] [Nonempty S] (R B : X → Matrix E E ℂ) (h : S → X → Z)
    (hH : IsTwoStarUniversal h) :
    (1 / (Fintype.card S : ℝ)) * ∑ s, ∑ z,
      ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
        (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re =
      (1 - 1 / (Fintype.card Z : ℝ)) * ∑ x, (R x * B x).trace.re := by
  simp_rw [centred_eq]
  have e1 : ∀ s z, ((∑ x, ((cf h s z x : ℝ) : ℂ) • R x) * (∑ x, ((cf h s z x : ℝ) : ℂ) • B x)).trace.re
      = ∑ x, ∑ x', cf h s z x * cf h s z x' * (R x * B x').trace.re := by
    intro s z
    rw [Finset.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  simp_rw [e1]
  -- swap the sums
  have e2 : ∑ s, ∑ z, ∑ x, ∑ x', cf h s z x * cf h s z x' * (R x * B x').trace.re =
      ∑ x, ∑ x', (∑ s, ((if h s x = h s x' then 1 else 0) - 1 / (Fintype.card Z : ℝ))) *
        (R x * B x').trace.re := by
    calc ∑ s, ∑ z, ∑ x, ∑ x', cf h s z x * cf h s z x' * (R x * B x').trace.re
        = ∑ s, ∑ x, ∑ x', ∑ z, cf h s z x * cf h s z x' * (R x * B x').trace.re := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ s, ∑ x, ∑ x', ((if h s x = h s x' then 1 else 0) - 1 / (Fintype.card Z : ℝ)) *
            (R x * B x').trace.re := by
          refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun x _ =>
            Finset.sum_congr rfl (fun x' _ => ?_)))
          rw [← sum_cf h s x x', Finset.sum_mul]
      _ = ∑ x, ∑ x', ∑ s, ((if h s x = h s x' then 1 else 0) - 1 / (Fintype.card Z : ℝ)) *
            (R x * B x').trace.re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
          rw [Finset.sum_mul]
  rw [e2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum, Finset.sum_eq_single x]
  · -- diagonal term
    have : ∑ s : S, ((if h s x = h s x then (1 : ℝ) else 0) - 1 / (Fintype.card Z : ℝ)) =
        (Fintype.card S : ℝ) * (1 - 1 / (Fintype.card Z : ℝ)) := by
      simp [Finset.sum_sub_distrib, Finset.card_univ, mul_sub]
    rw [this]
    have hS : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  · intro x' _ hx'
    have hcp := hH x x' (Ne.symm hx')
    unfold collProb at hcp
    have : ∑ s : S, ((if h s x = h s x' then (1 : ℝ) else 0) - 1 / (Fintype.card Z : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hS : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [div_eq_iff hS] at hcp
      rw [hcp]; ring
    rw [this]; ring
  · simp


lemma quad_expand [Nonempty Z] [Nonempty S] (R B : X → Matrix E E ℂ) (h : S → X → Z) :
    (1 / (Fintype.card S : ℝ)) * ∑ s, ∑ z,
      ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
        (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re =
      ∑ x, ∑ x', (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * (R x * B x').trace.re := by
  simp_rw [centred_eq]
  have e1 : ∀ s z, ((∑ x, ((cf h s z x : ℝ) : ℂ) • R x) * (∑ x, ((cf h s z x : ℝ) : ℂ) • B x)).trace.re
      = ∑ x, ∑ x', cf h s z x * cf h s z x' * (R x * B x').trace.re := by
    intro s z
    rw [Finset.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  simp_rw [e1]
  -- swap the sums
  have e2 : ∑ s, ∑ z, ∑ x, ∑ x', cf h s z x * cf h s z x' * (R x * B x').trace.re =
      ∑ x, ∑ x', (∑ s, ((if h s x = h s x' then 1 else 0) - 1 / (Fintype.card Z : ℝ))) *
        (R x * B x').trace.re := by
    calc ∑ s, ∑ z, ∑ x, ∑ x', cf h s z x * cf h s z x' * (R x * B x').trace.re
        = ∑ s, ∑ x, ∑ x', ∑ z, cf h s z x * cf h s z x' * (R x * B x').trace.re := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ s, ∑ x, ∑ x', ((if h s x = h s x' then 1 else 0) - 1 / (Fintype.card Z : ℝ)) *
            (R x * B x').trace.re := by
          refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun x _ =>
            Finset.sum_congr rfl (fun x' _ => ?_)))
          rw [← sum_cf h s x x', Finset.sum_mul]
      _ = ∑ x, ∑ x', ∑ s, ((if h s x = h s x' then 1 else 0) - 1 / (Fintype.card Z : ℝ)) *
            (R x * B x').trace.re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
          rw [Finset.sum_mul]
  rw [e2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [← mul_assoc]
  congr 1
  unfold collProb
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma quad_const [Nonempty Z] [Nonempty S] (R B : X → Matrix E E ℂ) (h : S → X → Z) (c : ℝ)
    (hc : c ≤ 1 / (Fintype.card Z : ℝ)) (hcoll : ∀ x x', x ≠ x' → collProb h x x' = c)
    (σ' : Matrix E E ℂ) (hσ' : σ'.PosDef) (hB : ∀ x, buresJ σ' (B x) = R x)
    (hBh : ∀ x, (B x).IsHermitian) :
    (1 / (Fintype.card S : ℝ)) * ∑ s, ∑ z,
      ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
        (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re ≤
      (1 - c) * ∑ x, (R x * B x).trace.re := by
  classical
  rw [quad_expand]
  have hself : ∀ x, collProb h x x = 1 := by
    intro x
    unfold collProb
    rw [show (Finset.univ.filter fun s => h s x = h s x) = Finset.univ from
      Finset.filter_true_of_mem (fun s _ => rfl), Finset.card_univ]
    have hS : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  have hG : ∀ x x', collProb h x x' - 1 / (Fintype.card Z : ℝ) =
      (if x = x' then 1 - c else 0) + (c - 1 / (Fintype.card Z : ℝ)) := by
    intro x x'
    by_cases hxx : x = x'
    · subst hxx; rw [hself, if_pos rfl]; ring
    · rw [hcoll x x' hxx, if_neg hxx]; ring
  simp_rw [hG, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  -- the cross term is nonpositive
  have hcross : 0 ≤ ∑ x, ∑ x', (R x * B x').trace.re := by
    have e : ∑ x, ∑ x', (R x * B x').trace.re = ((∑ x, R x) * (∑ x, B x)).trace.re := by
      rw [Finset.sum_mul, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum, trace_sum, Complex.re_sum]
    rw [e]
    have hJ : buresJ σ' (∑ x, B x) = ∑ x, R x := by
      change Jlin σ' (∑ x, B x) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun x _ => hB x)
    have hh : (∑ x, B x).IsHermitian := by
      unfold IsHermitian; rw [conjTranspose_sum]
      exact Finset.sum_congr rfl (fun x _ => (hBh x).eq)
    rw [← hJ]
    unfold buresJ
    rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add]
    have h1 := re_trace_BσB_nonneg hσ'.posSemidef hh
    have h2 : (σ' * (∑ x, B x) * (∑ x, B x)).trace = ((∑ x, B x) * σ' * (∑ x, B x)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [h2]
    simp only [smul_eq_mul]
    have : ((1 / 2 : ℂ) * (((∑ x, B x) * σ' * (∑ x, B x)).trace +
        ((∑ x, B x) * σ' * (∑ x, B x)).trace)).re = ((∑ x, B x) * σ' * (∑ x, B x)).trace.re := by
      simp [Complex.mul_re]; ring
    rw [this]; exact h1
  have hneg : c - 1 / (Fintype.card Z : ℝ) ≤ 0 := by linarith
  have : ∑ x, ∑ x', (c - 1 / (Fintype.card Z : ℝ)) * (R x * B x').trace.re ≤ 0 := by
    rw [show ∑ x, ∑ x', (c - 1 / (Fintype.card Z : ℝ)) * (R x * B x').trace.re =
      (c - 1 / (Fintype.card Z : ℝ)) * ∑ x, ∑ x', (R x * B x').trace.re by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)]
    exact mul_nonpos_of_nonpos_of_nonneg hneg hcross
  linarith

lemma trace_cqOp' {W : Type} [Fintype W] [DecidableEq W] (A : W → Matrix E E ℂ) :
    (cqOp A).trace = ∑ w, (A w).trace := by
  simp only [trace, diag, cqOp, Matrix.of_apply, Fintype.sum_prod_type, if_true]

lemma cqOp_sub' {W : Type} [DecidableEq W] (A B : W → Matrix E E ℂ) :
    cqOp A - cqOp B = cqOp (fun w => A w - B w) := by
  ext p q; simp only [Matrix.sub_apply, cqOp, Matrix.of_apply]; split_ifs <;> simp

lemma buresJ_cqOp {W : Type} [Fintype W] [DecidableEq W] (A B : W → Matrix E E ℂ) :
    buresJ (cqOp A) (cqOp B) = cqOp (fun w => buresJ (A w) (B w)) := by
  unfold buresJ
  rw [cqOp_mul, cqOp_mul, cqOp_add, cqOp_smul]

lemma hash_split (A D : X → Matrix E E ℂ) (h : S → X → Z) (s : S) :
    cqOp (hashBlocks (fun x => A x + D x) h s) -
        cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE (fun x => A x + D x)) =
      (cqOp (hashBlocks A h s) - cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE A)) +
      (cqOp (hashBlocks D h s) - cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE D)) := by
  rw [cqOp_sub', cqOp_sub', cqOp_sub', cqOp_add]
  congr 1; funext z
  unfold hashBlocks margE
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, smul_add]
  abel

lemma tn_hash_psd [Nonempty Z] (D : X → Matrix E E ℂ) (hD : ∀ x, (D x).PosSemidef) (h : S → X → Z)
    (s : S) :
    WildeQIT.traceNorm (cqOp (hashBlocks D h s) -
        cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE D)) ≤
      2 * ∑ x, (D x).trace.re := by
  have hZ : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : (cqOp (hashBlocks D h s)).PosSemidef :=
    cqOp_psd (fun z => Matrix.posSemidef_sum _ (fun x _ => hD x))
  have h2 : (cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE D)).PosSemidef := by
    refine cqOp_psd (fun z => ?_)
    refine (Matrix.posSemidef_sum _ (fun x _ => hD x)).smul ?_
    rw [show ((Fintype.card Z : ℂ)⁻¹) = (((Fintype.card Z : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by positivity)
  refine (tn_sub_le _ _).trans ?_
  rw [traceNorm_psd h1, traceNorm_psd h2, trace_cqOp', trace_cqOp']
  have e1 : (∑ z, (hashBlocks D h s z).trace).re = ∑ x, (D x).trace.re := by
    unfold hashBlocks
    simp only [trace_sum, Complex.re_sum]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := h s)
      (fun x _ => Finset.mem_univ _) (fun x => (D x).trace.re)]
  have e2 : (∑ z : Z, (((Fintype.card Z : ℂ)⁻¹) • margE D).trace).re = ∑ x, (D x).trace.re := by
    simp only [trace_smul, margE, trace_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul,
      Complex.re_sum]
  rw [e1, e2]; linarith


lemma jensen_sqrt {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i, a i ≤
      Real.sqrt ((1 / (Fintype.card ι : ℝ)) * ∑ i, a i ^ 2) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  apply Real.le_sqrt_of_sq_le
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  rw [Finset.card_univ] at hcs
  rw [mul_pow, one_div, inv_pow]
  rw [show ((Fintype.card ι : ℝ))⁻¹ * ∑ i, a i ^ 2 =
    ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ((Fintype.card ι : ℝ) * ∑ i, a i ^ 2) by
      field_simp]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcs) (by positivity)

lemma main_bound [Nonempty Z] [Nonempty S] (ρ R : X → Matrix E E ℂ) (hR : ∀ x, (R x).IsHermitian)
    (hle : ∀ x, (ρ x - R x).PosSemidef) (σE : Matrix E E ℂ) (hσ : IsState σE) (h : S → X → Z)
    (hH : IsTwoStarUniversal h) (Q : ℝ)
    (hQ : ∀ δ : ℝ, 0 < δ → ∀ B : X → Matrix E E ℂ,
      (∀ x, buresJ (σE + (δ : ℂ) • (1 : Matrix E E ℂ)) (B x) = R x) →
        ∑ x, (R x * B x).trace.re ≤ Q) :
    secrecy ρ h ≤ ∑ x, (ρ x - R x).trace.re +
      (1 / 2) * Real.sqrt (((Fintype.card Z : ℝ) - 1) * Q) := by
  classical
  set a : S → ℝ := fun s => WildeQIT.traceNorm (cqOp (hashBlocks R h s) -
    cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE R)) with hadef
  set T := ∑ x, (ρ x - R x).trace.re with hT
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hZ1 : (1 : ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have ha0 : ∀ s, 0 ≤ a s := fun s => traceNorm_nonneg' _
  -- step 1: split off `ρ - R`
  have hsplit : secrecy ρ h ≤ T + (1 / 2) * ((1 / (Fintype.card S : ℝ)) * ∑ s, a s) := by
    unfold secrecy
    have hρ : ρ = fun x => R x + (ρ x - R x) := by funext x; abel
    have hb : ∀ s, WildeQIT.traceNorm (cqOp (hashBlocks ρ h s) -
        cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE ρ)) ≤ a s + 2 * T := by
      intro s
      rw [hρ, hash_split]
      exact (tn_add_le _ _).trans (add_le_add (le_refl _) (tn_hash_psd _ hle h s))
    calc (1 / (Fintype.card S : ℝ)) * ∑ s, (1 / 2 : ℝ) * WildeQIT.traceNorm (cqOp (hashBlocks ρ h s) -
          cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE ρ))
        ≤ (1 / (Fintype.card S : ℝ)) * ∑ s, (1 / 2 : ℝ) * (a s + 2 * T) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hb s) (by norm_num))
      _ = T + (1 / 2) * ((1 / (Fintype.card S : ℝ)) * ∑ s, a s) := by
          rw [Finset.sum_congr rfl (fun s _ => show (1 / 2 : ℝ) * (a s + 2 * T) =
            (1 / 2) * a s + T by ring), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← Finset.mul_sum]
          field_simp
          ring
  -- step 2: the second moment
  have hsq : (1 / (Fintype.card S : ℝ)) * ∑ s, a s ^ 2 ≤ ((Fintype.card Z : ℝ) - 1) * Q := by
    have key : ∀ δ : ℝ, 0 < δ → (1 / (Fintype.card S : ℝ)) * ∑ s, a s ^ 2 ≤
        ((Fintype.card Z : ℝ) - 1) * Q * (1 + δ * Fintype.card E) := by
      intro δ hδ
      set σ' := σE + (δ : ℂ) • (1 : Matrix E E ℂ) with hσ'def
      have hσ' : σ'.PosDef := posDef_shift hσ.1 hδ
      set B : X → Matrix E E ℂ := fun x => Classical.choose (buresJ_exists hσ' (R x)) with hBdef
      have hBJ : ∀ x, buresJ σ' (B x) = R x := fun x => Classical.choose_spec (buresJ_exists hσ' (R x))
      have hBh : ∀ x, (B x).IsHermitian := fun x => buresJ_herm hσ' (hR x) (hBJ x)
      have hlin : ∀ c : X → ℂ, buresJ σ' (∑ x, c x • B x) = ∑ x, c x • R x := by
        intro c
        change Jlin σ' (∑ x, c x • B x) = _
        rw [map_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [LinearMap.map_smul]
        change c x • buresJ σ' (B x) = _
        rw [hBJ]
      have hC : ∀ s, buresJ (cqOp (fun _ : Z => σ'))
          (cqOp (fun z => hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)) =
          cqOp (hashBlocks R h s) - cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE R) := by
        intro s
        rw [buresJ_cqOp, cqOp_sub']
        congr 1; funext z
        rw [centred_eq, centred_eq, hlin]
      have hCh : ∀ s, (cqOp (fun z => hashBlocks B h s z -
          ((Fintype.card Z : ℂ)⁻¹) • margE B)).IsHermitian := by
        intro s
        unfold IsHermitian
        rw [cqOp_conjT]
        congr 1; funext z
        rw [centred_eq, conjTranspose_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [conjTranspose_smul, (hBh x).eq, Complex.star_def, Complex.conj_ofReal]
      have hτ : (cqOp (fun _ : Z => σ')).PosSemidef := cqOp_psd (fun _ => hσ'.posSemidef)
      have htrτ : (cqOp (fun _ : Z => σ')).trace.re =
          (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) := by
        rw [trace_cqOp', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hσ'def, trace_add,
          trace_smul, trace_one, hσ.2]
        simp only [smul_eq_mul, Fintype.card_fin]
        simp [Complex.mul_re]
      have hb : ∀ s, a s ^ 2 ≤ (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) *
          ∑ z, ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
            (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re := by
        intro s
        have := tn_cs hτ (hCh s) (hC s)
        have e : ((cqOp (hashBlocks R h s) - cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE R)) *
            cqOp (fun z => hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re =
            ∑ z, ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
              (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re := by
          rw [cqOp_sub', cqOp_mul, trace_cqOp', Complex.re_sum]
        rw [htrτ, e] at this
        exact this
      have hQ' := hQ δ hδ B hBJ
      have hqid := quad_id R B h hH
      have hZ0 : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
      have hfac : 0 ≤ (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) := by positivity
      calc (1 / (Fintype.card S : ℝ)) * ∑ s, a s ^ 2
          ≤ (1 / (Fintype.card S : ℝ)) * ∑ s, (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) *
              ∑ z, ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
                (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum (fun s _ => hb s)
        _ = (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) *
              ((1 - 1 / (Fintype.card Z : ℝ)) * ∑ x, (R x * B x).trace.re) := by
            rw [← hqid, ← Finset.mul_sum]; ring
        _ ≤ (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) * ((1 - 1 / (Fintype.card Z : ℝ)) * Q) := by
            apply mul_le_mul_of_nonneg_left _ hfac
            apply mul_le_mul_of_nonneg_left hQ'
            rw [sub_nonneg, div_le_one hZ0]; exact hZ1
        _ = ((Fintype.card Z : ℝ) - 1) * Q * (1 + δ * Fintype.card E) := by
            field_simp
    set K := ((Fintype.card Z : ℝ) - 1) * Q
    set A := (1 / (Fintype.card S : ℝ)) * ∑ s, a s ^ 2
    have hc0 : (0 : ℝ) ≤ Fintype.card E := Nat.cast_nonneg _
    by_cases hK : K < 0
    · have := key 1 one_pos
      nlinarith
    · push_neg at hK
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hδ : 0 < ε / (K * Fintype.card E + 1) := by positivity
      have := key _ hδ
      have hle : K * (1 + ε / (K * Fintype.card E + 1) * Fintype.card E) ≤ K + ε := by
        have : K * (ε / (K * Fintype.card E + 1) * Fintype.card E) ≤ ε := by
          rw [show K * (ε / (K * Fintype.card E + 1) * Fintype.card E) =
            ε * (K * Fintype.card E / (K * Fintype.card E + 1)) by field_simp]
          have : K * Fintype.card E / (K * Fintype.card E + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
        nlinarith
      linarith
  have hj := jensen_sqrt a ha0
  calc secrecy ρ h ≤ T + (1 / 2) * ((1 / (Fintype.card S : ℝ)) * ∑ s, a s) := hsplit
    _ ≤ T + (1 / 2) * Real.sqrt ((1 / (Fintype.card S : ℝ)) * ∑ s, a s ^ 2) := by
        gcongr
    _ ≤ T + (1 / 2) * Real.sqrt (((Fintype.card Z : ℝ) - 1) * Q) := by
        gcongr


lemma kron_eq_cqOp {W : Type} [Fintype W] [DecidableEq W] (σE : Matrix E E ℂ) :
    (1 : Matrix W W ℂ) ⊗ₖ σE = cqOp (fun _ => σE) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [kroneckerMap_apply, cqOp_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

lemma feas_bound [Nonempty Z] [Nonempty S] (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (h : S → X → Z) (hH : IsTwoStarUniversal h)
    (ρ' : Matrix (X × E) (X × E) ℂ) (hρ' : IsSubnorm ρ') (hP : purifiedDist (cqOp ρ) ρ' ≤ ε)
    (l : ℝ) (σE : Matrix E E ℂ) (hσE : IsState σE)
    (hle : ρ' ≤ ((Real.rpow 2 (-l) : ℝ) : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ σE)) :
    secrecy ρ h ≤ ε ^ 2 + (1 / 2) * Real.sqrt (((Fintype.card Z : ℝ) - 1) *
      (Real.rpow 2 (-l) * kappa ε)) := by
  classical
  have hσpsd : ((1 : Matrix X X ℂ) ⊗ₖ σE).PosSemidef := by
    rw [kron_eq_cqOp]; exact cqOp_psd (fun _ => hσE.1)
  obtain ⟨R, hRh, hRle, -, htr, hbures⟩ := LeftoverQKD.lemma_5.2 ρ ρ'
    ((1 : Matrix X X ℂ) ⊗ₖ σE) (Real.rpow 2 (-l)) hρ hρ' hσpsd hle
    (Or.inr ⟨fun _ => σE, kron_eq_cqOp σE⟩)
  set g := genFidelity (cqOp ρ) ρ' with hgdef
  have hg : 1 - g ^ 2 ≤ ε ^ 2 := by
    unfold purifiedDist at hP
    rw [← hgdef] at hP
    by_cases hh : 1 - g ^ 2 ≤ 0
    · nlinarith
    · push_neg at hh
      have := Real.sq_sqrt hh.le
      nlinarith [Real.sqrt_nonneg (1 - g ^ 2)]
  have hRb : ∀ x, (R x).IsHermitian := by
    intro x
    have h1 := hRh.eq
    rw [cqOp_conjT] at h1
    have := congrFun (congrArg blk h1) x
    rw [blk_cqOp, blk_cqOp] at this
    exact this
  have hdiff : (cqOp ρ - cqOp R).PosSemidef := Matrix.le_iff.mp hRle
  have hleb : ∀ x, (ρ x - R x).PosSemidef := by
    intro x
    rw [cqOp_sub'] at hdiff
    have := blk_psd hdiff x
    rwa [blk_cqOp] at this
  have hT : ∑ x, (ρ x - R x).trace.re ≤ ε ^ 2 := by
    have : ∑ x, (ρ x - R x).trace.re = (cqOp ρ - cqOp R).trace.re := by
      rw [cqOp_sub', trace_cqOp', Complex.re_sum]
    rw [this]; linarith
  have hlam0 : 0 ≤ Real.rpow 2 (-l) := Real.rpow_nonneg (by norm_num) _
  have hκ := kappa_pos ε hε0
  have hQ : ∀ δ : ℝ, 0 < δ → ∀ B : X → Matrix E E ℂ,
      (∀ x, buresJ (σE + (δ : ℂ) • (1 : Matrix E E ℂ)) (B x) = R x) →
        ∑ x, (R x * B x).trace.re ≤ Real.rpow 2 (-l) * kappa ε := by
    intro δ hδ B hB
    have heq : (1 : Matrix X X ℂ) ⊗ₖ σE + (δ : ℂ) • (1 : Matrix (X × E) (X × E) ℂ) =
        cqOp (fun _ : X => σE + (δ : ℂ) • (1 : Matrix E E ℂ)) := by
      rw [kron_eq_cqOp, one_eq_cqOp, cqOp_smul, cqOp_add]
    have hPD : (cqOp (fun _ : X => σE + (δ : ℂ) • (1 : Matrix E E ℂ))).PosDef := by
      rw [← heq]; exact posDef_shift hσpsd hδ
    have hJ : buresJ (cqOp (fun _ : X => σE + (δ : ℂ) • (1 : Matrix E E ℂ))) (cqOp B) = cqOp R := by
      rw [buresJ_cqOp]; congr 1; funext x; exact hB x
    have h1 := buresSqAt_eq hPD hJ
    have h2 : buresSqAt ((1 : Matrix X X ℂ) ⊗ₖ σE + (δ : ℂ) • (1 : Matrix (X × E) (X × E) ℂ))
        (cqOp R) ≤ buresSq ((1 : Matrix X X ℂ) ⊗ₖ σE) (cqOp R) := by
      unfold buresSq
      exact le_iSup₂ (f := fun (τ : ℝ) (_ : 0 < τ) => buresSqAt ((1 : Matrix X X ℂ) ⊗ₖ σE +
        (τ : ℂ) • (1 : Matrix (X × E) (X × E) ℂ)) (cqOp R)) δ hδ
    rw [heq, h1, cqOp_mul, trace_cqOp', Complex.re_sum] at h2
    have h3 := h2.trans hbures
    have h4 : ENNReal.ofReal (Real.rpow 2 (-l) * g ^ 2 * (4 - 3 * g ^ 2)) ≤
        ENNReal.ofReal (Real.rpow 2 (-l) * kappa ε) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (kappa_bound ε (g ^ 2) hε0 (by linarith)) hlam0
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hlam0 hκ.le)).mp (h3.trans h4)
  have := main_bound ρ R hRb hleb σE hσE h hH _ hQ
  linarith


lemma secrecy_one (ρ : X → Matrix E E ℂ) (h : S → X → Z) (hZ : Fintype.card Z = 1) :
    secrecy ρ h = 0 := by
  unfold secrecy
  have hsub : Subsingleton Z := Fintype.card_le_one_iff_subsingleton.mp hZ.le
  have : ∀ s, cqOp (hashBlocks ρ h s) - cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE ρ) = 0 := by
    intro s
    rw [cqOp_sub']
    have : (fun w : Z => hashBlocks ρ h s w - ((Fintype.card Z : ℂ)⁻¹) • margE ρ) = fun _ => 0 := by
      funext w
      unfold hashBlocks margE
      rw [hZ]
      simp only [Nat.cast_one, inv_one, one_smul]
      rw [Finset.filter_true_of_mem (fun x _ => Subsingleton.elim _ _), sub_self]
    rw [this]
    ext p q; simp [cqOp]
  simp only [this]
  have h0 : WildeQIT.traceNorm (0 : Matrix (Z × E) (Z × E) ℂ) = 0 := by
    rw [traceNorm_psd Matrix.PosSemidef.zero]; simp
  simp [h0]

end Hash

section Final

lemma kappa_ge_one (δ : ℝ) (h0 : 0 ≤ δ) : 1 ≤ kappa δ := by
  unfold kappa
  split_ifs with h
  · have h3 : δ ^ 2 ≤ 1 / 3 := by
      have hs : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc δ ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by gcongr
        _ = 1 / 3 := hs
    nlinarith [sq_nonneg δ]
  · norm_num

lemma kappa_bigO : (fun δ : ℝ => kappa δ - 1 - 2 * δ ^ 2) =O[𝓝[≥] 0] (fun δ : ℝ => δ ^ 4) := by
  have hev : (fun δ : ℝ => -3 * δ ^ 4) =ᶠ[𝓝[≥] 0] (fun δ : ℝ => kappa δ - 1 - 2 * δ ^ 2) := by
    have h3 : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
    have : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 / Real.sqrt 3 := Iio_mem_nhds h3
    filter_upwards [nhdsWithin_le_nhds this] with δ hδ
    unfold kappa
    rw [if_pos hδ.le]
    ring
  exact (Asymptotics.isBigO_const_mul_self (-3 : ℝ) (fun δ : ℝ => δ ^ 4) _).congr' hev
    (Filter.EventuallyEq.refl _ _)

end Final


section Gen

variable {X Z S E : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [Fintype E] [DecidableEq E]

lemma main_bound_gen [Nonempty Z] [Nonempty S] (ρ R : X → Matrix E E ℂ) (hR : ∀ x, (R x).IsHermitian)
    (hle : ∀ x, (ρ x - R x).PosSemidef) (σE : Matrix E E ℂ) (hσ : IsState σE) (h : S → X → Z)
    (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγ : ∀ (σ' : Matrix E E ℂ), σ'.PosDef → ∀ B : X → Matrix E E ℂ,
      (∀ x, buresJ σ' (B x) = R x) → (∀ x, (B x).IsHermitian) →
      (1 / (Fintype.card S : ℝ)) * ∑ s, ∑ z,
        ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
          (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re ≤
        γ * ∑ x, (R x * B x).trace.re) (Q : ℝ)
    (hQ : ∀ δ : ℝ, 0 < δ → ∀ B : X → Matrix E E ℂ,
      (∀ x, buresJ (σE + (δ : ℂ) • (1 : Matrix E E ℂ)) (B x) = R x) →
        ∑ x, (R x * B x).trace.re ≤ Q) :
    secrecy ρ h ≤ ∑ x, (ρ x - R x).trace.re +
      (1 / 2) * Real.sqrt ((Fintype.card Z : ℝ) * γ * Q) := by
  classical
  set a : S → ℝ := fun s => WildeQIT.traceNorm (cqOp (hashBlocks R h s) -
    cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE R)) with hadef
  set T := ∑ x, (ρ x - R x).trace.re with hT
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hZ1 : (1 : ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have ha0 : ∀ s, 0 ≤ a s := fun s => traceNorm_nonneg' _
  -- step 1: split off `ρ - R`
  have hsplit : secrecy ρ h ≤ T + (1 / 2) * ((1 / (Fintype.card S : ℝ)) * ∑ s, a s) := by
    unfold secrecy
    have hρ : ρ = fun x => R x + (ρ x - R x) := by funext x; abel
    have hb : ∀ s, WildeQIT.traceNorm (cqOp (hashBlocks ρ h s) -
        cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE ρ)) ≤ a s + 2 * T := by
      intro s
      rw [hρ, hash_split]
      exact (tn_add_le _ _).trans (add_le_add (le_refl _) (tn_hash_psd _ hle h s))
    calc (1 / (Fintype.card S : ℝ)) * ∑ s, (1 / 2 : ℝ) * WildeQIT.traceNorm (cqOp (hashBlocks ρ h s) -
          cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE ρ))
        ≤ (1 / (Fintype.card S : ℝ)) * ∑ s, (1 / 2 : ℝ) * (a s + 2 * T) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hb s) (by norm_num))
      _ = T + (1 / 2) * ((1 / (Fintype.card S : ℝ)) * ∑ s, a s) := by
          rw [Finset.sum_congr rfl (fun s _ => show (1 / 2 : ℝ) * (a s + 2 * T) =
            (1 / 2) * a s + T by ring), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← Finset.mul_sum]
          field_simp
          ring
  -- step 2: the second moment
  have hsq : (1 / (Fintype.card S : ℝ)) * ∑ s, a s ^ 2 ≤ (Fintype.card Z : ℝ) * γ * Q := by
    have key : ∀ δ : ℝ, 0 < δ → (1 / (Fintype.card S : ℝ)) * ∑ s, a s ^ 2 ≤
        (Fintype.card Z : ℝ) * γ * Q * (1 + δ * Fintype.card E) := by
      intro δ hδ
      set σ' := σE + (δ : ℂ) • (1 : Matrix E E ℂ) with hσ'def
      have hσ' : σ'.PosDef := posDef_shift hσ.1 hδ
      set B : X → Matrix E E ℂ := fun x => Classical.choose (buresJ_exists hσ' (R x)) with hBdef
      have hBJ : ∀ x, buresJ σ' (B x) = R x := fun x => Classical.choose_spec (buresJ_exists hσ' (R x))
      have hBh : ∀ x, (B x).IsHermitian := fun x => buresJ_herm hσ' (hR x) (hBJ x)
      have hlin : ∀ c : X → ℂ, buresJ σ' (∑ x, c x • B x) = ∑ x, c x • R x := by
        intro c
        change Jlin σ' (∑ x, c x • B x) = _
        rw [map_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [LinearMap.map_smul]
        change c x • buresJ σ' (B x) = _
        rw [hBJ]
      have hC : ∀ s, buresJ (cqOp (fun _ : Z => σ'))
          (cqOp (fun z => hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)) =
          cqOp (hashBlocks R h s) - cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE R) := by
        intro s
        rw [buresJ_cqOp, cqOp_sub']
        congr 1; funext z
        rw [centred_eq, centred_eq, hlin]
      have hCh : ∀ s, (cqOp (fun z => hashBlocks B h s z -
          ((Fintype.card Z : ℂ)⁻¹) • margE B)).IsHermitian := by
        intro s
        unfold IsHermitian
        rw [cqOp_conjT]
        congr 1; funext z
        rw [centred_eq, conjTranspose_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [conjTranspose_smul, (hBh x).eq, Complex.star_def, Complex.conj_ofReal]
      have hτ : (cqOp (fun _ : Z => σ')).PosSemidef := cqOp_psd (fun _ => hσ'.posSemidef)
      have htrτ : (cqOp (fun _ : Z => σ')).trace.re =
          (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) := by
        rw [trace_cqOp', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hσ'def, trace_add,
          trace_smul, trace_one, hσ.2]
        simp only [smul_eq_mul, Fintype.card_fin]
        simp [Complex.mul_re]
      have hb : ∀ s, a s ^ 2 ≤ (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) *
          ∑ z, ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
            (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re := by
        intro s
        have := tn_cs hτ (hCh s) (hC s)
        have e : ((cqOp (hashBlocks R h s) - cqOp (fun _ : Z => ((Fintype.card Z : ℂ)⁻¹) • margE R)) *
            cqOp (fun z => hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re =
            ∑ z, ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
              (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re := by
          rw [cqOp_sub', cqOp_mul, trace_cqOp', Complex.re_sum]
        rw [htrτ, e] at this
        exact this
      have hQ' := hQ δ hδ B hBJ
      have hqid := hγ σ' hσ' B hBJ hBh
      have hZ0 : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
      have hfac : 0 ≤ (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) := by positivity
      calc (1 / (Fintype.card S : ℝ)) * ∑ s, a s ^ 2
          ≤ (1 / (Fintype.card S : ℝ)) * ∑ s, (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) *
              ∑ z, ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
                (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum (fun s _ => hb s)
        _ = (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) *
              ((1 / (Fintype.card S : ℝ)) * ∑ s, ∑ z,
                ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
                  (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) * (γ * ∑ x, (R x * B x).trace.re) := by
            exact mul_le_mul_of_nonneg_left hqid hfac
        _ ≤ (Fintype.card Z : ℝ) * (1 + δ * Fintype.card E) * (γ * Q) := by
            apply mul_le_mul_of_nonneg_left _ hfac
            exact mul_le_mul_of_nonneg_left hQ' hγ0
        _ = (Fintype.card Z : ℝ) * γ * Q * (1 + δ * Fintype.card E) := by ring
    set K := (Fintype.card Z : ℝ) * γ * Q
    set A := (1 / (Fintype.card S : ℝ)) * ∑ s, a s ^ 2
    have hc0 : (0 : ℝ) ≤ Fintype.card E := Nat.cast_nonneg _
    by_cases hK : K < 0
    · have := key 1 one_pos
      nlinarith
    · push_neg at hK
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hδ : 0 < ε / (K * Fintype.card E + 1) := by positivity
      have := key _ hδ
      have hle : K * (1 + ε / (K * Fintype.card E + 1) * Fintype.card E) ≤ K + ε := by
        have : K * (ε / (K * Fintype.card E + 1) * Fintype.card E) ≤ ε := by
          rw [show K * (ε / (K * Fintype.card E + 1) * Fintype.card E) =
            ε * (K * Fintype.card E / (K * Fintype.card E + 1)) by field_simp]
          have : K * Fintype.card E / (K * Fintype.card E + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
        nlinarith
      linarith
  have hj := jensen_sqrt a ha0
  calc secrecy ρ h ≤ T + (1 / 2) * ((1 / (Fintype.card S : ℝ)) * ∑ s, a s) := hsplit
    _ ≤ T + (1 / 2) * Real.sqrt ((1 / (Fintype.card S : ℝ)) * ∑ s, a s ^ 2) := by
        gcongr
    _ ≤ T + (1 / 2) * Real.sqrt ((Fintype.card Z : ℝ) * γ * Q) := by
        gcongr


lemma feas_bound_gen [Nonempty Z] [Nonempty S] (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (h : S → X → Z) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγ : ∀ (R : X → Matrix E E ℂ) (σ' : Matrix E E ℂ), σ'.PosDef → ∀ B : X → Matrix E E ℂ,
      (∀ x, buresJ σ' (B x) = R x) → (∀ x, (B x).IsHermitian) →
      (1 / (Fintype.card S : ℝ)) * ∑ s, ∑ z,
        ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
          (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re ≤
        γ * ∑ x, (R x * B x).trace.re)
    (ρ' : Matrix (X × E) (X × E) ℂ) (hρ' : IsSubnorm ρ') (hP : purifiedDist (cqOp ρ) ρ' ≤ ε)
    (l : ℝ) (σE : Matrix E E ℂ) (hσE : IsState σE)
    (hle : ρ' ≤ ((Real.rpow 2 (-l) : ℝ) : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ σE)) :
    secrecy ρ h ≤ ε ^ 2 + (1 / 2) * Real.sqrt ((Fintype.card Z : ℝ) * γ *
      (Real.rpow 2 (-l) * kappa ε)) := by
  classical
  have hσpsd : ((1 : Matrix X X ℂ) ⊗ₖ σE).PosSemidef := by
    rw [kron_eq_cqOp]; exact cqOp_psd (fun _ => hσE.1)
  obtain ⟨R, hRh, hRle, -, htr, hbures⟩ := LeftoverQKD.lemma_5.2 ρ ρ'
    ((1 : Matrix X X ℂ) ⊗ₖ σE) (Real.rpow 2 (-l)) hρ hρ' hσpsd hle
    (Or.inr ⟨fun _ => σE, kron_eq_cqOp σE⟩)
  set g := genFidelity (cqOp ρ) ρ' with hgdef
  have hg : 1 - g ^ 2 ≤ ε ^ 2 := by
    unfold purifiedDist at hP
    rw [← hgdef] at hP
    by_cases hh : 1 - g ^ 2 ≤ 0
    · nlinarith
    · push_neg at hh
      have := Real.sq_sqrt hh.le
      nlinarith [Real.sqrt_nonneg (1 - g ^ 2)]
  have hRb : ∀ x, (R x).IsHermitian := by
    intro x
    have h1 := hRh.eq
    rw [cqOp_conjT] at h1
    have := congrFun (congrArg blk h1) x
    rw [blk_cqOp, blk_cqOp] at this
    exact this
  have hdiff : (cqOp ρ - cqOp R).PosSemidef := Matrix.le_iff.mp hRle
  have hleb : ∀ x, (ρ x - R x).PosSemidef := by
    intro x
    rw [cqOp_sub'] at hdiff
    have := blk_psd hdiff x
    rwa [blk_cqOp] at this
  have hT : ∑ x, (ρ x - R x).trace.re ≤ ε ^ 2 := by
    have : ∑ x, (ρ x - R x).trace.re = (cqOp ρ - cqOp R).trace.re := by
      rw [cqOp_sub', trace_cqOp', Complex.re_sum]
    rw [this]; linarith
  have hlam0 : 0 ≤ Real.rpow 2 (-l) := Real.rpow_nonneg (by norm_num) _
  have hκ := kappa_pos ε hε0
  have hQ : ∀ δ : ℝ, 0 < δ → ∀ B : X → Matrix E E ℂ,
      (∀ x, buresJ (σE + (δ : ℂ) • (1 : Matrix E E ℂ)) (B x) = R x) →
        ∑ x, (R x * B x).trace.re ≤ Real.rpow 2 (-l) * kappa ε := by
    intro δ hδ B hB
    have heq : (1 : Matrix X X ℂ) ⊗ₖ σE + (δ : ℂ) • (1 : Matrix (X × E) (X × E) ℂ) =
        cqOp (fun _ : X => σE + (δ : ℂ) • (1 : Matrix E E ℂ)) := by
      rw [kron_eq_cqOp, one_eq_cqOp, cqOp_smul, cqOp_add]
    have hPD : (cqOp (fun _ : X => σE + (δ : ℂ) • (1 : Matrix E E ℂ))).PosDef := by
      rw [← heq]; exact posDef_shift hσpsd hδ
    have hJ : buresJ (cqOp (fun _ : X => σE + (δ : ℂ) • (1 : Matrix E E ℂ))) (cqOp B) = cqOp R := by
      rw [buresJ_cqOp]; congr 1; funext x; exact hB x
    have h1 := buresSqAt_eq hPD hJ
    have h2 : buresSqAt ((1 : Matrix X X ℂ) ⊗ₖ σE + (δ : ℂ) • (1 : Matrix (X × E) (X × E) ℂ))
        (cqOp R) ≤ buresSq ((1 : Matrix X X ℂ) ⊗ₖ σE) (cqOp R) := by
      unfold buresSq
      exact le_iSup₂ (f := fun (τ : ℝ) (_ : 0 < τ) => buresSqAt ((1 : Matrix X X ℂ) ⊗ₖ σE +
        (τ : ℂ) • (1 : Matrix (X × E) (X × E) ℂ)) (cqOp R)) δ hδ
    rw [heq, h1, cqOp_mul, trace_cqOp', Complex.re_sum] at h2
    have h3 := h2.trans hbures
    have h4 : ENNReal.ofReal (Real.rpow 2 (-l) * g ^ 2 * (4 - 3 * g ^ 2)) ≤
        ENNReal.ofReal (Real.rpow 2 (-l) * kappa ε) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (kappa_bound ε (g ^ 2) hε0 (by linarith)) hlam0
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hlam0 hκ.le)).mp (h3.trans h4)
  have := main_bound_gen ρ R hRb hleb σE hσE h γ hγ0 (hγ R) _ hQ
  linarith




lemma final_gen [Nonempty Z] [Nonempty S] (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (h : S → X → Z) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγpos : 2 ≤ Fintype.card Z → 0 < γ)
    (hγ : ∀ (R : X → Matrix E E ℂ) (σ' : Matrix E E ℂ), σ'.PosDef → ∀ B : X → Matrix E E ℂ,
      (∀ x, buresJ σ' (B x) = R x) → (∀ x, (B x).IsHermitian) →
      (1 / (Fintype.card S : ℝ)) * ∑ s, ∑ z,
        ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
          (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re ≤
        γ * ∑ x, (R x * B x).trace.re) :
    ENNReal.ofReal (secrecy ρ h) ≤
      ENNReal.ofReal (ε ^ 2) + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal ((Fintype.card Z : ℝ) * γ * kappa ε) *
          twoPow (-smoothHmin ε (cqOp ρ))) ^ ((1 : ℝ) / 2) := by
  classical
  -- the case `|Z| = 1`
  by_cases hZ1 : Fintype.card Z = 1
  · rw [secrecy_one ρ h hZ1, ENNReal.ofReal_zero]
    exact bot_le
  have hZ2n : 2 ≤ Fintype.card Z := by
    have : 1 ≤ Fintype.card Z := Fintype.card_pos
    omega
  have hZ2 : (2 : ℝ) ≤ Fintype.card Z := by exact_mod_cast hZ2n
  set a := (Fintype.card Z : ℝ) * γ * kappa ε with hadef
  have hκ := kappa_pos ε hε0
  have ha : 0 < a := mul_pos (mul_pos (by linarith) (hγpos hZ2n)) hκ
  set F : ℝ → ℝ := fun c => ε ^ 2 + (1 / 2) * Real.sqrt (a * Real.rpow 2 (-c)) with hFdef
  -- every lower bound on the smooth min-entropy gives a bound
  have hfeas : ∀ c : ℝ, (c : EReal) < smoothHmin ε (cqOp ρ) → secrecy ρ h ≤ F c := by
    intro c hc
    unfold smoothHmin at hc
    rw [lt_sSup_iff] at hc
    obtain ⟨y, ⟨ρ', hρ'1, hρ'2, rfl⟩, hcy⟩ := hc
    unfold minEntropy at hcy
    rw [lt_sSup_iff] at hcy
    obtain ⟨y', ⟨l, σE, rfl, hσE, hle⟩, hcl⟩ := hcy
    have hcl' : c < l := EReal.coe_lt_coe_iff.mp hcl
    have hb := feas_bound_gen ρ hρ ε hε0 h γ hγ0 hγ ρ' hρ'1 hρ'2 l σE hσE hle
    refine hb.trans ?_
    simp only [hFdef]
    have h2 : Real.rpow 2 (-l) ≤ Real.rpow 2 (-c) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have : (Fintype.card Z : ℝ) * γ * (Real.rpow 2 (-l) * kappa ε) ≤ a * Real.rpow 2 (-c) := by
      rw [hadef]
      have := mul_le_mul_of_nonneg_left h2 ha.le
      nlinarith [this]
    gcongr
  -- case analysis on the smooth min-entropy
  generalize hHdef : smoothHmin ε (cqOp ρ) = Hm at hfeas ⊢
  induction Hm using EReal.rec with
  | bot =>
    -- no feasible point: the right-hand side is infinite
    have : twoPow (-(⊥ : EReal)) = ⊤ := by rw [EReal.neg_bot]; simp [twoPow]
    rw [this, ENNReal.mul_top (by simpa using ha), ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (by norm_num), add_top]
    exact le_top
  | top =>
    have : twoPow (-(⊤ : EReal)) = 0 := by rw [EReal.neg_top]; simp [twoPow]
    rw [this, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, add_zero]
    apply ENNReal.ofReal_le_ofReal
    refine le_of_forall_pos_le_add (fun η hη => ?_)
    set c := -Real.logb 2 (4 * η ^ 2 / a) with hc
    have h1 := hfeas c (EReal.coe_lt_top c)
    have h2 : Real.rpow 2 (-c) = 4 * η ^ 2 / a := by
      rw [hc, neg_neg]
      exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    simp only [hFdef] at h1
    rw [h2, mul_div_cancel₀ _ ha.ne', show 4 * η ^ 2 = (2 * η) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h1
    linarith
  | coe r =>
    have htp : twoPow (-(r : EReal)) = ENNReal.ofReal (Real.rpow 2 (-r)) := by
      rw [← EReal.coe_neg]
      simp [twoPow]
    rw [htp]
    have hle : secrecy ρ h ≤ F r := by
      have hcont : ContinuousAt F r := by
        simp only [hFdef]
        apply ContinuousAt.add continuousAt_const
        apply ContinuousAt.mul continuousAt_const
        apply Real.continuous_sqrt.continuousAt.comp
        apply ContinuousAt.mul continuousAt_const
        exact (Real.continuousAt_const_rpow (by norm_num)).comp continuousAt_neg
      have ht : Tendsto F (𝓝[<] r) (𝓝 (F r)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto ht ?_
      exact eventually_nhdsWithin_of_forall (fun c (hc : c < r) =>
        hfeas c (EReal.coe_lt_coe_iff.mpr hc))
    have h2pos : 0 ≤ Real.rpow 2 (-r) := Real.rpow_nonneg (by norm_num) _
    have hrhs : ENNReal.ofReal (ε ^ 2) + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal a * ENNReal.ofReal (Real.rpow 2 (-r))) ^ ((1 : ℝ) / 2) =
        ENNReal.ofReal (F r) := by
      simp only [hFdef]
      rw [← ENNReal.ofReal_mul ha.le, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ha.le h2pos)
        (by norm_num), ← Real.sqrt_eq_rpow]
      rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    rw [hrhs]
    exact ENNReal.ofReal_le_ofReal hle


/-- The collision matrix is positive semidefinite (A38). -/
lemma per_s [Nonempty Z] (h : S → X → Z) (v : X → ℝ) (s : S) :
    ∑ z, (∑ x, cf h s z x * v x) ^ 2 =
      ∑ x, ∑ x', ((if h s x = h s x' then 1 else 0) - 1 / (Fintype.card Z : ℝ)) * v x * v x' := by
  have e1 : ∀ z, (∑ x, cf h s z x * v x) ^ 2 =
      ∑ x, ∑ x', cf h s z x * cf h s z x' * v x * v x' := by
    intro z
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
    ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [← sum_cf h s x x', Finset.sum_mul, Finset.sum_mul]

/-- The collision matrix is positive semidefinite (A38). -/
lemma G_psd [Nonempty Z] [Nonempty S] (h : S → X → Z) (v : X → ℝ) :
    0 ≤ ∑ x, ∑ x', (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * v x * v x' := by
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have e : ∑ x, ∑ x', (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * v x * v x' =
      (1 / (Fintype.card S : ℝ)) * ∑ s, ∑ z, (∑ x, cf h s z x * v x) ^ 2 := by
    calc ∑ x, ∑ x', (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * v x * v x'
        = ∑ x, ∑ x', ∑ s, (1 / (Fintype.card S : ℝ)) *
            (((if h s x = h s x' then 1 else 0) - 1 / (Fintype.card Z : ℝ)) * v x * v x') := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
          unfold collProb
          rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          field_simp
      _ = ∑ s, ∑ x, ∑ x', (1 / (Fintype.card S : ℝ)) *
            (((if h s x = h s x' then 1 else 0) - 1 / (Fintype.card Z : ℝ)) * v x * v x') := by
          refine (Finset.sum_congr rfl (fun x _ => Finset.sum_comm)).trans ?_
          exact Finset.sum_comm
      _ = (1 / (Fintype.card S : ℝ)) * ∑ s, ∑ z, (∑ x, cf h s z x * v x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [per_s, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
  rw [e]
  positivity

/-- Perron–Frobenius-type bound (A41)–(A42) for ordinary 2-universality. -/
lemma G_le [Nonempty Z] [Nonempty S] (h : S → X → Z)
    (hH : ∀ x x', x ≠ x' → collProb h x x' ≤ 1 / (Fintype.card Z : ℝ)) (v : X → ℝ) :
    ∑ x, ∑ x', (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * v x * v x' ≤
      2 * (1 - 1 / (Fintype.card Z : ℝ)) * ∑ x, v x ^ 2 := by
  classical
  have hself : ∀ x, collProb h x x = 1 := by
    intro x
    unfold collProb
    rw [show (Finset.univ.filter fun s => h s x = h s x) = Finset.univ from
      Finset.filter_true_of_mem (fun s _ => rfl), Finset.card_univ]
    have hS : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  have hcp0 : ∀ x x', 0 ≤ collProb h x x' := fun x x' => by unfold collProb; positivity
  -- split diagonal / off-diagonal
  have split : ∀ w : X → ℝ, ∑ x, ∑ x', (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * w x * w x' =
      (1 - 1 / (Fintype.card Z : ℝ)) * ∑ x, w x ^ 2 +
        ∑ x, ∑ x', (if x = x' then 0 else (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * w x * w x') := by
    intro w
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have : ∑ x' ∈ Finset.univ.erase x, (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * w x * w x' =
        ∑ x' ∈ Finset.univ.erase x, (if x = x' then 0 else
          (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * w x * w x') := by
      refine Finset.sum_congr rfl (fun x' hx' => ?_)
      rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hx'))]
    rw [if_pos rfl, hself, zero_add, this]; ring
  have hoff : ∀ x x', (if x = x' then 0 else (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * v x * v x') ≤
      (if x = x' then 0 else -((collProb h x x' - 1 / (Fintype.card Z : ℝ)) * |v x| * |v x'|)) := by
    intro x x'
    split_ifs with hxx
    · exact le_refl _
    · have hg : collProb h x x' - 1 / (Fintype.card Z : ℝ) ≤ 0 := by linarith [hH x x' hxx]
      have : -(v x * v x') ≤ |v x| * |v x'| := by
        rw [← abs_mul]; exact neg_le_abs _
      nlinarith [this, hg]
  have h1 := split v
  have h2 := split (fun x => |v x|)
  have h3 := G_psd h (fun x => |v x|)
  have hsq : ∀ x, |v x| ^ 2 = v x ^ 2 := fun x => sq_abs _
  simp only [hsq] at h2
  have h4 : ∑ x, ∑ x', (if x = x' then 0 else (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * v x * v x') ≤
      -∑ x, ∑ x', (if x = x' then 0 else (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * |v x| * |v x'|) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun x' _ => ?_)
    have := hoff x x'
    split_ifs at this ⊢ with hxx
    · simp
    · linarith
  linarith


lemma K_coord {σ' : Matrix E E ℂ} (hσ' : σ'.PosDef) {R B : X → Matrix E E ℂ}
    (hB : ∀ x, buresJ σ' (B x) = R x) (hBh : ∀ x, (B x).IsHermitian) (x x' : X) :
    (R x * B x').trace.re = ∑ i, ∑ j,
      (((CFC.sqrt σ' * B x) i j).re * ((CFC.sqrt σ' * B x') i j).re +
        ((CFC.sqrt σ' * B x) i j).im * ((CFC.sqrt σ' * B x') i j).im) := by
  set sq := CFC.sqrt σ' with hsq
  have hs : sq.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ')
  have hss : sq * sq = σ' := CFC.sqrt_mul_sqrt_self σ' hσ'.posSemidef.nonneg
  have h1 : (R x * B x').trace.re = (B x * σ' * B x').trace.re := by
    rw [← hB x]
    unfold buresJ
    rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add]
    have hc : (σ' * B x * B x').trace = star ((B x * σ' * B x').trace) := by
      rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, (hBh x).eq,
        (hBh x').eq, hσ'.1.eq]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hc]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re,
      Complex.add_im, Complex.conj_im]
    norm_num
    ring
  rw [h1]
  have h2 : B x * σ' * B x' = (sq * B x)ᴴ * (sq * B x') := by
    rw [conjTranspose_mul, (hBh x).eq, hs.1.eq, ← hss]
    simp only [Matrix.mul_assoc]
  rw [h2]
  generalize sq * B x = w
  generalize sq * B x' = w'
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma quad_ord [Nonempty Z] [Nonempty S] (R B : X → Matrix E E ℂ) (h : S → X → Z)
    (hH : ∀ x x', x ≠ x' → collProb h x x' ≤ 1 / (Fintype.card Z : ℝ))
    (σ' : Matrix E E ℂ) (hσ' : σ'.PosDef) (hB : ∀ x, buresJ σ' (B x) = R x)
    (hBh : ∀ x, (B x).IsHermitian) :
    (1 / (Fintype.card S : ℝ)) * ∑ s, ∑ z,
      ((hashBlocks R h s z - ((Fintype.card Z : ℂ)⁻¹) • margE R) *
        (hashBlocks B h s z - ((Fintype.card Z : ℂ)⁻¹) • margE B)).trace.re ≤
      (2 * (1 - 1 / (Fintype.card Z : ℝ))) * ∑ x, (R x * B x).trace.re := by
  classical
  rw [quad_expand]
  set a : X → E → E → ℝ := fun x i j => ((CFC.sqrt σ' * B x) i j).re
  set b : X → E → E → ℝ := fun x i j => ((CFC.sqrt σ' * B x) i j).im
  have hK : ∀ x x', (R x * B x').trace.re = ∑ i, ∑ j, (a x i j * a x' i j + b x i j * b x' i j) :=
    fun x x' => K_coord hσ' hB hBh x x'
  simp_rw [hK]
  have sum4 : ∀ f : X → X → E → E → ℝ, ∑ x, ∑ x', ∑ i, ∑ j, f x x' i j =
      ∑ i, ∑ j, ∑ x, ∑ x', f x x' i j := by
    intro f
    calc ∑ x, ∑ x', ∑ i, ∑ j, f x x' i j = ∑ x, ∑ i, ∑ x', ∑ j, f x x' i j :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ x, ∑ i, ∑ j, ∑ x', f x x' i j :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
      _ = ∑ i, ∑ x, ∑ j, ∑ x', f x x' i j := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ x, ∑ x', f x x' i j := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have e : ∑ x, ∑ x', (collProb h x x' - 1 / (Fintype.card Z : ℝ)) *
      ∑ i, ∑ j, (a x i j * a x' i j + b x i j * b x' i j) =
      ∑ i, ∑ j, ((∑ x, ∑ x', (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * a x i j * a x' i j) +
        (∑ x, ∑ x', (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * b x i j * b x' i j)) := by
    have : ∀ x x', (collProb h x x' - 1 / (Fintype.card Z : ℝ)) *
        ∑ i, ∑ j, (a x i j * a x' i j + b x i j * b x' i j) =
        ∑ i, ∑ j, ((collProb h x x' - 1 / (Fintype.card Z : ℝ)) * a x i j * a x' i j +
          (collProb h x x' - 1 / (Fintype.card Z : ℝ)) * b x i j * b x' i j) := by
      intro x x'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    simp_rw [this]
    rw [sum4]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
  rw [e]
  have e2 : ∑ x, ∑ i, ∑ j, (a x i j * a x i j + b x i j * b x i j) =
      ∑ i, ∑ j, (∑ x, a x i j ^ 2 + ∑ x, b x i j ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [e2, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [mul_add]
  exact add_le_add (G_le h hH (fun x => a x i j)) (G_le h hH (fun x => b x i j))

end Gen

end LQT1

open LQ5 LQT1 in
/-- **Remark (Ordinary 2-universality)** (arXiv:2609.38306v1, p. 21), under the standing hypotheses
of Proposition 7 on `ρ` and `ε`. For an ordinary 2-universal family
(`Pr_S[h_S(x) = h_S(x')] ≤ 1/|Z|` for `x ≠ x'`, i.e. (A35) with `μ = 0`):
`Δ(ρ, H) ≤ ε² + ½ √(2(|Z| − 1) κ(ε) 2^{−H^ε_min(X|E)_ρ})` (A43). -/
theorem solution {X Z S E : Type} [Fintype X] [DecidableEq X] [Fintype Z]
    [DecidableEq Z] [Nonempty Z] [Fintype S] [Nonempty S] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (cqOp ρ).trace.re) (h : S → X → Z)
    (hH : ∀ x x', x ≠ x' → collProb h x x' ≤ 1 / (Fintype.card Z : ℝ)) :
    ENNReal.ofReal (secrecy ρ h) ≤
      ENNReal.ofReal (ε ^ 2) + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal (2 * ((Fintype.card Z : ℝ) - 1) * kappa ε) *
          twoPow (-smoothHmin ε (cqOp ρ))) ^ ((1 : ℝ) / 2) := by
  have hZ0 : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hZ1 : (1 : ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hγ0 : 0 ≤ 2 * (1 - 1 / (Fintype.card Z : ℝ)) := by
    have : 1 / (Fintype.card Z : ℝ) ≤ 1 := by rw [div_le_one hZ0]; exact hZ1
    linarith
  have := final_gen ρ hρ ε hε0 h (2 * (1 - 1 / (Fintype.card Z : ℝ))) hγ0 (fun hZ2 => by
      have : (2 : ℝ) ≤ Fintype.card Z := by exact_mod_cast hZ2
      have : 1 / (Fintype.card Z : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hZ0 (by norm_num)]; linarith
      linarith)
    (fun R σ' hσ' B hB hBh => quad_ord R B h hH σ' hσ' hB hBh)
  rwa [show (Fintype.card Z : ℝ) * (2 * (1 - 1 / (Fintype.card Z : ℝ))) * kappa ε =
    2 * ((Fintype.card Z : ℝ) - 1) * kappa ε by field_simp] at this
