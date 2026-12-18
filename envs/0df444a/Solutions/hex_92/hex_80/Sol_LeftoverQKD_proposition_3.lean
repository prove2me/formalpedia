-- Prove2me | solution 1 for LeftoverQKD.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:34:54.893953+00:00
-- url     : https://prove2.me/submissions/efc62aa3-0ee2-4f35-88a8-e95cc26959a1

import Mathlib
import Definitions.hex_81.hex_52.Def_WildeQIT_hsNorm
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_4b.hex_6c.Def_LeftoverQKD_Hashing
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence
import Theorems.hex_96.hex_73.Thm_LeftoverQKD_lemma_5

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

open LeftoverQKD

namespace LQ3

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


lemma trace_mul_psd_nonneg {E ρ : Matrix d d ℂ} (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (E * ρ).trace.re := by
  set s := CFC.sqrt ρ with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hss : s * s = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have htr : (E * ρ).trace = (s * E * sᴴ).trace := by
    rw [← hss, hs.1.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hE.mul_mul_conjTranspose_same s).trace_nonneg
  rw [htr]
  exact (Complex.nonneg_iff.mp h2).1

/-- Cauchy–Schwarz for one effect: `(Re Tr(M σ B))² ≤ Tr(M σ) · Tr(M B σ B)`, `M, σ ≥ 0`. -/
lemma cs_effect {M σ B : Matrix d d ℂ} (hM : M.PosSemidef) (hσ : σ.PosSemidef)
    (hB : B.IsHermitian) (ha : 0 ≤ (M * σ * B).trace.re) :
    (M * σ * B).trace.re ^ 2 ≤ (M * σ).trace.re * (M * (B * σ * B)).trace.re := by
  set N := CFC.sqrt M
  set S := CFC.sqrt σ
  have hN : N.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hNN : N * N = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hSS : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have e1 : (M * σ * B).trace = ((S * N)ᴴ * (S * B * N)).trace := by
    rw [conjTranspose_mul, hS.1.eq, hN.1.eq, ← hNN, ← hSS]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm N]
    simp only [Matrix.mul_assoc]
  have e2 : WildeQIT.hsNorm (S * N) ^ 2 = (M * σ).trace.re := by
    unfold WildeQIT.hsNorm
    rw [Real.sq_sqrt (by rw [re_trace_conj_mul_self]; positivity)]
    rw [conjTranspose_mul, hS.1.eq, hN.1.eq, ← hNN, ← hSS]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm N (S * (S * N)),
      show N * (N * (S * S)) = (N * N) * (S * S) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm (N * N) (S * S)]
    simp only [Matrix.mul_assoc]
  have e3 : WildeQIT.hsNorm (S * B * N) ^ 2 = (M * (B * σ * B)).trace.re := by
    unfold WildeQIT.hsNorm
    rw [Real.sq_sqrt (by rw [re_trace_conj_mul_self]; positivity)]
    rw [conjTranspose_mul, conjTranspose_mul, hS.1.eq, hN.1.eq, hB.eq, ← hNN, ← hSS]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm N (B * (S * (S * (B * N)))),
      show N * (N * (B * (S * (S * B)))) = (N * N) * (B * (S * (S * B))) by
        simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm (N * N) (B * (S * (S * B)))]
    simp only [Matrix.mul_assoc]
  have hcs := re_trace_mul_le (S * N)ᴴ (S * B * N)
  have hnorm : WildeQIT.hsNorm (S * N)ᴴ = WildeQIT.hsNorm (S * N) := by
    unfold WildeQIT.hsNorm
    rw [conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [hnorm, ← e1] at hcs
  calc (M * σ * B).trace.re ^ 2 ≤ (WildeQIT.hsNorm (S * N) * WildeQIT.hsNorm (S * B * N)) ^ 2 := by
        gcongr
    _ = (M * σ).trace.re * (M * (B * σ * B)).trace.re := by rw [mul_pow, e2, e3]


lemma log2E_mono {a b : ℝ≥0∞} (h : a ≤ b) : log2E a ≤ log2E b := by
  unfold log2E
  by_cases ha0 : a = 0
  · rw [if_pos ha0]; exact bot_le
  by_cases hbt : b = ⊤
  · rw [if_neg (fun h0 => ha0 (le_antisymm (h.trans (le_of_eq h0)) bot_le)), if_pos hbt]
    split_ifs <;> exact le_top
  have hb0 : b ≠ 0 := fun h0 => ha0 (le_antisymm (h.trans (le_of_eq h0)) bot_le)
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top hbt h
  rw [if_neg ha0, if_neg hat, if_neg hb0, if_neg hbt]
  have hapos : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
  exact_mod_cast Real.logb_le_logb_of_le (by norm_num) hapos (ENNReal.toReal_mono hbt h)

/-- (A9)-type estimate: a Hermitian `R ≤ ρ` with `Tr(ρ − R) ≤ η` bounds the measured smooth
collision divergence by `log₂ ‖R‖²_σ`. -/
lemma measColl_le {ρ σ R : Matrix d d ℂ} (η : ℝ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hR : R.IsHermitian) (hRρ : R ≤ ρ) (htr : (ρ - R).trace.re ≤ η) :
    measCollDiv η ρ σ ≤ log2E (buresSq σ R) := by
  have hρR : (ρ - R).PosSemidef := Matrix.le_iff.mp hRρ
  unfold measCollDiv
  refine iSup_le (fun m => iSup₂_le (fun M hM => ?_))
  unfold collDivT
  apply log2E_mono
  set a : Fin m → ℝ := fun i => (M i * R).trace.re with hadef
  set pst : Fin m → ℝ := fun i => max (a i) 0 with hpst
  set p : Fin m → ℝ := fun i => (M i * ρ).trace.re with hpdef
  set q : Fin m → ℝ := fun i => (M i * σ).trace.re with hqdef
  set t : Fin m → ℝ := fun i => (M i).trace.re with htdef
  have hp0 : ∀ i, 0 ≤ p i := fun i => trace_mul_psd_nonneg (hM.1 i) hρ
  have hq0 : ∀ i, 0 ≤ q i := fun i => trace_mul_psd_nonneg (hM.1 i) hσ
  have ht0 : ∀ i, 0 ≤ t i := fun i => (Complex.nonneg_iff.mp (hM.1 i).trace_nonneg).1
  have hap : ∀ i, a i ≤ p i := by
    intro i
    have h1 := trace_mul_psd_nonneg (hM.1 i) hρR
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h1
    simp only [hadef, hpdef]; linarith
  have hfeas : (∀ i, 0 ≤ pst i ∧ pst i ≤ p i) ∧ ∑ i, (p i - pst i) ≤ η := by
    refine ⟨fun i => ⟨le_max_right _ _, max_le (hap i) (hp0 i)⟩, ?_⟩
    have h1 : ∑ i, (p i - pst i) ≤ ∑ i, (p i - a i) :=
      Finset.sum_le_sum (fun i _ => by simp only [hpst]; linarith [le_max_left (a i) 0])
    have h2 : ∑ i, (p i - a i) = (ρ - R).trace.re := by
      simp only [hpdef, hadef, ← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub, ← Complex.re_sum,
        ← trace_sum, ← Finset.sum_mul, hM.2, Matrix.one_mul]
    linarith
  refine (iInf₂_le pst hfeas).trans ?_
  by_cases hinf : buresSq σ R = ⊤
  · rw [hinf]; exact le_top
  set L := (buresSq σ R).toReal with hL
  have hbound : ∀ τ : ℝ, 0 < τ → ∀ B, buresJ (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) B = R →
      (R * B).trace.re ≤ L := by
    intro τ hτ B hB
    have h1 : buresSqAt (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) R ≤ buresSq σ R := by
      unfold buresSq
      exact le_iSup₂ (f := fun (τ : ℝ) (_ : 0 < τ) => buresSqAt (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) R)
        τ hτ
    rw [buresSqAt_eq (posDef_shift hσ hτ) hB] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal hinf).mp h1
  -- the key estimate for each `τ > 0`
  have hkey : ∀ τ : ℝ, 0 < τ →
      (∀ i, pst i ^ 2 ≤ (q i + τ * t i) * L) ∧
      ∑ i, (if q i = 0 then 0 else pst i ^ 2 / (q i + τ * t i)) ≤ L := by
    intro τ hτ
    obtain ⟨B, hB⟩ := buresJ_exists (posDef_shift hσ hτ) R
    have hBh := buresJ_herm (posDef_shift hσ hτ) hR hB
    set στ := σ + (τ : ℂ) • (1 : Matrix d d ℂ) with hστ
    have hστp : στ.PosSemidef := (posDef_shift hσ hτ).posSemidef
    have hBσB : (B * στ * B).PosSemidef := by
      have := hστp.conjTranspose_mul_mul_same B
      rwa [hBh.eq] at this
    have hqτ : ∀ i, (M i * στ).trace.re = q i + τ * t i := by
      intro i
      simp only [hστ, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
        Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hqdef, htdef]
    -- `Re Tr(M R) = Re Tr(M στ B)`
    have haeq : ∀ i, a i = (M i * στ * B).trace.re := by
      intro i
      simp only [hadef]
      rw [← hB]
      unfold buresJ
      have hc : (M i * (B * στ)).trace = star ((M i * στ * B).trace) := by
        rw [← trace_conjTranspose]
        simp only [conjTranspose_mul, hBh.eq, hστp.1.eq, (hM.1 i).1.eq]
        rw [Matrix.trace_mul_comm (M i) (B * στ), Matrix.mul_assoc]
      rw [Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, hc]
      simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re,
        Complex.add_im, Complex.conj_im]
      norm_num
      rw [Matrix.mul_assoc]
      ring
    have hS : ∀ i, 0 ≤ (M i * (B * στ * B)).trace.re := fun i =>
      trace_mul_psd_nonneg (hM.1 i) hBσB
    have hsumS : ∑ i, (M i * (B * στ * B)).trace.re = (R * B).trace.re := by
      rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hM.2, Matrix.one_mul, trace_RB τ hB]
      have e : B * στ * B = B * σ * B + (τ : ℂ) • (B * B) := by
        simp only [hστ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one]
      rw [e, trace_add, trace_smul, smul_eq_mul]
    have hRB := hbound τ hτ B hB
    have hpi : ∀ i, pst i ^ 2 ≤ (q i + τ * t i) * (M i * (B * στ * B)).trace.re := by
      intro i
      by_cases ha : 0 ≤ a i
      · have hpa : pst i = a i := max_eq_left ha
        rw [hpa, haeq i, ← hqτ i]
        rw [haeq i] at ha
        exact cs_effect (hM.1 i) hστp hBh ha
      · have hpa : pst i = 0 := max_eq_right (by linarith)
        rw [hpa]
        have := hS i
        have : 0 ≤ q i + τ * t i := by have := hq0 i; have := ht0 i; positivity
        nlinarith
    have hle1 : ∀ i, (M i * (B * στ * B)).trace.re ≤ L := by
      intro i
      have := Finset.single_le_sum (f := fun j => (M j * (B * στ * B)).trace.re)
        (fun j _ => hS j) (Finset.mem_univ i)
      linarith
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := hpi i
      have h2 : 0 ≤ q i + τ * t i := by have := hq0 i; have := ht0 i; positivity
      calc pst i ^ 2 ≤ (q i + τ * t i) * (M i * (B * στ * B)).trace.re := h1
        _ ≤ (q i + τ * t i) * L := by gcongr; exact hle1 i
    · calc ∑ i, (if q i = 0 then 0 else pst i ^ 2 / (q i + τ * t i))
          ≤ ∑ i, (M i * (B * στ * B)).trace.re := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            split_ifs with hq
            · exact hS i
            · have hpos : 0 < q i + τ * t i := by
                have := lt_of_le_of_ne (hq0 i) (Ne.symm hq); have := ht0 i; positivity
              rw [div_le_iff₀ hpos, mul_comm]
              exact hpi i
        _ = (R * B).trace.re := hsumS
        _ ≤ L := hRB
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  -- (a) no mass where `q = 0`
  have hzero : ∀ i, q i = 0 → pst i = 0 := by
    intro i hq
    by_contra hne
    have hpos : 0 < pst i ^ 2 := by positivity
    set τ := pst i ^ 2 / (2 * (t i * L + 1)) with hτdef
    have htL : 0 ≤ t i * L := mul_nonneg (ht0 i) hL0
    have hτ : 0 < τ := by positivity
    have h1 := (hkey τ hτ).1 i
    rw [hq, zero_add] at h1
    have h2 : τ * t i * L < pst i ^ 2 := by
      rw [hτdef, show pst i ^ 2 / (2 * (t i * L + 1)) * t i * L =
        pst i ^ 2 * (t i * L / (2 * (t i * L + 1))) by ring]
      have : t i * L / (2 * (t i * L + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    linarith
  -- (b) the limit `τ → 0⁺`
  set g : ℝ → ℝ := fun τ => ∑ i, (if q i = 0 then 0 else pst i ^ 2 / (q i + τ * t i)) with hgdef
  have hg0 : g 0 = ∑ i, (if q i = 0 then 0 else pst i ^ 2 / q i) := by
    simp only [hgdef, zero_mul, add_zero]
  have hgt : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    apply tendsto_finsetSum
    intro i _
    by_cases hq : q i = 0
    · simp only [hq, if_true]; exact tendsto_const_nhds
    · simp only [hq, if_false]
      apply Filter.Tendsto.div tendsto_const_nhds
      · exact tendsto_const_nhds.add (Filter.tendsto_id.mul tendsto_const_nhds)
      · simpa using hq
  have hgL : g 0 ≤ L := by
    apply le_of_tendsto hgt
    exact eventually_nhdsWithin_of_forall (fun τ hτ => (hkey τ hτ).2)
  -- (c) conclusion
  have hterm : ∀ i, collTerm (pst i) (q i) =
      ENNReal.ofReal (if q i = 0 then 0 else pst i ^ 2 / q i) := by
    intro i
    unfold collTerm
    by_cases hq : q i = 0
    · rw [if_pos hq, if_pos (hzero i hq), if_pos hq, ENNReal.ofReal_zero]
    · rw [if_neg hq, if_neg hq]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
    split_ifs
    · exact le_refl _
    · exact div_nonneg (sq_nonneg _) (hq0 i))]
  rw [← hg0, ← ENNReal.ofReal_toReal hinf]
  exact ENNReal.ofReal_le_ofReal hgL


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


section CQ

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

lemma cqOp_apply (A : X → Matrix E E ℂ) (p q : X × E) :
    cqOp A p q = if p.1 = q.1 then A p.1 p.2 q.2 else 0 := rfl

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

lemma kron_eq_cqOp (σE : Matrix E E ℂ) :
    (1 : Matrix X X ℂ) ⊗ₖ σE = cqOp (fun _ => σE) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [kroneckerMap_apply, cqOp_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

/-- The key step (A23): every feasible point for `H^ε_min` gives a bound on the measured
divergence. -/
lemma key_step (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (ρ' : Matrix (X × E) (X × E) ℂ) (hρ' : IsSubnorm ρ') (hP : purifiedDist (cqOp ρ) ρ' ≤ ε)
    (l : ℝ) (σE : Matrix E E ℂ) (hσE : IsState σE)
    (hle : ρ' ≤ ((Real.rpow 2 (-l) : ℝ) : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ σE)) :
    measCollDiv (ε ^ 2) (cqOp ρ) ((1 : Matrix X X ℂ) ⊗ₖ σE) ≤
      ((-l + Real.logb 2 (kappa ε) : ℝ) : EReal) := by
  have hσpsd : ((1 : Matrix X X ℂ) ⊗ₖ σE).PosSemidef := by
    rw [kron_eq_cqOp]; exact cqOp_psd (fun _ => hσE.1)
  obtain ⟨Rb, hRh, hRle, -, htr, hbures⟩ := LeftoverQKD.lemma_5.2 ρ ρ'
    ((1 : Matrix X X ℂ) ⊗ₖ σE) (Real.rpow 2 (-l)) hρ hρ' hσpsd hle
    (Or.inr ⟨fun _ => σE, kron_eq_cqOp σE⟩)
  set g := genFidelity (cqOp ρ) ρ' with hgdef
  have hg : 1 - g ^ 2 ≤ ε ^ 2 := by
    unfold purifiedDist at hP
    rw [← hgdef] at hP
    by_cases h : 1 - g ^ 2 ≤ 0
    · nlinarith
    · push_neg at h
      have := Real.sq_sqrt h.le
      nlinarith [Real.sqrt_nonneg (1 - g ^ 2)]
  have hm := measColl_le (ε ^ 2) (cqOp_psd hρ.1) hσpsd hRh hRle (htr.trans hg)
  refine hm.trans ?_
  set lam := Real.rpow 2 (-l) with hlam
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hκ := kappa_pos ε hε0
  calc log2E (buresSq ((1 : Matrix X X ℂ) ⊗ₖ σE) (cqOp Rb))
      ≤ log2E (ENNReal.ofReal (lam * g ^ 2 * (4 - 3 * g ^ 2))) := log2E_mono hbures
    _ ≤ log2E (ENNReal.ofReal (lam * kappa ε)) := by
        apply log2E_mono
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (kappa_bound ε (g ^ 2) hε0 (by linarith)) hlam0.le
    _ = ((-l + Real.logb 2 (kappa ε) : ℝ) : EReal) := by
        unfold log2E
        have hpos : 0 < lam * kappa ε := mul_pos hlam0 hκ
        rw [if_neg (by simpa using hpos), if_neg ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hpos.le, Real.logb_mul hlam0.ne' hκ.ne', hlam]
        congr 1
        rw [show Real.rpow 2 (-l) = (2 : ℝ) ^ (-l) from rfl,
          Real.logb_rpow (by norm_num) (by norm_num)]

end CQ

end LQ3

open LQ3 in
/-- **Proposition 3** (Comparison with smooth min-entropy; arXiv:2609.38306v1, p. 16). Let `ρ_XE`
be a subnormalised classical–quantum state (finite-dimensional) and `0 ≤ ε < √Tr ρ`. Then

(i) `inf_{σ_E ∈ S(E)} D^{ε²,M}_2(ρ_XE ‖ I_X ⊗ σ_E) ≤ −H^ε_min(X|E)_ρ + log₂ κ(ε)` (A10), the
infimum over normalised states `σ_E`;

(ii) `κ(ε) ≤ 4/3` (A11);

(iii) the additive correction tends to zero: `log₂ κ(ε) → 0` as `ε → 0⁺`. -/
theorem solution {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (cqOp ρ).trace.re) :
    (⨅ (σE : Matrix E E ℂ) (_ : IsState σE),
        measCollDiv (ε ^ 2) (cqOp ρ) ((1 : Matrix X X ℂ) ⊗ₖ σE)) ≤
      -smoothHmin ε (cqOp ρ) + ((Real.logb 2 (kappa ε) : ℝ) : EReal) ∧
    kappa ε ≤ 4 / 3 ∧
    Tendsto (fun δ : ℝ => Real.logb 2 (kappa δ)) (𝓝[≥] 0) (𝓝 0) := by
  refine ⟨?_, kappa_le ε, ?_⟩
  · unfold smoothHmin
    apply ereal_aux
    rintro y ⟨ρ', hρ'1, hρ'2, rfl⟩
    unfold minEntropy
    apply ereal_aux
    rintro y ⟨l, σE, rfl, hσE, hle⟩
    calc (⨅ (σE : Matrix E E ℂ) (_ : IsState σE),
          measCollDiv (ε ^ 2) (cqOp ρ) ((1 : Matrix X X ℂ) ⊗ₖ σE))
        ≤ measCollDiv (ε ^ 2) (cqOp ρ) ((1 : Matrix X X ℂ) ⊗ₖ σE) := iInf₂_le σE hσE
      _ ≤ ((-l + Real.logb 2 (kappa ε) : ℝ) : EReal) :=
          key_step ρ hρ ε hε0 ρ' hρ'1 hρ'2 l σE hσE hle
      _ = -(l : EReal) + ((Real.logb 2 (kappa ε) : ℝ) : EReal) := (ereal_coe_aux l _).symm
  · -- `κ(δ) = (1 − δ²)(1 + 3δ²)` near `0`
    have hev : (fun δ : ℝ => Real.logb 2 ((1 - δ ^ 2) * (1 + 3 * δ ^ 2))) =ᶠ[𝓝[≥] 0]
        (fun δ : ℝ => Real.logb 2 (kappa δ)) := by
      have h3 : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
      have : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 / Real.sqrt 3 := Iio_mem_nhds h3
      filter_upwards [nhdsWithin_le_nhds this] with δ hδ
      unfold kappa
      rw [if_pos hδ.le]
    refine Tendsto.congr' hev ?_
    have hc : ContinuousAt (fun δ : ℝ => Real.logb 2 ((1 - δ ^ 2) * (1 + 3 * δ ^ 2))) 0 := by
      apply ContinuousAt.comp (g := Real.logb 2)
      · apply Real.continuousAt_logb; norm_num
      · fun_prop
    have := hc.tendsto
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
      add_zero, mul_one, Real.logb_one] at this
    exact this.mono_left nhdsWithin_le_nhds
