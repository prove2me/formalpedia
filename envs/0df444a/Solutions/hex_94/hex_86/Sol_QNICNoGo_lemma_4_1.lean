-- Prove2me | solution 1 for QNICNoGo.lemma_4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:41:10.377641+00:00
-- url     : https://prove2.me/submissions/5f715ea9-b0f3-4145-a995-99479d13f983
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_14.hex_1c.Def_QNICNoGo_Experiments
import Theorems.hex_a4.hex_ba.Thm_QNICNoGo_claim_4_1_of_lemma_4_1
import Theorems.hex_a6.hex_b5.Thm_QNICNoGo_claim_4_2_of_lemma_4_1
import Theorems.hex_d2.hex_06.Thm_QNICNoGo_claim_4_3_of_lemma_4_1

set_option autoImplicit false

open scoped Matrix ComplexOrder

open QNICNoGo

set_option linter.unusedSectionVars false

/-- The trace norm `Tr √(X†X)` via the continuous functional calculus. -/
noncomputable def tnc {κ : Type} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) : ℝ :=
  (cfc Real.sqrt (Xᴴ * X)).trace.re

open Matrix

namespace CQAux39T

open scoped MatrixOrder ComplexOrder

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma spec_nonneg (M : Matrix κ κ ℂ) : ∀ x ∈ spectrum ℝ (Mᴴ * M), 0 ≤ x := by
  intro x hx
  have hA := posSemidef_conjTranspose_mul_self M
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma sa (M : Matrix κ κ ℂ) : IsSelfAdjoint (Mᴴ * M) :=
  (posSemidef_conjTranspose_mul_self M).isHermitian

lemma fin_cont (M : Matrix κ κ ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (Mᴴ * M)) :=
  Matrix.finite_real_spectrum.continuousOn _

/-- `|M| = (M†M)^{1/2}`. -/
noncomputable def absM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := cfc Real.sqrt (Mᴴ * M)
/-- The pseudo-inverse of `|M|`. -/
noncomputable def pinvM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
/-- The support projection of `M†M`. -/
noncomputable def projM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
/-- The partial isometry of the polar decomposition `M = W |M|`. -/
noncomputable def polW (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := M * pinvM M

lemma pinvM_herm (M : Matrix κ κ ℂ) : (pinvM M)ᴴ = pinvM M := by
  have : IsSelfAdjoint (pinvM M) := cfc_predicate _ _
  exact this

lemma projM_herm (M : Matrix κ κ ℂ) : (projM M)ᴴ = projM M := by
  have : IsSelfAdjoint (projM M) := cfc_predicate _ _
  exact this

lemma pinv_abs (M : Matrix κ κ ℂ) : pinvM M * absM M = projM M := by
  unfold pinvM absM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x hx => ?_
  have hx0 := spec_nonneg M x hx
  split_ifs with h
  · subst h; simp
  · have : Real.sqrt x ≠ 0 := by
      rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
    exact inv_mul_cancel₀ this

lemma mul_projM (M : Matrix κ κ ℂ) : M * projM M = M := by
  have h0 : (M * (1 - projM M))ᴴ * (M * (1 - projM M)) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, projM_herm]
    have e : (1 - projM M) * Mᴴ * (M * (1 - projM M)) = (1 - projM M) * (Mᴴ * M) * (1 - projM M) := by
      simp only [Matrix.mul_assoc]
    rw [e]
    have h1 : (1 - projM M) = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
      unfold projM
      rw [cfc_sub _ _ _ (fin_cont M _) (fin_cont M _), cfc_const_one ℝ (Mᴴ * M) (sa M)]
    rw [h1]
    calc cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) * (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
        = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) *
            cfc (fun x : ℝ => x) (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
          rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
      _ = cfc (fun x : ℝ => (1 - if x = 0 then (0 : ℝ) else 1) * x *
            (1 - if x = 0 then (0 : ℝ) else 1)) (Mᴴ * M) := by
          rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _),
            ← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
      _ = cfc (fun _ : ℝ => (0 : ℝ)) (Mᴴ * M) := by
          refine cfc_congr fun x _ => ?_
          split_ifs with h
          · subst h; simp
          · simp
      _ = 0 := cfc_zero ℝ _
  have h1 := (Matrix.conjTranspose_mul_self_eq_zero).mp h0
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

lemma polW_abs (M : Matrix κ κ ℂ) : polW M * absM M = M := by
  unfold polW
  rw [Matrix.mul_assoc, pinv_abs, mul_projM]

lemma polW_star_polW (M : Matrix κ κ ℂ) : (polW M)ᴴ * polW M = projM M := by
  unfold polW
  rw [Matrix.conjTranspose_mul, pinvM_herm]
  have e : pinvM M * Mᴴ * (M * pinvM M) = pinvM M * (Mᴴ * M) * pinvM M := by
    simp only [Matrix.mul_assoc]
  rw [e]
  unfold pinvM projM
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) := by rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _),
          ← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
    _ = cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonneg M x hx
        split_ifs with h
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹
              = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by rw [h2]
            _ = 1 := by field_simp

lemma polW_star_M (M : Matrix κ κ ℂ) : (polW M)ᴴ * M = absM M := by
  unfold polW
  rw [Matrix.conjTranspose_mul, pinvM_herm, Matrix.mul_assoc]
  unfold pinvM absM
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) := by
        rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
    _ = cfc Real.sqrt (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonneg M x hx
        by_cases h : x = 0
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) := by rw [h2]
            _ = Real.sqrt x := by field_simp

lemma traceNorm_eq_polW (M : Matrix κ κ ℂ) :
    tnc M = ((polW M)ᴴ * M).trace.re := by
  rw [polW_star_M]; rfl

lemma projM_idem (M : Matrix κ κ ℂ) : projM M * projM M = projM M := by
  unfold projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs <;> simp

lemma one_sub_proj_psd {Q : Matrix κ κ ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) :
    (1 - Q).PosSemidef := by
  have : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
    abel
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

lemma pinv_proj (M : Matrix κ κ ℂ) : pinvM M * projM M = pinvM M := by
  unfold pinvM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs with h
  · subst h; simp
  · simp

lemma polW_polW_star_idem (M : Matrix κ κ ℂ) :
    polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) = polW M * (polW M)ᴴ := by
  have e : polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) =
      polW M * ((polW M)ᴴ * polW M) * (polW M)ᴴ := by simp only [Matrix.mul_assoc]
  rw [e, polW_star_polW]
  have h : polW M * projM M = polW M := by
    unfold polW; rw [Matrix.mul_assoc, pinv_proj]
  rw [h]

lemma one_sub_WWs_psd (M : Matrix κ κ ℂ) : (1 - polW M * (polW M)ᴴ).PosSemidef := by
  apply one_sub_proj_psd
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · exact polW_polW_star_idem M

lemma one_sub_WsW_psd (M : Matrix κ κ ℂ) : (1 - (polW M)ᴴ * polW M).PosSemidef := by
  rw [polW_star_polW]
  exact one_sub_proj_psd (projM_herm M) (projM_idem M)

lemma absM_psd (M : Matrix κ κ ℂ) : (absM M).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  unfold absM
  exact cfc_nonneg fun x _ => Real.sqrt_nonneg x


/-- Hölder-type bound: `|Tr(XP)| ≤ s Tr P` for `P ≥ 0` and `X†X ≤ s²`. -/
lemma abs_trace_mul_psd_le (X P : Matrix κ κ ℂ) (hP : P.PosSemidef) (s : ℝ) (hs : 0 ≤ s)
    (hX : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Xᴴ * X).PosSemidef) :
    ‖(X * P).trace‖ ≤ s * P.trace.re := by
  obtain ⟨V, d, hspec, hVV, hVV', hdnn, htrP⟩ : ∃ (V : Matrix κ κ ℂ) (d : κ → ℝ),
      P = V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        (∀ k, 0 ≤ d k) ∧ P.trace.re = ∑ k, d k := by
    refine ⟨(hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ), hP.isHermitian.eigenvalues,
      ?_, ?_, ?_, hP.eigenvalues_nonneg, ?_⟩
    · have := hP.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    · have := (hP.isHermitian.eigenvectorUnitary).2
      rw [Matrix.mem_unitaryGroup_iff'] at this
      exact this
    · have := (hP.isHermitian.eigenvectorUnitary).2
      rw [Matrix.mem_unitaryGroup_iff] at this
      exact this
    · rw [hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      simp
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix κ κ ℂ, Y = Vᴴ * X * V := ⟨_, rfl⟩
  have htr : (X * P).trace = ∑ k, Y k k * (d k : ℂ) := by
    rw [hspec]
    have e : X * (V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ) =
        (X * V * Matrix.diagonal (fun k => (d k : ℂ))) * Vᴴ := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hY, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
  have hpsd : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same V
    have e : Vᴴ * (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Xᴴ * X) * V =
        ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV,
        sub_right_inj, hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      have e2 : Vᴴ * (Xᴴ * V) * (Vᴴ * X * V) = Vᴴ * Xᴴ * (V * Vᴴ) * X * V := by
        simp only [Matrix.mul_assoc]
      rw [e2, hVV', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [e] at h
    exact h
  -- the diagonal entries of `Y` are bounded by `s`
  have hYkk : ∀ k, ‖Y k k‖ ≤ s := by
    intro k
    have h0 : 0 ≤ (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y) k k := hpsd.diag_nonneg
    have hre := (Complex.nonneg_iff.mp h0).1
    have hent : ((((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y) k k).re =
        s ^ 2 - ∑ j, ‖Y j k‖ ^ 2 := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.mul_apply, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hent] at hre
    have hle : ‖Y k k‖ ^ 2 ≤ ∑ j, ‖Y j k‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖Y j k‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    have : ‖Y k k‖ ^ 2 ≤ s ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hs (by norm_num)).mp this
  rw [htr, htrP]
  calc ‖∑ k, Y k k * (d k : ℂ)‖ ≤ ∑ k, ‖Y k k * (d k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k, s * d k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdnn k)]
        exact mul_le_mul_of_nonneg_right (hYkk k) (hdnn k)
    _ = s * ∑ k, d k := by rw [Finset.mul_sum]


lemma psd_smul_nonneg {A : Matrix κ κ ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (((r : ℝ) : ℂ) • A).PosSemidef :=
  hA.smul (Complex.zero_le_real.mpr hr)

/-- **Key estimate.** If `U` is unitary and `‖U − c‖ ≤ s` (in the form `(U−c)†(U−c) ≤ s²`), then
`‖U Z U† − Z‖₁ ≤ 2 s ‖Z‖₁`. -/
lemma conj_sub_bound (U Z : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (c : ℂ) (s : ℝ)
    (hs : 0 ≤ s)
    (hUc : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (U - c • 1)ᴴ * (U - c • 1)).PosSemidef) :
    tnc (U * Z * Uᴴ - Z) ≤ 2 * s * tnc Z := by
  obtain ⟨M, hM⟩ : ∃ M, M = U * Z * Uᴴ - Z := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨W, hW⟩ : ∃ W, W = polW M := ⟨_, rfl⟩
  have hWW : (1 - W * Wᴴ).PosSemidef := by rw [hW]; exact one_sub_WWs_psd M
  obtain ⟨E, hE⟩ : ∃ E, E = U - c • (1 : Matrix κ κ ℂ) := ⟨_, rfl⟩
  rw [← hE] at hUc
  set S : Matrix κ κ ℂ := ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) with hS
  -- the operator `B` with `Tr(W† M) = Tr(B Z)`
  set B : Matrix κ κ ℂ := Uᴴ * Wᴴ * U - Wᴴ with hB
  have htrace : (Wᴴ * M).trace = (B * Z).trace := by
    rw [hM, hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
    congr 1
    rw [show Wᴴ * (U * Z * Uᴴ) = (Wᴴ * U * Z) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  -- `B = U† (A − A')`
  set A : Matrix κ κ ℂ := Wᴴ * E with hA
  set A' : Matrix κ κ ℂ := E * Wᴴ with hA'
  have hBA : B = Uᴴ * (A - A') := by
    rw [hB, hA, hA', hE]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, ← Matrix.mul_assoc, hU1]
    abel
  have hBB : Bᴴ * B = (A - A')ᴴ * (A - A') := by
    rw [hBA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show (A - A')ᴴ * U * (Uᴴ * (A - A')) = (A - A')ᴴ * (U * Uᴴ) * (A - A') by
      simp only [Matrix.mul_assoc], hU2, Matrix.mul_one]
  -- `S − A†A ≥ 0` and `S − A'†A' ≥ 0`
  have hAA : (S - Aᴴ * A).PosSemidef := by
    have e : S - Aᴴ * A = (S - Eᴴ * E) + Eᴴ * (1 - W * Wᴴ) * E := by
      rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [e]
    exact hUc.add (hWW.conjTranspose_mul_mul_same E)
  have hAA' : (S - A'ᴴ * A').PosSemidef := by
    have e : S - A'ᴴ * A' = ((s ^ 2 : ℝ) : ℂ) • (1 - W * Wᴴ) + W * (S - Eᴴ * E) * Wᴴ := by
      rw [hA', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
      abel
    rw [e]
    have h2 := hUc.mul_mul_conjTranspose_same W
    exact (psd_smul_nonneg hWW (sq_nonneg s)).add h2
  -- `4 s² − B†B ≥ 0`
  have hB4 : ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Bᴴ * B).PosSemidef := by
    rw [hBB]
    have e : (((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (A - A')ᴴ * (A - A') =
        ((2 : ℝ) : ℂ) • (S - Aᴴ * A) + ((2 : ℝ) : ℂ) • (S - A'ᴴ * A') + (A + A')ᴴ * (A + A') := by
      rw [hS, Matrix.conjTranspose_sub, Matrix.conjTranspose_add]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, smul_sub,
        smul_add, smul_smul]
      have : ((2 * s) ^ 2 : ℝ) = 2 * s ^ 2 + 2 * s ^ 2 := by ring
      rw [this, Complex.ofReal_add, add_smul]
      simp only [Complex.ofReal_mul]
      module
    rw [e]
    exact ((psd_smul_nonneg hAA (by norm_num)).add (psd_smul_nonneg hAA' (by norm_num))).add
      (posSemidef_conjTranspose_mul_self _)
  -- Hölder with the polar decomposition of `Z`
  obtain ⟨WZ, hWZ⟩ : ∃ WZ, WZ = polW Z := ⟨_, rfl⟩
  have hZ : Z = WZ * absM Z := by rw [hWZ, polW_abs]
  have hWZ1 : (1 - WZᴴ * WZ).PosSemidef := by rw [hWZ]; exact one_sub_WsW_psd Z
  have hX : ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (B * WZ)ᴴ * (B * WZ)).PosSemidef := by
    have e : (((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (B * WZ)ᴴ * (B * WZ) =
        WZᴴ * ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Bᴴ * B) * WZ +
          (((2 * s) ^ 2 : ℝ) : ℂ) • (1 - WZᴴ * WZ) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_sub, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hB4.conjTranspose_mul_mul_same WZ).add (psd_smul_nonneg hWZ1 (sq_nonneg _))
  have hmain := abs_trace_mul_psd_le (B * WZ) (absM Z) (absM_psd Z) (2 * s) (by linarith) hX
  have htrZ : (B * Z).trace = (B * WZ * absM Z).trace := by
    conv_lhs => rw [hZ]
    rw [Matrix.mul_assoc]
  rw [traceNorm_eq_polW, ← hW, htrace, htrZ]
  calc ((B * WZ * absM Z).trace).re ≤ ‖(B * WZ * absM Z).trace‖ := Complex.re_le_norm _
    _ ≤ 2 * s * (absM Z).trace.re := hmain
    _ = 2 * s * tnc Z := rfl



end CQAux39T

namespace CQAux39T

open scoped MatrixOrder ComplexOrder

section tn

variable {κ : Type} [Fintype κ] [DecidableEq κ]

local notation "N" => tnc

lemma hold_contr (W Z : Matrix κ κ ℂ) (hW : (1 - W * Wᴴ).PosSemidef) :
    ‖(Wᴴ * Z).trace‖ ≤ N Z := by
  obtain ⟨WZ, hWZ⟩ : ∃ WZ, WZ = polW Z := ⟨_, rfl⟩
  have hZ : Z = WZ * absM Z := by rw [hWZ, polW_abs]
  have hWZ1 : (1 - WZᴴ * WZ).PosSemidef := by rw [hWZ]; exact one_sub_WsW_psd Z
  have hX : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (Wᴴ * WZ)ᴴ * (Wᴴ * WZ)).PosSemidef := by
    have e : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (Wᴴ * WZ)ᴴ * (Wᴴ * WZ)) =
        WZᴴ * (1 - W * Wᴴ) * WZ + (1 - WZᴴ * WZ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [one_pow, Complex.ofReal_one, one_smul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hW.conjTranspose_mul_mul_same WZ).add hWZ1
  have h := abs_trace_mul_psd_le (Wᴴ * WZ) (absM Z) (absM_psd Z) 1 zero_le_one hX
  rw [one_mul] at h
  have e2 : (Wᴴ * Z).trace = (Wᴴ * WZ * absM Z).trace := by
    conv_lhs => rw [hZ]
    rw [Matrix.mul_assoc]
  rw [e2]
  exact h

lemma tn_nonneg (A : Matrix κ κ ℂ) : 0 ≤ N A := by
  have h := (absM_psd A).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

lemma tn_add (A B : Matrix κ κ ℂ) : N (A + B) ≤ N A + N B := by
  rw [traceNorm_eq_polW]
  have hW := one_sub_WWs_psd (A + B)
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := hold_contr (polW (A + B)) A hW
  have h2 := hold_contr (polW (A + B)) B hW
  have h3 := Complex.re_le_norm ((polW (A + B))ᴴ * A).trace
  have h4 := Complex.re_le_norm ((polW (A + B))ᴴ * B).trace
  linarith

lemma tn_conj_unitary (U Y : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    N (U * Y * Uᴴ) ≤ N Y := by
  rw [traceNorm_eq_polW]
  set W := polW (U * Y * Uᴴ) with hWdef
  have hW := one_sub_WWs_psd (U * Y * Uᴴ)
  rw [← hWdef] at hW
  set V := Uᴴ * W * U with hV
  have hVc : (1 - V * Vᴴ).PosSemidef := by
    have hU2' : ∀ X : Matrix κ κ ℂ, U * (Uᴴ * X) = X := by
      intro X; rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
    have e : 1 - V * Vᴴ = Uᴴ * (1 - W * Wᴴ) * U := by
      rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1]
      simp only [Matrix.mul_assoc, hU2']
    rw [e]
    have := hW.conjTranspose_mul_mul_same U
    exact this
  have htr : (Wᴴ * (U * Y * Uᴴ)).trace = (Vᴴ * Y).trace := by
    rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show Wᴴ * (U * Y * Uᴴ) = (Wᴴ * U * Y) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact (Complex.re_le_norm _).trans (hold_contr V Y hVc)

lemma absM_smul (c : ℂ) (A : Matrix κ κ ℂ) : absM (c • A) = (‖c‖ : ℂ) • absM A := by
  unfold absM
  have e : (c • A)ᴴ * (c • A) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [e, Complex.coe_smul, ← cfc_comp_smul (‖c‖ ^ 2) Real.sqrt (Aᴴ * A)
    Real.continuous_sqrt.continuousOn (sa A)]
  rw [cfc_congr (g := fun x => ‖c‖ * Real.sqrt x) (fun x hx => by
    simp only [smul_eq_mul]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])]
  rw [cfc_const_mul _ _ _ (fin_cont A _), Complex.coe_smul]

lemma tn_smul (c : ℂ) (A : Matrix κ κ ℂ) : N (c • A) = ‖c‖ * N A := by
  show (absM (c • A)).trace.re = ‖c‖ * (absM A).trace.re
  rw [absM_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma tn_neg (A : Matrix κ κ ℂ) : N (-A) = N A := by
  rw [show -A = (-1 : ℂ) • A by simp, tn_smul]
  simp

lemma tn_sub_comm (A B : Matrix κ κ ℂ) : N (A - B) = N (B - A) := by
  rw [← tn_neg, neg_sub]

lemma tn_sum {ι' : Type} (s : Finset ι') (f : ι' → Matrix κ κ ℂ) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : Matrix κ κ ℂ) = (0 : ℂ) • (0 : Matrix κ κ ℂ) by simp, tn_smul]
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (tn_add _ _).trans (by linarith)

end tn


section bridge

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma traceNorm_eq_tnc (X : Matrix κ κ ℂ) : QNICNoGo.traceNorm X = tnc X := by
  unfold QNICNoGo.traceNorm tnc
  set hA := Matrix.isHermitian_conjTranspose_mul_self X
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix κ κ ℂ := (hA.eigenvectorUnitary : Matrix κ κ ℂ)
  have hUU : star U * U = 1 := by
    have := (hA.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  simp

/-- For `Y ≥ 0`, `‖Y‖₁ = Tr Y`. -/
lemma tnc_psd {Y : Matrix κ κ ℂ} (hY : Y.PosSemidef) : tnc Y = Y.trace.re := by
  apply le_antisymm
  · rw [traceNorm_eq_polW]
    have hW := one_sub_WWs_psd Y
    have hX : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) -
        ((polW Y)ᴴ)ᴴ * (polW Y)ᴴ).PosSemidef := by
      rw [Matrix.conjTranspose_conjTranspose]
      simpa using hW
    have h := abs_trace_mul_psd_le (polW Y)ᴴ Y hY 1 zero_le_one hX
    rw [one_mul] at h
    exact (Complex.re_le_norm _).trans h
  · have h1 : (1 - (1 : Matrix κ κ ℂ) * (1 : Matrix κ κ ℂ)ᴴ).PosSemidef := by
      simp only [Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
      exact Matrix.PosSemidef.zero
    have h := hold_contr 1 Y h1
    rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
    exact (Complex.re_le_norm _).trans h

lemma tnc_vecMulVec (x : κ → ℂ) : tnc (Matrix.vecMulVec x (star x)) = (star x ⬝ᵥ x).re := by
  rw [tnc_psd (Matrix.posSemidef_vecMulVec_self_star x), Matrix.trace_vecMulVec,
    dotProduct_comm]

end bridge

end CQAux39T

namespace L41

open CQAux39T

open scoped Matrix ComplexOrder

section TN

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Entries of a contraction are bounded by one. -/
lemma entry_le_of_contr (W : Matrix κ κ ℂ) (hW : (1 - Wᴴ * W).PosSemidef) (i j : κ) :
    ‖W i j‖ ≤ 1 := by
  have hd := hW.diag_nonneg (i := j)
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply] at hd
  have hsum : (∑ k, (Wᴴ) j k * W k j).re = ∑ k, ‖W k j‖ ^ 2 := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    norm_cast
  have h1 : (∑ k, (Wᴴ) j k * W k j).re ≤ 1 := by
    have := (Complex.le_def.mp hd).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.one_re] at this
    linarith
  rw [hsum] at h1
  have h2 : ‖W i j‖ ^ 2 ≤ ∑ k, ‖W k j‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖W k j‖ ^ 2) (fun k _ => by positivity)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (W i j)]

/-- `‖Y‖₁ ≤ ∑_{ij} |Y_{ij}|`. -/
lemma tn_le_sum_entries (Y : Matrix κ κ ℂ) : tnc Y ≤ ∑ i, ∑ j, ‖Y i j‖ := by
  rw [traceNorm_eq_polW]
  set W := polW Y
  have hW : (1 - Wᴴ * W).PosSemidef := one_sub_WsW_psd Y
  have htr : (Wᴴ * Y).trace = ∑ i, ∑ j, star (W j i) * Y j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [htr]
  calc (∑ i, ∑ j, star (W j i) * Y j i).re ≤ ‖∑ i, ∑ j, star (W j i) * Y j i‖ :=
        Complex.re_le_norm _
    _ ≤ ∑ i, ‖∑ j, star (W j i) * Y j i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖star (W j i) * Y j i‖ := Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖Y j i‖ := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [norm_mul, norm_star]
        calc ‖W j i‖ * ‖Y j i‖ ≤ 1 * ‖Y j i‖ :=
              mul_le_mul_of_nonneg_right (entry_le_of_contr W hW j i) (norm_nonneg _)
          _ = ‖Y j i‖ := one_mul _
    _ = ∑ i, ∑ j, ‖Y i j‖ := Finset.sum_comm

/-- `|X_{ij}| ≤ ‖X‖₁`. -/
lemma entry_le_tn (X : Matrix κ κ ℂ) (i j : κ) : ‖X i j‖ ≤ tnc X := by
  have hW : (1 - Matrix.single i j (1 : ℂ) * (Matrix.single i j (1 : ℂ))ᴴ).PosSemidef := by
    rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    exact one_sub_proj_psd (by rw [Matrix.conjTranspose_single, star_one])
      (by rw [Matrix.single_mul_single_same, mul_one])
  have h := hold_contr _ X hW
  have htr : ((Matrix.single i j (1 : ℂ))ᴴ * X).trace = X i j := by
    rw [Matrix.conjTranspose_single, star_one]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro c _
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr] at h
  exact h

end TN

section DN

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma ampR_add (N₁ N₂ : LMap a b) (X : Matrix (a × a) (a × a) ℂ) :
    ampR (N₁ + N₂) a X = ampR N₁ a X + ampR N₂ a X := by
  ext i j
  simp [ampR, matOfLin, entryL]

lemma ampR_neg (N : LMap a b) (X : Matrix (a × a) (a × a) ℂ) :
    ampR (-N) a X = -ampR N a X := by
  ext i j
  simp [ampR, matOfLin, entryL]

/-- The ratios defining the diamond norm are bounded. -/
lemma ratio_bdd (N : LMap a b) :
    BddAbove (Set.range fun X : Matrix (a × a) (a × a) ℂ =>
      QNICNoGo.traceNorm (ampR N a X) / QNICNoGo.traceNorm X) := by
  set L : LMap (a × a) (b × a) := ampR N a
  set Kc : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, ‖L (Matrix.single k l 1) i j‖ with hKc
  have hK0 : 0 ≤ Kc := by positivity
  refine ⟨Kc, ?_⟩
  rintro _ ⟨X, rfl⟩
  show QNICNoGo.traceNorm (L X) / QNICNoGo.traceNorm X ≤ Kc
  have hbound : QNICNoGo.traceNorm (L X) ≤ Kc * QNICNoGo.traceNorm X := by
    rw [traceNorm_eq_tnc, traceNorm_eq_tnc]
    have hX : X = ∑ k, ∑ l, X k l • Matrix.single k l (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    have hLX : ∀ i j, (L X) i j = ∑ k, ∑ l, X k l * L (Matrix.single k l 1) i j := by
      intro i j
      conv_lhs => rw [hX]
      simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc tnc (L X) ≤ ∑ i, ∑ j, ‖(L X) i j‖ := tn_le_sum_entries _
      _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, ‖L (Matrix.single k l 1) i j‖ * tnc X := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          rw [hLX]
          calc ‖∑ k, ∑ l, X k l * L (Matrix.single k l 1) i j‖
              ≤ ∑ k, ‖∑ l, X k l * L (Matrix.single k l 1) i j‖ := norm_sum_le _ _
            _ ≤ ∑ k, ∑ l, ‖X k l * L (Matrix.single k l 1) i j‖ :=
                Finset.sum_le_sum (fun k _ => norm_sum_le _ _)
            _ ≤ ∑ k, ∑ l, ‖L (Matrix.single k l 1) i j‖ * tnc X := by
                apply Finset.sum_le_sum; intro k _
                apply Finset.sum_le_sum; intro l _
                rw [norm_mul, mul_comm]
                exact mul_le_mul_of_nonneg_left (entry_le_tn X k l) (norm_nonneg _)
      _ = Kc * tnc X := by
          rw [hKc]; simp only [Finset.sum_mul]
  by_cases h0 : QNICNoGo.traceNorm X = 0
  · rw [h0, div_zero]; exact hK0
  · have hpos : 0 < QNICNoGo.traceNorm X := by
      rw [traceNorm_eq_tnc] at h0 ⊢
      exact lt_of_le_of_ne (tn_nonneg X) (Ne.symm h0)
    rw [div_le_iff₀ hpos]
    exact hbound

lemma ratio_le_dnorm (N : LMap a b) (X : Matrix (a × a) (a × a) ℂ) :
    QNICNoGo.traceNorm (ampR N a X) / QNICNoGo.traceNorm X ≤ dnorm N :=
  le_ciSup (ratio_bdd N) X

lemma dnorm_add_le (N₁ N₂ : LMap a b) : dnorm (N₁ + N₂) ≤ dnorm N₁ + dnorm N₂ := by
  apply ciSup_le
  intro X
  rw [ampR_add]
  have h1 := ratio_le_dnorm N₁ X
  have h2 := ratio_le_dnorm N₂ X
  have htri : QNICNoGo.traceNorm (ampR N₁ a X + ampR N₂ a X) ≤
      QNICNoGo.traceNorm (ampR N₁ a X) + QNICNoGo.traceNorm (ampR N₂ a X) := by
    rw [traceNorm_eq_tnc, traceNorm_eq_tnc, traceNorm_eq_tnc]
    exact tn_add _ _
  have hX0 : 0 ≤ QNICNoGo.traceNorm X := by rw [traceNorm_eq_tnc]; exact tn_nonneg X
  calc QNICNoGo.traceNorm (ampR N₁ a X + ampR N₂ a X) / QNICNoGo.traceNorm X
      ≤ (QNICNoGo.traceNorm (ampR N₁ a X) + QNICNoGo.traceNorm (ampR N₂ a X)) /
          QNICNoGo.traceNorm X := div_le_div_of_nonneg_right htri hX0
    _ = QNICNoGo.traceNorm (ampR N₁ a X) / QNICNoGo.traceNorm X +
          QNICNoGo.traceNorm (ampR N₂ a X) / QNICNoGo.traceNorm X := add_div _ _ _
    _ ≤ dnorm N₁ + dnorm N₂ := add_le_add h1 h2

lemma dnorm_neg (N : LMap a b) : dnorm (-N) = dnorm N := by
  unfold dnorm
  congr 1
  ext X
  rw [ampR_neg]
  simp only [traceNorm_eq_tnc, tn_neg]

end DN

lemma negl_add {ν₁ ν₂ : ℕ → ℝ} (h₁ : PPADSIS.SubexpSIS.Negligible ν₁)
    (h₂ : PPADSIS.SubexpSIS.Negligible ν₂) : PPADSIS.SubexpSIS.Negligible (ν₁ + ν₂) := by
  refine ⟨fun lam => add_nonneg (h₁.1 lam) (h₂.1 lam), fun c hc => ?_⟩
  obtain ⟨l₁, hl₁⟩ := h₁.2 (c + 1) (by linarith)
  obtain ⟨l₂, hl₂⟩ := h₂.2 (c + 1) (by linarith)
  refine ⟨max (max l₁ l₂) 2, fun lam hlam => ?_⟩
  have hlam1 : l₁ ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlam
  have hlam2 : l₂ ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlam
  have hlam3 : (2 : ℝ) ≤ lam := by exact_mod_cast le_trans (le_max_right _ _) hlam
  have hpos : (0 : ℝ) < lam := by linarith
  have e : (lam : ℝ) ^ (-(c + 1)) = (lam : ℝ) ^ (-c) * (lam : ℝ)⁻¹ := by
    rw [neg_add, Real.rpow_add hpos, Real.rpow_neg_one]
  have hb : (lam : ℝ) ^ (-c) * (lam : ℝ)⁻¹ ≤ (lam : ℝ) ^ (-c) * (1 / 2) := by
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hpos.le _)
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hlam3
  have h1 := hl₁ lam hlam1
  have h2 := hl₂ lam hlam2
  rw [e] at h1 h2
  simp only [Pi.add_apply]
  linarith

end L41

open L41 in
/-- **Lemma 4.1** (deferral lemma, p. 13). Let `(Gen, Enc, Dec)` be a SKQES with QCA security and
`A : L(C ⊗ R) → L(C ⊗ R)` a quantum channel. Then `‖Exp^A_real − Exp^A_defer‖⋄ ≤ negl(n)`. -/
theorem solution {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (Q : CanonQES K R M T) (hQ : QCASecure Q)
    {r : ℕ → Type} [∀ n, Fintype (r n)] [∀ n, DecidableEq (r n)]
    (A : ∀ n, LMap ((M n × T n) × r n) ((M n × T n) × r n)) (hA : ∀ n, IsChannel (A n)) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ n, dnorm (Q.expReal n (A n) - Q.expDefer n (A n)) ≤ ν n := by
  obtain ⟨ν₁, h₁, b₁⟩ := claim_4_1_of_lemma_4_1 Q hQ A hA
  obtain ⟨ν₂, h₂, b₂⟩ := claim_4_2_of_lemma_4_1 Q hQ A hA
  obtain ⟨ν₃, h₃, b₃⟩ := claim_4_3_of_lemma_4_1 Q hQ A hA
  refine ⟨ν₁ + ν₂ + ν₃, negl_add (negl_add h₁ h₂) h₃, fun n => ?_⟩
  have e : Q.expReal n (A n) - Q.expDefer n (A n) =
      -((Q.expDefer n (A n) - Q.hybDefer1 n (A n)) + (Q.hybDefer1 n (A n) - Q.hybDefer2 n (A n)) +
        (Q.hybDefer2 n (A n) - Q.expReal n (A n))) := by abel
  rw [e, dnorm_neg]
  have := dnorm_add_le (Q.expDefer n (A n) - Q.hybDefer1 n (A n) +
    (Q.hybDefer1 n (A n) - Q.hybDefer2 n (A n))) (Q.hybDefer2 n (A n) - Q.expReal n (A n))
  have := dnorm_add_le (Q.expDefer n (A n) - Q.hybDefer1 n (A n))
    (Q.hybDefer1 n (A n) - Q.hybDefer2 n (A n))
  have := b₁ n
  have := b₂ n
  have := b₃ n
  simp only [Pi.add_apply]
  linarith
