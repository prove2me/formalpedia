-- Prove2me | solution 1 for QNICNoGo.fact_2_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:20:43.299555+00:00
-- url     : https://prove2.me/submissions/1922139a-b7b6-469e-9ee7-74c95424a682

import Definitions.hex_1b.hex_fb.Def_QNICNoGo_Linear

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

lemma re_trace_mul_nonneg'' {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  open scoped MatrixOrder in
  obtain ⟨Cm, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h1 : (star Cm * Cm * B).trace = (Cm * B * Cmᴴ).trace := by
    rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hB.mul_mul_conjTranspose_same Cm).trace_nonneg
  rw [h1]
  exact (Complex.nonneg_iff.mp h2).1

end CQAux39T

namespace CQAux39B

open CQAux39T

/-! ### The block inequality `‖B‖₁ ≤ √(Tr A · Tr C)` for `[[A, B], [B†, C]] ≥ 0` -/

section block

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

lemma real_amgm (x A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → 2 * x ≤ t * A + C / t) : x ≤ Real.sqrt (A * C) := by
  by_contra hcon
  push_neg at hcon
  have hx : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) hcon
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · -- `A = 0`
    have := h (C / x + 1) (by positivity)
    rw [← hA0, mul_zero, zero_add] at this
    have h2 : C / (C / x + 1) < x := by
      rw [div_lt_iff₀ (by positivity)]
      have : C < x * (C / x + 1) := by
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hx), mul_one]; linarith
      linarith
    linarith
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have := h (x / A) (by positivity)
    rw [← hC0, zero_div, add_zero, div_mul_cancel₀ _ (ne_of_gt hApos)] at this
    linarith
  · set t := Real.sqrt C / Real.sqrt A with ht
    have htpos : 0 < t := by positivity
    have := h t htpos
    have e1 : t * A = Real.sqrt (A * C) := by
      rw [ht, Real.sqrt_mul hA]
      have hsA : Real.sqrt A ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt hA]
    have e2 : C / t = Real.sqrt (A * C) := by
      rw [ht, Real.sqrt_mul hA]
      have hsA : Real.sqrt A ≠ 0 := by positivity
      have hsC : Real.sqrt C ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt hC]
    rw [e1, e2] at this
    linarith

lemma block_ineq (A B C : Matrix ρ ρ ℂ) (hM : (Matrix.fromBlocks A B Bᴴ C).PosSemidef) :
    tnc B ≤ Real.sqrt (A.trace.re * C.trace.re) := by
  have hA : A.PosSemidef := by
    have := hM.submatrix (Sum.inl : ρ → ρ ⊕ ρ)
    have e : (Matrix.fromBlocks A B Bᴴ C).submatrix (Sum.inl : ρ → ρ ⊕ ρ) Sum.inl = A := by
      ext i j; rfl
    rwa [e] at this
  have hC : C.PosSemidef := by
    have := hM.submatrix (Sum.inr : ρ → ρ ⊕ ρ)
    have e : (Matrix.fromBlocks A B Bᴴ C).submatrix (Sum.inr : ρ → ρ ⊕ ρ) Sum.inr = C := by
      ext i j; rfl
    rwa [e] at this
  set W := polW B
  have hW1 : (1 - Wᴴ * W).PosSemidef := one_sub_WsW_psd B
  have hkey : ∀ t : ℝ, 0 < t → 2 * tnc B ≤ t * A.trace.re + C.trace.re / t := by
    intro t ht
    set u : ℂ := ((Real.sqrt t : ℝ) : ℂ) with hu
    set v : ℂ := (((Real.sqrt t)⁻¹ : ℝ) : ℂ) with hv
    set R : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) ℂ := Matrix.fromBlocks (u • 1) 0 ((-v) • Wᴴ) 0 with hR
    have hpsd := hM.conjTranspose_mul_mul_same R
    have hsu : star u = u := by rw [hu, Complex.star_def, Complex.conj_ofReal]
    have hsv : star v = v := by rw [hv, Complex.star_def, Complex.conj_ofReal]
    have huu : u * u = ((t : ℝ) : ℂ) := by
      rw [hu, ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
    have hvv : v * v = ((t⁻¹ : ℝ) : ℂ) := by
      rw [hv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt ht.le]
    have huv : u * v = 1 := by
      rw [hu, hv, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
    have hRh : Rᴴ = Matrix.fromBlocks (u • 1) ((-v) • W) 0 0 := by
      rw [hR, Matrix.fromBlocks_conjTranspose]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_conjTranspose, star_neg, hsu, hsv]
    have hexp : Rᴴ * Matrix.fromBlocks A B Bᴴ C * R = Matrix.fromBlocks
        (((t : ℝ) : ℂ) • A - B * Wᴴ - W * Bᴴ + ((t⁻¹ : ℝ) : ℂ) • (W * C * Wᴴ)) 0 0 0 := by
      rw [hRh, hR, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      congr 1
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add,
        smul_smul, Matrix.add_mul, Matrix.mul_assoc]
      rw [← huu, ← hvv]
      have e1 : (-v) * u = -1 := by rw [neg_mul, mul_comm, huv]
      have e2 : u * (-v) = -1 := by rw [mul_neg, huv]
      have e3 : (-v) * (-v) = v * v := by ring
      rw [e1, e2, e3]
      module
    have htr := hpsd.trace_nonneg
    have htrB : ∀ X : Matrix ρ ρ ℂ, (Matrix.fromBlocks X 0 0 0 : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) ℂ).trace =
        X.trace := by
      intro X
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Finset.sum_const_zero, add_zero]
    rw [hexp, htrB] at htr
    have hre := (Complex.nonneg_iff.mp htr).1
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at hre
    have h1 : (B * Wᴴ).trace.re = tnc B := by
      rw [Matrix.trace_mul_comm, traceNorm_eq_polW]
    have h2 : (W * Bᴴ).trace.re = tnc B := by
      rw [← h1, ← Matrix.conjTranspose_conjTranspose W, ← Matrix.conjTranspose_mul,
        Matrix.trace_conjTranspose, Matrix.conjTranspose_conjTranspose]
      simp
    have h3 : (W * C * Wᴴ).trace.re ≤ C.trace.re := by
      have e : C.trace - (W * C * Wᴴ).trace = (C * (1 - Wᴴ * W)).trace := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
        congr 1
        rw [Matrix.trace_mul_comm (W * C) Wᴴ, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      have hnn := re_trace_mul_nonneg'' hC hW1
      rw [← e, Complex.sub_re] at hnn
      linarith
    rw [h1, h2] at hre
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    have : t⁻¹ * (W * C * Wᴴ).trace.re ≤ t⁻¹ * C.trace.re :=
      mul_le_mul_of_nonneg_left h3 htinv.le
    rw [div_eq_inv_mul]
    linarith
  exact real_amgm (tnc B) A.trace.re C.trace.re ((Complex.nonneg_iff.mp hA.trace_nonneg).1)
    ((Complex.nonneg_iff.mp hC.trace_nonneg).1) hkey

end block


lemma block_ineq' {ρ : Type} [Fintype ρ] [DecidableEq ρ] (M : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) ℂ)
    (hM : M.PosSemidef) :
    tnc M.toBlocks₁₂ ≤ Real.sqrt (M.toBlocks₁₁.trace.re * M.toBlocks₂₂.trace.re) := by
  have h21 : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.conjTranspose_apply]
    rw [← Matrix.conjTranspose_apply M, hM.isHermitian.eq]
  have hM' := hM
  rw [← Matrix.fromBlocks_toBlocks M, h21] at hM'
  exact block_ineq _ _ _ hM'

/-! ### Partial trace -/

section ptrace

variable {b c a : Type} [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype a]
  [DecidableEq a]

/-- Partial trace over `c` of an operator on `(b × c) × a`. -/
def ptrC (Z : Matrix ((b × c) × a) ((b × c) × a) ℂ) : Matrix (b × a) (b × a) ℂ :=
  Matrix.of fun p q => ∑ γ : c, Z ((p.1, γ), p.2) ((q.1, γ), q.2)

/-- The equivalence `(b × c) × a ≃ (b × a) × c`. -/
def eqv : (b × c) × a ≃ (b × a) × c where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `X ⊗ 1_c`, reindexed. -/
def liftC (X : Matrix (b × a) (b × a) ℂ) : Matrix ((b × c) × a) ((b × c) × a) ℂ :=
  (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) X (1 : Matrix c c ℂ)).submatrix eqv eqv

lemma trace_liftC_mul (W : Matrix (b × a) (b × a) ℂ) (Z : Matrix ((b × c) × a) ((b × c) × a) ℂ) :
    ((liftC (c := c) W)ᴴ * Z).trace = (Wᴴ * ptrC Z).trace := by
  have hL : ((liftC (c := c) W)ᴴ * Z).trace = ∑ β : b, ∑ γ : c, ∑ j : a, ∑ β' : b, ∑ γ' : c,
      ∑ j' : a, (if γ' = γ then star (W (β', j') (β, j)) * Z ((β', γ'), j') ((β, γ), j) else 0) := by
    simp only [liftC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, eqv, Equiv.coe_fn_mk, Matrix.one_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β' _ =>
        Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun j' _ => ?_
    split_ifs with h <;> simp [h]
  have hR : (Wᴴ * ptrC Z).trace = ∑ β : b, ∑ j : a, ∑ β' : b, ∑ j' : a, ∑ γ : c,
      star (W (β', j') (β, j)) * Z ((β', γ), j') ((β, γ), j) := by
    simp only [ptrC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun β _ => ?_
  -- collapse `γ'` and move `γ` inside
  have h1 : ∀ γ : c, ∀ j : a, ∀ β' : b, (∑ γ' : c, ∑ j' : a,
      (if γ' = γ then star (W (β', j') (β, j)) * Z ((β', γ'), j') ((β, γ), j) else 0)) =
      ∑ j' : a, star (W (β', j') (β, j)) * Z ((β', γ), j') ((β, γ), j) := by
    intro γ j β'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β' _ => ?_
  rw [Finset.sum_comm]

lemma liftC_mul (X Y : Matrix (b × a) (b × a) ℂ) :
    liftC (c := c) X * liftC (c := c) Y = liftC (X * Y) := by
  unfold liftC
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

lemma liftC_conjTranspose (X : Matrix (b × a) (b × a) ℂ) :
    (liftC (c := c) X)ᴴ = liftC Xᴴ := by
  unfold liftC
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

lemma liftC_one : liftC (c := c) (1 : Matrix (b × a) (b × a) ℂ) = 1 := by
  unfold liftC
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma liftC_sub (X Y : Matrix (b × a) (b × a) ℂ) :
    liftC (c := c) (X - Y) = liftC X - liftC Y := by
  unfold liftC
  ext p q
  simp [Matrix.kroneckerMap_apply, sub_mul]

lemma liftC_psd {X : Matrix (b × a) (b × a) ℂ} (hX : X.PosSemidef) :
    (liftC (c := c) X).PosSemidef :=
  (hX.kronecker Matrix.PosSemidef.one).submatrix _

lemma tnc_ptrC_le (Z : Matrix ((b × c) × a) ((b × c) × a) ℂ) : tnc (ptrC Z) ≤ tnc Z := by
  rw [traceNorm_eq_polW]
  set W := polW (ptrC Z)
  have hW := one_sub_WWs_psd (ptrC Z)
  have hW' : (1 - liftC (c := c) W * (liftC (c := c) W)ᴴ).PosSemidef := by
    rw [liftC_conjTranspose, liftC_mul, ← liftC_one, ← liftC_sub]
    exact liftC_psd hW
  rw [← trace_liftC_mul]
  exact (Complex.re_le_norm _).trans (hold_contr _ Z hW')

lemma trace_ptrC (Z : Matrix ((b × c) × a) ((b × c) × a) ℂ) : (ptrC Z).trace = Z.trace := by
  simp only [ptrC, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]

end ptrace


/-! ### Rank-one decomposition from the polar decomposition -/

section svd

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma svd_decomp (X : Matrix κ κ ℂ) : ∃ (σ : κ → ℝ) (x v : κ → κ → ℂ), (∀ k, 0 ≤ σ k) ∧
    ∑ k, σ k = tnc X ∧ (∀ k, (star (x k) ⬝ᵥ x k).re ≤ 1) ∧ (∀ k, (star (v k) ⬝ᵥ v k).re ≤ 1) ∧
    X = ∑ k, ((σ k : ℝ) : ℂ) • Matrix.vecMulVec (x k) (star (v k)) := by
  have hP := absM_psd X
  set V : Matrix κ κ ℂ := (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hP.isHermitian.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hspec : absM X = V * Matrix.diagonal (fun k => (hP.isHermitian.eigenvalues k : ℂ)) * Vᴴ := by
    have := hP.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set W := polW X
  have hW1 : (1 - Wᴴ * W).PosSemidef := one_sub_WsW_psd X
  refine ⟨hP.isHermitian.eigenvalues, fun k => W *ᵥ (fun i => V i k), fun k => fun i => V i k,
    hP.eigenvalues_nonneg, ?_, ?_, ?_, ?_⟩
  · have : tnc X = (absM X).trace.re := rfl
    rw [this, hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  · intro k
    have hv : (star (fun i => V i k) ⬝ᵥ (fun i => V i k)) = 1 := by
      have := congrFun (congrFun hVV k) k
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using this
    have h := hW1.dotProduct_mulVec_nonneg (fun i => V i k)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv] at h
    have e : star (W *ᵥ fun i => V i k) ⬝ᵥ (W *ᵥ fun i => V i k) =
        star (fun i => V i k) ⬝ᵥ ((Wᴴ * W) *ᵥ fun i => V i k) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [e]
    have := (Complex.nonneg_iff.mp h).1
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  · intro k
    have := congrFun (congrFun hVV k) k
    have hv : (star (fun i => V i k) ⬝ᵥ (fun i => V i k)) = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using this
    rw [hv, Complex.one_re]
  · conv_lhs => rw [← polW_abs X, hspec]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, Pi.star_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

end svd


/-! ### Two-positivity -/

section twopos

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

lemma ampR_entry (N : LMap a (b × c)) {e : Type} [Fintype e] [DecidableEq e]
    (X : Matrix (a × e) (a × e) ℂ) (β β' : b × c) (j j' : e) :
    ampR N e X (β, j) (β', j') = N (Matrix.of fun i i' => X (i, j) (i', j')) β β' := rfl

lemma two_pos (N : LMap a (b × c)) (hN : IsCP N) (x y : a × a → ℂ) :
    tnc (ampR N a (Matrix.vecMulVec x (star y))) ≤
      Real.sqrt ((ampR N a (Matrix.vecMulVec x (star x))).trace.re *
        (ampR N a (Matrix.vecMulVec y (star y))).trace.re) := by
  set z : a × (a ⊕ a) → ℂ := fun p => Sum.elim (fun j => x (p.1, j)) (fun j => y (p.1, j)) p.2
    with hz
  have hpsd := hN (a ⊕ a) (Matrix.vecMulVec z (star z)) (Matrix.posSemidef_vecMulVec_self_star z)
  set σ : ((b × c) × a) ⊕ ((b × c) × a) → (b × c) × (a ⊕ a) :=
    Sum.elim (fun p => (p.1, Sum.inl p.2)) (fun p => (p.1, Sum.inr p.2)) with hσ
  set M := (ampR N (a ⊕ a) (Matrix.vecMulVec z (star z))).submatrix σ σ with hMdef
  have hM : M.PosSemidef := hpsd.submatrix σ
  have hblk : ∀ (u v : a × a → ℂ) (fu fv : a → a ⊕ a),
      (∀ i j, z (i, fu j) = u (i, j)) → (∀ i j, z (i, fv j) = v (i, j)) →
      ∀ β β' j j', ampR N (a ⊕ a) (Matrix.vecMulVec z (star z)) (β, fu j) (β', fv j') =
        ampR N a (Matrix.vecMulVec u (star v)) (β, j) (β', j') := by
    intro u v fu fv hu hv β β' j j'
    rw [ampR_entry, ampR_entry]
    have e : (Matrix.of fun i i' => (Matrix.vecMulVec z (star z)) (i, fu j) (i', fv j')) =
        Matrix.of fun i i' => (Matrix.vecMulVec u (star v)) (i, j) (i', j') := by
      ext i i'
      simp only [Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, hu, hv]
    rw [e]
  have hzl : ∀ i j, z (i, Sum.inl j) = x (i, j) := fun _ _ => rfl
  have hzr : ∀ i j, z (i, Sum.inr j) = y (i, j) := fun _ _ => rfl
  have h11 : M.toBlocks₁₁ = ampR N a (Matrix.vecMulVec x (star x)) := by
    ext ⟨β, j⟩ ⟨β', j'⟩
    exact hblk x x Sum.inl Sum.inl hzl hzl β β' j j'
  have h12 : M.toBlocks₁₂ = ampR N a (Matrix.vecMulVec x (star y)) := by
    ext ⟨β, j⟩ ⟨β', j'⟩
    exact hblk x y Sum.inl Sum.inr hzl hzr β β' j j'
  have h22 : M.toBlocks₂₂ = ampR N a (Matrix.vecMulVec y (star y)) := by
    ext ⟨β, j⟩ ⟨β', j'⟩
    exact hblk y y Sum.inr Sum.inr hzr hzr β β' j j'
  have := block_ineq' M hM
  rwa [h11, h12, h22] at this

end twopos

end CQAux39B

namespace CQAux39B

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

lemma tnc_zero' {κ : Type} [Fintype κ] [DecidableEq κ] : tnc (0 : Matrix κ κ ℂ) = 0 := by
  have := CQAux39T.tn_smul (0 : ℂ) (0 : Matrix κ κ ℂ)
  simpa using this

lemma ampR_ptr2 (N : LMap a (b × c)) (X : Matrix (a × a) (a × a) ℂ) :
    ampR (ptr2 ∘ₗ N) a X = ptrC (ampR N a X) := by
  ext ⟨β, j⟩ ⟨β', j'⟩
  simp [ampR, matOfLin, entryL, ptr2, ptrC, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rfl

lemma trace_bound (Ψ : LMap (a × a) (b × a)) : ∃ K : ℝ, ∀ x : a × a → ℂ,
    (star x ⬝ᵥ x).re ≤ 1 → (Ψ (Matrix.vecMulVec x (star x))).trace.re ≤ K := by
  refine ⟨∑ p : a × a, ∑ q : a × a, ‖(Ψ (Matrix.single p q 1)).trace‖, fun x hx => ?_⟩
  have hxp : ∀ p, ‖x p‖ ≤ 1 := by
    intro p
    have h1 : ‖x p‖ ^ 2 ≤ ∑ q, ‖x q‖ ^ 2 :=
      Finset.single_le_sum (f := fun q => ‖x q‖ ^ 2) (fun q _ => sq_nonneg _) (Finset.mem_univ p)
    have h2 : (star x ⬝ᵥ x).re = ∑ q, ‖x q‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have : ‖x p‖ ^ 2 ≤ 1 := by linarith
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hY : Matrix.vecMulVec x (star x) = ∑ p, ∑ q, (x p * star (x q)) • Matrix.single p q (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.vecMulVec x (star x))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [hY, map_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [map_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [map_smul, Matrix.trace_smul, smul_eq_mul]
  calc (x p * star (x q) * (Ψ (Matrix.single p q 1)).trace).re
      ≤ ‖x p * star (x q) * (Ψ (Matrix.single p q 1)).trace‖ := Complex.re_le_norm _
    _ = ‖x p‖ * ‖x q‖ * ‖(Ψ (Matrix.single p q 1)).trace‖ := by
        rw [norm_mul, norm_mul, norm_star]
    _ ≤ 1 * 1 * ‖(Ψ (Matrix.single p q 1)).trace‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul (hxp p) (hxp q) (norm_nonneg _) zero_le_one
    _ = ‖(Ψ (Matrix.single p q 1)).trace‖ := by ring

end CQAux39B

open CQAux39T CQAux39B in
theorem solution {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (N : LMap a (b × c)) (hN : IsCP N) :
    dnorm N = dnorm (ptr2 ∘ₗ N) := by
  set Φ := ampR N a with hΦ
  set Ψ := ampR (ptr2 ∘ₗ N) a with hΨ
  have hΨΦ : ∀ X, Ψ X = ptrC (Φ X) := fun X => ampR_ptr2 N X
  -- the auxiliary supremum `K*`
  set S2 : Set ℝ := {r | ∃ x : a × a → ℂ, (star x ⬝ᵥ x).re ≤ 1 ∧
    r = (Ψ (Matrix.vecMulVec x (star x))).trace.re} with hS2
  have hS2ne : S2.Nonempty := ⟨_, 0, by simp, rfl⟩
  obtain ⟨Kb, hKb⟩ := trace_bound Ψ
  have hS2bdd : BddAbove S2 := ⟨Kb, by rintro r ⟨x, hx, rfl⟩; exact hKb x hx⟩
  set K := sSup S2 with hKdef
  have hK0 : 0 ≤ K := le_csSup hS2bdd ⟨0, by simp, by simp⟩
  have hKx : ∀ x : a × a → ℂ, (star x ⬝ᵥ x).re ≤ 1 →
      (Φ (Matrix.vecMulVec x (star x))).trace.re ≤ K := by
    intro x hx
    rw [← trace_ptrC, ← hΨΦ]
    exact le_csSup hS2bdd ⟨x, hx, rfl⟩
  have hΦpsd : ∀ x : a × a → ℂ, 0 ≤ (Φ (Matrix.vecMulVec x (star x))).trace.re := by
    intro x
    have := (hN a _ (Matrix.posSemidef_vecMulVec_self_star x)).trace_nonneg
    exact (Complex.nonneg_iff.mp this).1
  -- the main estimate
  have hmain : ∀ X, tnc (Φ X) ≤ K * tnc X := by
    intro X
    obtain ⟨σ, x, v, hσ, hsum, hx, hv, hX⟩ := svd_decomp X
    have hrank : ∀ k, tnc (Φ (Matrix.vecMulVec (x k) (star (v k)))) ≤ K := by
      intro k
      refine (two_pos N hN (x k) (v k)).trans ?_
      calc Real.sqrt ((Φ (Matrix.vecMulVec (x k) (star (x k)))).trace.re *
            (Φ (Matrix.vecMulVec (v k) (star (v k)))).trace.re)
          ≤ Real.sqrt (K * K) := Real.sqrt_le_sqrt
            (mul_le_mul (hKx _ (hx k)) (hKx _ (hv k)) (hΦpsd _) hK0)
        _ = K := Real.sqrt_mul_self hK0
    calc tnc (Φ X) = tnc (∑ k, ((σ k : ℝ) : ℂ) • Φ (Matrix.vecMulVec (x k) (star (v k)))) := by
          conv_lhs => rw [hX]
          rw [map_sum]
          simp only [map_smul]
      _ ≤ ∑ k, tnc (((σ k : ℝ) : ℂ) • Φ (Matrix.vecMulVec (x k) (star (v k)))) := tn_sum _ _
      _ = ∑ k, σ k * tnc (Φ (Matrix.vecMulVec (x k) (star (v k)))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [tn_smul, Complex.norm_real, Real.norm_of_nonneg (hσ k)]
      _ ≤ ∑ k, σ k * K := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrank k) (hσ k)
      _ = K * tnc X := by rw [← Finset.sum_mul, hsum, mul_comm]
  -- the two diamond norms
  have hD1 : dnorm N = ⨆ X : Matrix (a × a) (a × a) ℂ, tnc (Φ X) / tnc X := by
    unfold dnorm
    simp only [traceNorm_eq_tnc, hΦ]
  have hD2 : dnorm (ptr2 ∘ₗ N) = ⨆ X : Matrix (a × a) (a × a) ℂ, tnc (Ψ X) / tnc X := by
    unfold dnorm
    simp only [traceNorm_eq_tnc, hΨ]
  have hratio1 : ∀ X : Matrix (a × a) (a × a) ℂ, tnc (Φ X) / tnc X ≤ K := by
    intro X
    rcases eq_or_lt_of_le (tn_nonneg X) with h0 | hpos
    · rw [← h0, div_zero]; exact hK0
    · rw [div_le_iff₀ hpos]; exact hmain X
  have hbdd1 : BddAbove (Set.range fun X : Matrix (a × a) (a × a) ℂ => tnc (Φ X) / tnc X) :=
    ⟨K, by rintro r ⟨X, rfl⟩; exact hratio1 X⟩
  have hratio21 : ∀ X : Matrix (a × a) (a × a) ℂ, tnc (Ψ X) / tnc X ≤ tnc (Φ X) / tnc X := by
    intro X
    apply div_le_div_of_nonneg_right _ (tn_nonneg X)
    rw [hΨΦ]
    exact tnc_ptrC_le _
  have hbdd2 : BddAbove (Set.range fun X : Matrix (a × a) (a × a) ℂ => tnc (Ψ X) / tnc X) :=
    ⟨K, by rintro r ⟨X, rfl⟩; exact (hratio21 X).trans (hratio1 X)⟩
  rw [hD1, hD2]
  apply le_antisymm
  · -- `‖N‖⋄ ≤ K ≤ ‖Tr_C ∘ N‖⋄`
    refine (ciSup_le hratio1).trans ?_
    have hD20 : 0 ≤ ⨆ X : Matrix (a × a) (a × a) ℂ, tnc (Ψ X) / tnc X := by
      refine le_trans ?_ (le_ciSup hbdd2 0)
      simp [tnc_zero']
    refine csSup_le hS2ne ?_
    rintro r ⟨x, hx, rfl⟩
    have h1 : (Ψ (Matrix.vecMulVec x (star x))).trace.re ≤ tnc (Ψ (Matrix.vecMulVec x (star x))) := by
      have hone : (1 - (1 : Matrix (b × a) (b × a) ℂ) * (1 : Matrix (b × a) (b × a) ℂ)ᴴ).PosSemidef := by
        simp only [Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
        exact Matrix.PosSemidef.zero
      have h := hold_contr 1 (Ψ (Matrix.vecMulVec x (star x))) hone
      rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
      exact (Complex.re_le_norm _).trans h
    rcases eq_or_lt_of_le (tn_nonneg (Matrix.vecMulVec x (star x))) with h0 | hpos
    · -- `x = 0`
      have hx0 : Matrix.vecMulVec x (star x) = 0 := by
        have hnorm : (star x ⬝ᵥ x).re = ∑ q, ‖x q‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        have hz := tnc_vecMulVec x
        have hsum : ∑ q, ‖x q‖ ^ 2 = 0 := by
          rw [← hnorm, ← hz, ← h0]
        have hxq : ∀ q, x q = 0 := by
          intro q
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg ‖x q‖)).mp hsum q
            (Finset.mem_univ q)
          simpa using this
        ext p q
        simp [Matrix.vecMulVec_apply, hxq p]
      rw [hx0, map_zero, Matrix.trace_zero, Complex.zero_re]
      exact hD20
    · have h2 := le_ciSup hbdd2 (Matrix.vecMulVec x (star x))
      rw [div_le_iff₀ hpos] at h2
      have h3 : tnc (Matrix.vecMulVec x (star x)) ≤ 1 := by rw [tnc_vecMulVec]; exact hx
      calc (Ψ (Matrix.vecMulVec x (star x))).trace.re
          ≤ tnc (Ψ (Matrix.vecMulVec x (star x))) := h1
        _ ≤ (⨆ X : Matrix (a × a) (a × a) ℂ, tnc (Ψ X) / tnc X) *
            tnc (Matrix.vecMulVec x (star x)) := h2
        _ ≤ (⨆ X : Matrix (a × a) (a × a) ℂ, tnc (Ψ X) / tnc X) * 1 :=
            mul_le_mul_of_nonneg_left h3 hD20
        _ = _ := mul_one _
  · exact ciSup_le fun X => (hratio21 X).trans (le_ciSup hbdd1 X)
