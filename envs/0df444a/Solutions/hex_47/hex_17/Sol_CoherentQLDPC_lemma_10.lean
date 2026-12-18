-- Prove2me | solution 1 for CoherentQLDPC.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:49:21.964437+00:00
-- url     : https://prove2.me/submissions/73fa5dcc-e22f-48c2-a263-74d3ee21b98c

import Mathlib
import Definitions.hex_b0.hex_ab.Def_CoherentQLDPC_Channels

open Matrix
open scoped ENNReal

open CoherentQLDPC

set_option linter.unusedSectionVars false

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
    QAlgorithms.traceNorm M = ((polW M)ᴴ * M).trace.re := by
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
    QAlgorithms.traceNorm (U * Z * Uᴴ - Z) ≤ 2 * s * QAlgorithms.traceNorm Z := by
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
    _ = 2 * s * QAlgorithms.traceNorm Z := rfl


/-! ### The gate `u = e^{−iηh}` in an eigenbasis of `h` -/

section gate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma eig_abs_le {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (hn : opNorm h ≤ 1) (k : ι) :
    |hh.eigenvalues k| ≤ 1 := by
  have hv := hh.mulVec_eigenvectorBasis k
  have hnorm : ‖hh.eigenvectorBasis k‖ = 1 := hh.eigenvectorBasis.orthonormal.1 k
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) h (hh.eigenvectorBasis k) =
      ((hh.eigenvalues k : ℝ) : ℂ) • hh.eigenvectorBasis k := by
    show WithLp.toLp 2 (h *ᵥ (hh.eigenvectorBasis k).ofLp) = _
    rw [hv]
    rfl
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℂ) h).le_opNorm (hh.eigenvectorBasis k)
  rw [h1, norm_smul, hnorm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h2
  exact h2.trans hn

/-- Conjugation of diagonal matrices by a unitary. -/
noncomputable def cd (V : Matrix ι ι ℂ) (a : ι → ℂ) : Matrix ι ι ℂ := V * Matrix.diagonal a * Vᴴ

lemma cd_mul {V : Matrix ι ι ℂ} (hVV : Vᴴ * V = 1) (a b : ι → ℂ) :
    cd V a * cd V b = cd V (fun k => a k * b k) := by
  unfold cd
  rw [show V * Matrix.diagonal a * Vᴴ * (V * Matrix.diagonal b * Vᴴ) =
    V * Matrix.diagonal a * (Vᴴ * V) * Matrix.diagonal b * Vᴴ by simp only [Matrix.mul_assoc],
    hVV, Matrix.mul_one, Matrix.mul_assoc V, Matrix.diagonal_mul_diagonal]

lemma cd_conjTranspose (V : Matrix ι ι ℂ) (a : ι → ℂ) :
    (cd V a)ᴴ = cd V (fun k => star (a k)) := by
  unfold cd
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

lemma cd_const {V : Matrix ι ι ℂ} (hVV' : V * Vᴴ = 1) (c : ℂ) :
    cd V (fun _ => c) = c • (1 : Matrix ι ι ℂ) := by
  unfold cd
  rw [show Matrix.diagonal (fun _ : ι => c) = c • (1 : Matrix ι ι ℂ) by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV']

lemma cd_sub (V : Matrix ι ι ℂ) (a b : ι → ℂ) :
    cd V a - cd V b = cd V (fun k => a k - b k) := by
  unfold cd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

/-- `e^{−iηh} = V diag(e^{−iηλ_k}) V†`. -/
lemma exp_eq_cd {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (η : ℝ) :
    NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) =
      cd (hh.eigenvectorUnitary : Matrix ι ι ℂ)
        (fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ))) := by
  set V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hVV' : V * Vᴴ = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have hspec : h = V * Matrix.diagonal (fun k => (hh.eigenvalues k : ℂ)) * Vᴴ := by
    have := hh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  let Vu : (Matrix ι ι ℂ)ˣ := ⟨V, Vᴴ, hVV', hVV⟩
  have e1 : (-(Complex.I * (η : ℂ))) • h =
      (Vu : Matrix ι ι ℂ) * Matrix.diagonal (fun k => (-(Complex.I * (η : ℂ))) *
        (hh.eigenvalues k : ℂ)) * ((Vu⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    show _ = V * _ * Vᴴ
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hfun : NormedSpace.exp (fun k => (-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ)) =
      fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ)) := by
    funext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [e1, Matrix.exp_units_conj, Matrix.exp_diagonal, hfun]
  rfl

lemma norm_exp_sub_cos_sq (η lam : ℝ) (hlam : |lam| ≤ 1) (hη : |η| ≤ Real.pi / 2) :
    ‖Complex.exp ((-(Complex.I * (η : ℂ))) * (lam : ℂ)) - (Real.cos |η| : ℂ)‖ ^ 2 ≤
      Real.sin |η| ^ 2 := by
  have e : (-(Complex.I * (η : ℂ))) * (lam : ℂ) = ((-(η * lam) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring_nf
  have hc : Real.cos |η| ≤ Real.cos (η * lam) := by
    rw [← Real.cos_abs (η * lam)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    · linarith [Real.pi_pos, abs_nonneg η]
    · rw [abs_mul]
      calc |η| * |lam| ≤ |η| * 1 := mul_le_mul_of_nonneg_left hlam (abs_nonneg _)
        _ = |η| := mul_one _
  have hc0 : 0 ≤ Real.cos |η| :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos, abs_nonneg η]) hη
  have h1 := Real.sin_sq_add_cos_sq (η * lam)
  have h2 := Real.sin_sq_add_cos_sq |η|
  simp only [Real.cos_neg, Real.sin_neg]
  nlinarith [mul_le_mul_of_nonneg_left hc hc0]

end gate

end CQAux39T

namespace CQAux39T

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma stab_eq (u : Matrix ι ι ℂ) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    RandomDimReduction.Channel.stabilize (Ad u - id) Y =
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u * Y *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u)ᴴ - Y := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  unfold RandomDimReduction.Channel.stabilize
  show (u * (Matrix.of fun x y => Y (i1, x) (j1, y)) * uᴴ -
      (Matrix.of fun x y => Y (i1, x) (j1, y))) i2 j2 = _
  simp only [Matrix.sub_apply, Matrix.of_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    star_mul', Finset.sum_mul]
  have hR : ∀ x x1 : ι, (∑ x2 : ι, ∑ x3 : ι, if i1 = x2 then u i2 x3 * Y (x2, x3) (x, x1) *
      star (if j1 = x then u j2 x1 else 0) else 0) =
      ∑ x3 : ι, u i2 x3 * Y (i1, x3) (x, x1) * star (if j1 = x then u j2 x1 else 0) := by
    intro x x1
    rw [Finset.sum_eq_single i1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hR]
  have hR2 : (∑ x : ι, ∑ x1 : ι, ∑ x3 : ι, u i2 x3 * Y (i1, x3) (x, x1) *
      star (if j1 = x then u j2 x1 else 0)) =
      ∑ x1 : ι, ∑ x3 : ι, u i2 x3 * Y (i1, x3) (j1, x1) * star (u j2 x1) := by
    rw [Finset.sum_eq_single j1]
    · simp only [if_true]
    · intro b _ hb
      have : (j1 = b) = False := by simp [Ne.symm hb]
      simp only [this, if_false, star_zero, mul_zero, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR2]

end CQAux39T

open scoped ComplexOrder

open CQAux39T in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ) (hh : h.IsHermitian)
    (hn : opNorm h ≤ 1) (η : ℝ) (hη : |η| ≤ Real.pi / 2) :
    dnorm (Ad (NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h)) - id) ≤
      ENNReal.ofReal (2 * Real.sin |η|) := by
  set u := NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) with hu
  set V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hVV' : V * Vᴴ = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  set e : ι → ℂ := fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ))
    with he
  have hucd : u = cd V e := exp_eq_cd hh η
  have hnorm_e : ∀ k, ‖e k‖ = 1 := by
    intro k
    have : (-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ) =
        ((-(η * hh.eigenvalues k) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [he, this, Complex.norm_exp_ofReal_mul_I]
  have hse : ∀ k, star (e k) * e k = 1 := by
    intro k
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm_e k]
    norm_num
  have hes : ∀ k, e k * star (e k) = 1 := fun k => by rw [mul_comm]; exact hse k
  have hu1 : uᴴ * u = 1 := by
    rw [hucd, cd_conjTranspose, cd_mul hVV]
    simp only [hse]
    rw [cd_const hVV', one_smul]
  have hu2 : u * uᴴ = 1 := by
    rw [hucd, cd_conjTranspose, cd_mul hVV]
    simp only [hes]
    rw [cd_const hVV', one_smul]
  set c : ℝ := Real.cos |η| with hc
  set s : ℝ := Real.sin |η| with hs
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg η)
    (by linarith [Real.pi_pos])
  -- `(u − c)†(u − c) ≤ s²`
  have huc : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      (u - (c : ℂ) • 1)ᴴ * (u - (c : ℂ) • 1)).PosSemidef := by
    have e1 : u - (c : ℂ) • 1 = cd V (fun k => e k - c) := by
      rw [hucd, ← cd_const hVV' (c : ℂ), cd_sub]
    have e2 : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (u - (c : ℂ) • 1)ᴴ * (u - (c : ℂ) • 1)) =
        cd V (fun k => ((s ^ 2 - ‖e k - c‖ ^ 2 : ℝ) : ℂ)) := by
      rw [e1, cd_conjTranspose, cd_mul hVV, ← cd_const hVV', cd_sub]
      congr 1
      funext k
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [e2]
    unfold cd
    have hd : (Matrix.diagonal (fun k => ((s ^ 2 - ‖e k - c‖ ^ 2 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k
      rw [Complex.zero_le_real, sub_nonneg]
      exact norm_exp_sub_cos_sq η (hh.eigenvalues k) (eig_abs_le hh hn k) hη
    have := hd.conjTranspose_mul_mul_same Vᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at this
  -- the stabilized unitary `1 ⊗ u`
  set U : Matrix (ι × ι) (ι × ι) ℂ :=
    Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u with hU
  have hU1 : Uᴴ * U = 1 := by
    rw [hU, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu1, Matrix.one_kronecker_one]
  have hU2 : U * Uᴴ = 1 := by
    rw [hU, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu2, Matrix.one_kronecker_one]
  have hUc' : U - (c : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) =
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) (u - (c : ℂ) • 1) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [hU, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]
  have hUc : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) -
      (U - (c : ℂ) • 1)ᴴ * (U - (c : ℂ) • 1)).PosSemidef := by
    rw [hUc', Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have e3 : ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) =
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ)
          (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
      rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
    rw [e3]
    have e4 : Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ)
          (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) -
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ)
          ((u - (c : ℂ) • 1)ᴴ * (u - (c : ℂ) • 1)) =
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ)
          (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (u - (c : ℂ) • 1)ᴴ * (u - (c : ℂ) • 1)) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, mul_sub]
    rw [e4]
    exact Matrix.PosSemidef.one.kronecker huc
  -- conclusion
  show RandomDimReduction.Channel.diamond (Ad u - id) ≤ _
  unfold RandomDimReduction.Channel.diamond
  refine iSup₂_le fun Y hY => ENNReal.ofReal_le_ofReal ?_
  have key := conj_sub_bound U Y hU1 hU2 (c : ℂ) s hs0 hUc
  rw [stab_eq]
  have hY' : QAlgorithms.traceNorm Y ≤ 1 := by convert hY
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr
  · calc 2 * s * QAlgorithms.traceNorm Y ≤ 2 * s * 1 :=
          mul_le_mul_of_nonneg_left hY' (by linarith)
      _ = 2 * Real.sin |η| := by rw [mul_one]
