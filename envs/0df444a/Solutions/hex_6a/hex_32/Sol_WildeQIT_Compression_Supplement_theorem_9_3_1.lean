-- Prove2me | solution 1 for WildeQIT.Compression.Supplement.theorem_9_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:17:55.245716+00:00
-- url     : https://prove2.me/submissions/f27ce116-da9e-4757-8c04-24fb03c397f4

import Mathlib
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

open WildeQIT

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 9.3.1, p. 274.
-/


/-- **Theorem 9.3.1 (Relations between Fidelity and Trace Distance)** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, p. 274, (9.164)):
for `ρ, σ ∈ D(H)`, `1 − √F(ρ, σ) ≤ ½‖ρ − σ‖₁ ≤ √(1 − F(ρ, σ))`.

Formalization Note: `F` is the published squared fidelity `‖√ρ√σ‖₁²` (Definition 9.2.3) and
`‖·‖₁` the published trace norm; both inequalities are asserted. -/
theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    1 - Real.sqrt (fidelity ρ σ) ≤ (1 / 2 : ℝ) * traceNorm (ρ - σ) ∧
      (1 / 2 : ℝ) * traceNorm (ρ - σ) ≤ Real.sqrt (1 - fidelity ρ σ) := by
        open Matrix in
        open scoped MatrixOrder ComplexOrder in
        (
        classical
        have hspec : ∀ A : Matrix n n ℂ, A.IsHermitian → ∃ U : Matrix n n ℂ, ∃ d : n → ℝ,
            Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
          intro A hA
          refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_, ?_⟩
          · exact Unitary.coe_star_mul_self _
          · exact Unitary.coe_mul_star_self _
          · conv_lhs => rw [hA.spectral_theorem]
            rw [Unitary.conjStarAlgAut_apply]
            rfl
        have hsqrt : ∀ (U : Matrix n n ℂ) (d : n → ℝ), Uᴴ * U = 1 → (∀ i, 0 ≤ d i) →
            CFC.sqrt (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)
              = U * Matrix.diagonal (fun i => ((Real.sqrt (d i) : ℝ) : ℂ)) * Uᴴ := by
          intro U d hU hd
          apply CFC.sqrt_unique
          · have : U * Matrix.diagonal (fun i => ((Real.sqrt (d i) : ℝ) : ℂ)) * Uᴴ *
                (U * Matrix.diagonal (fun i => ((Real.sqrt (d i) : ℝ) : ℂ)) * Uᴴ)
                = U * (Matrix.diagonal (fun i => ((Real.sqrt (d i) : ℝ) : ℂ)) * (Uᴴ * U) *
                  Matrix.diagonal (fun i => ((Real.sqrt (d i) : ℝ) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
            have h2 : (fun i => ((Real.sqrt (d i) : ℝ) : ℂ) * ((Real.sqrt (d i) : ℝ) : ℂ))
                = fun i => (d i : ℂ) := by
              funext i
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
            rw [this, hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, h2]
          · rw [Matrix.nonneg_iff_posSemidef]
            apply Matrix.PosSemidef.mul_mul_conjTranspose_same
            rw [Matrix.posSemidef_diagonal_iff]
            intro i
            exact_mod_cast Real.sqrt_nonneg _
        have htrconj : ∀ (U D : Matrix n n ℂ), Uᴴ * U = 1 → (U * D * Uᴴ).trace = D.trace := by
          intro U D hU
          rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
        have htn : ∀ X : Matrix n n ℂ, ∃ U : Matrix n n ℂ, ∃ d : n → ℝ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
            (∀ i, 0 ≤ d i) ∧ Xᴴ * X = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ ∧
            traceNorm X = ∑ i, Real.sqrt (d i) := by
          intro X
          have hP : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
          obtain ⟨U, d, hU1, hU2, hd, he⟩ : ∃ U : Matrix n n ℂ, ∃ d : n → ℝ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
              (∀ i, 0 ≤ d i) ∧ Xᴴ * X = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
            refine ⟨hP.1.eigenvectorUnitary, hP.1.eigenvalues, Unitary.coe_star_mul_self _,
              Unitary.coe_mul_star_self _, hP.eigenvalues_nonneg, ?_⟩
            conv_lhs => rw [hP.1.spectral_theorem]
            rw [Unitary.conjStarAlgAut_apply]
            rfl
          refine ⟨U, d, hU1, hU2, hd, he, ?_⟩
          unfold traceNorm
          rw [he, hsqrt _ _ hU1 hd, htrconj _ _ hU1, Matrix.trace_diagonal, Complex.re_sum]
          simp
        have hL1 : ∀ X : Matrix n n ℂ, (X.trace).re ≤ traceNorm X := by
          intro X
          obtain ⟨U, d, hU1, hU2, hd, he, htX⟩ := htn X
          set Y := Uᴴ * X * U with hY
          have htrY : X.trace = Y.trace := by
            rw [hY, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
          have hYY : Yᴴ * Y = Matrix.diagonal (fun i => (d i : ℂ)) := by
            have k1 : Yᴴ * Y = Uᴴ * (Xᴴ * X) * U := by
              rw [hY]
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc U Uᴴ (X * U), hU2, Matrix.one_mul]
            rw [k1, he]
            simp only [Matrix.mul_assoc]
            rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
          have hdiag : ∀ i, (Y i i).re ≤ Real.sqrt (d i) := by
            intro i
            have h1 : (∑ j, ‖Y j i‖ ^ 2 : ℝ) = d i := by
              have := congrArg (fun M => (M i i).re) hYY
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
                Complex.ofReal_re] at this
              rw [← this, Complex.re_sum]
              congr 1
              funext j
              rw [RCLike.star_def, Complex.conj_mul']
              norm_cast
            have h2 : ‖Y i i‖ ^ 2 ≤ ∑ j, ‖Y j i‖ ^ 2 :=
              Finset.single_le_sum (f := fun j => ‖Y j i‖ ^ 2) (fun j _ => by positivity)
                (Finset.mem_univ i)
            calc (Y i i).re ≤ ‖Y i i‖ := Complex.re_le_norm _
              _ ≤ Real.sqrt (d i) := Real.le_sqrt_of_sq_le (h1 ▸ h2)
          rw [htX, htrY, Matrix.trace, Complex.re_sum]
          exact Finset.sum_le_sum (fun i _ => hdiag i)
        have hUinv : ∀ S X : Matrix n n ℂ, Sᴴ * S = 1 → traceNorm (S * X) = traceNorm X := by
          intro S X hS
          unfold traceNorm
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hS, Matrix.one_mul]
        have hCS : ∀ P Q : Matrix n n ℂ, (P * Q).trace.re ≤
            Real.sqrt ((P * Pᴴ).trace.re) * Real.sqrt ((Qᴴ * Q).trace.re) := by
          intro P Q
          have e1 : (P * Q).trace.re ≤ ∑ x : n × n, ‖P x.1 x.2‖ * ‖Q x.2 x.1‖ := by
            rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
            apply Finset.sum_le_sum
            intro i _
            rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
            apply Finset.sum_le_sum
            intro j _
            calc _ ≤ ‖P i j * Q j i‖ := Complex.re_le_norm _
              _ = _ := norm_mul _ _
          have e2 : (P * Pᴴ).trace.re = ∑ x : n × n, ‖P x.1 x.2‖ ^ 2 := by
            rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
            congr 1
            funext i
            rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
            congr 1
            funext j
            rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj']
            norm_cast
          have e3 : (Qᴴ * Q).trace.re = ∑ x : n × n, ‖Q x.2 x.1‖ ^ 2 := by
            rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
            congr 1
            funext i
            rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
            congr 1
            funext j
            rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul']
            norm_cast
          rw [e2, e3]
          exact le_trans e1 (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
        have hcm : ∀ (U : Matrix n n ℂ) (a b : n → ℂ), Uᴴ * U = 1 →
            (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ)
              = U * Matrix.diagonal (fun i => a i * b i) * Uᴴ := by
          intro U a b hU
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal a),
            Matrix.diagonal_mul_diagonal]
        have htrd : ∀ (U : Matrix n n ℂ) (a : n → ℂ), Uᴴ * U = 1 →
            (U * Matrix.diagonal a * Uᴴ).trace = ∑ i, a i := by
          intro U a hU
          rw [htrconj _ _ hU, Matrix.trace_diagonal]
        have hρ0 : (0 : Matrix n n ℂ) ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ.1
        have hσ0 : (0 : Matrix n n ℂ) ≤ σ := Matrix.nonneg_iff_posSemidef.mpr hσ.1
        obtain ⟨A, hAdef⟩ : ∃ A, A = CFC.sqrt ρ := ⟨_, rfl⟩
        obtain ⟨B, hBdef⟩ : ∃ B, B = CFC.sqrt σ := ⟨_, rfl⟩
        have hAA : A * A = ρ := by rw [hAdef]; exact CFC.sqrt_mul_sqrt_self ρ hρ0
        have hBB : B * B = σ := by rw [hBdef]; exact CFC.sqrt_mul_sqrt_self σ hσ0
        have hApsd : A.PosSemidef := by
          rw [hAdef]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
        have hBpsd : B.PosSemidef := by
          rw [hBdef]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
        have hAh : Aᴴ = A := hApsd.1
        have hBh : Bᴴ = B := hBpsd.1
        obtain ⟨f, hfdef⟩ : ∃ f, f = traceNorm (A * B) := ⟨_, rfl⟩
        have hfid : fidelity ρ σ = f ^ 2 := by
          rw [hfdef, hAdef, hBdef]; rfl
        have hf0 : 0 ≤ f := by
          obtain ⟨U, d, -, -, hd, -, h⟩ := htn (A * B)
          rw [hfdef, h]
          exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
        have hsqrtF : Real.sqrt (fidelity ρ σ) = f := by rw [hfid, Real.sqrt_sq hf0]
        have htrρ : ρ.trace = 1 := hρ.2
        have htrσ : σ.trace = 1 := hσ.2
        have hABf : (A * B).trace.re ≤ f := by rw [hfdef]; exact hL1 _
        have partA : 2 - 2 * f ≤ traceNorm (ρ - σ) := by
          have hH : (A - B).IsHermitian := hApsd.1.sub hBpsd.1
          obtain ⟨W, l, hW1, hW2, hHe⟩ := hspec (A - B) hH
          obtain ⟨s, hs⟩ : ∃ s : n → ℝ, s = fun i => if 0 ≤ l i then 1 else -1 := ⟨_, rfl⟩
          obtain ⟨S, hS⟩ : ∃ S, S = W * Matrix.diagonal (fun i => (s i : ℂ)) * Wᴴ := ⟨_, rfl⟩
          have hSct : Sᴴ = S := by
            have hst : (star fun i => ((s i : ℝ) : ℂ)) = fun i => (s i : ℂ) := by funext i; simp
            rw [hS]; simp [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc, hst]
          have hSS : Sᴴ * S = 1 := by
            rw [hSct, hS, hcm _ _ _ hW1]
            have : (fun i => (s i : ℂ) * (s i : ℂ)) = fun _ => 1 := by
              funext i; simp only [hs]; split_ifs <;> norm_num
            rw [this, Matrix.diagonal_one, Matrix.mul_one, hW2]
          have h1 : (S * (ρ - σ)).trace.re ≤ traceNorm (ρ - σ) := by
            rw [← hUinv S (ρ - σ) hSS]; exact hL1 _
          obtain ⟨a, ha⟩ : ∃ a, a = Wᴴ * A * W := ⟨_, rfl⟩
          obtain ⟨b, hb⟩ : ∃ b, b = Wᴴ * B * W := ⟨_, rfl⟩
          have hins : ∀ X Y : Matrix n n ℂ, Wᴴ * (X * Y) * W = (Wᴴ * X * W) * (Wᴴ * Y * W) := by
            intro X Y; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul]
          have hapb : a + b = Wᴴ * (A + B) * W := by
            rw [ha, hb]; simp only [Matrix.mul_add, Matrix.add_mul]
          have hamb : a - b = Wᴴ * (A - B) * W := by
            rw [ha, hb]; simp only [Matrix.mul_sub, Matrix.sub_mul]
          have hLd : a - b = Matrix.diagonal (fun i => (l i : ℂ)) := by
            rw [hamb, hHe]
            simp only [Matrix.mul_assoc]
            rw [hW1, Matrix.mul_one, ← Matrix.mul_assoc, hW1, Matrix.one_mul]
          have h2M : (2 : ℂ) • (Wᴴ * (ρ - σ) * W) = Matrix.diagonal (fun i => (l i : ℂ)) * (a + b)
              + (a + b) * Matrix.diagonal (fun i => (l i : ℂ)) := by
            have e : (2 : ℂ) • (ρ - σ) = (A - B) * (A + B) + (A + B) * (A - B) := by
              rw [← hAA, ← hBB, two_smul]; noncomm_ring
            rw [← hLd, hapb, hamb, ← hins, ← hins, ← Matrix.add_mul, ← Matrix.mul_add, ← e,
              Matrix.mul_smul, Matrix.smul_mul]
          have htrSM : (2 : ℂ) * (S * (ρ - σ)).trace
              = ∑ i, (s i : ℂ) * ((l i : ℂ) * (a + b) i i + (a + b) i i * (l i : ℂ)) := by
            have e1 : S * (ρ - σ) = W * (Matrix.diagonal (fun i => (s i : ℂ)) * (Wᴴ * (ρ - σ))) := by
              rw [hS]; simp only [Matrix.mul_assoc]
            have e2 : (S * (ρ - σ)).trace
                = (Matrix.diagonal (fun i => (s i : ℂ)) * (Wᴴ * (ρ - σ) * W)).trace := by
              rw [e1, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
            rw [e2, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, h2M]
            simp [Matrix.trace, Matrix.mul_add, Matrix.diagonal_mul, Matrix.mul_diagonal]
            congr 1; funext i; ring
          have hsq : ((A - B) * (A - B)).trace.re = ∑ i, l i * l i := by
            rw [hHe, hcm _ _ _ hW1, htrd _ _ hW1, Complex.re_sum]
            simp
          have hsq2 : ((A - B) * (A - B)).trace.re = 2 - 2 * (A * B).trace.re := by
            have e : (A - B) * (A - B) = A * A + B * B - (A * B + B * A) := by noncomm_ring
            rw [e, hAA, hBB, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, htrρ, htrσ,
              Matrix.trace_mul_comm B A]
            simp only [Complex.sub_re, Complex.add_re, Complex.one_re]
            ring
          have hapsd : a.PosSemidef := by rw [ha]; exact hApsd.conjTranspose_mul_mul_same W
          have hbpsd : b.PosSemidef := by rw [hb]; exact hBpsd.conjTranspose_mul_mul_same W
          have hpt : ∀ i, l i * l i ≤ s i * l i * ((a i i).re + (b i i).re) := by
            intro i
            have hα : 0 ≤ (a i i).re := (Complex.nonneg_iff.mp (hapsd.diag_nonneg (i := i))).1
            have hβ : 0 ≤ (b i i).re := (Complex.nonneg_iff.mp (hbpsd.diag_nonneg (i := i))).1
            have hl : (a i i).re - (b i i).re = l i := by
              have := congrArg (fun M => (M i i).re) hLd
              simpa using this
            rw [hs]
            simp only
            split_ifs with h
            · nlinarith
            · nlinarith
          have hre : (2 * (S * (ρ - σ)).trace).re
              = ∑ i, 2 * (s i * l i * ((a i i).re + (b i i).re)) := by
            rw [htrSM, Complex.re_sum]
            congr 1
            funext i
            simp only [Matrix.add_apply, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.add_im, Complex.mul_im]
            ring
          have h3 : 2 * ∑ i, l i * l i ≤ (2 * (S * (ρ - σ)).trace).re := by
            rw [hre, ← Finset.mul_sum]
            have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
            linarith
          have h4 : (2 * (S * (ρ - σ)).trace).re = 2 * (S * (ρ - σ)).trace.re := by
            simp
          linarith
        have hdiagct : ∀ (U : Matrix n n ℂ) (c : n → ℝ),
            (U * Matrix.diagonal (fun i => (c i : ℂ)) * Uᴴ)ᴴ
              = U * Matrix.diagonal (fun i => (c i : ℂ)) * Uᴴ := by
          intro U c
          have hst : (star fun i => ((c i : ℝ) : ℂ)) = fun i => (c i : ℂ) := by funext i; simp
          simp [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc, hst]
        have partB : (1 / 2 : ℝ) * traceNorm (ρ - σ) ≤ Real.sqrt (1 - f ^ 2) := by
          have hM : (ρ - σ).IsHermitian := hρ.1.1.sub hσ.1.1
          obtain ⟨W, l, hW1, hW2, hMe⟩ := hspec (ρ - σ) hM
          obtain ⟨π, hπ⟩ : ∃ π : n → ℝ, π = fun i => if 0 ≤ l i then 1 else 0 := ⟨_, rfl⟩
          obtain ⟨P, hP⟩ : ∃ P, P = W * Matrix.diagonal (fun i => (π i : ℂ)) * Wᴴ := ⟨_, rfl⟩
          obtain ⟨P', hP'⟩ : ∃ P', P' = W * Matrix.diagonal (fun i => ((1 - π i : ℝ) : ℂ)) * Wᴴ :=
            ⟨_, rfl⟩
          have hPh : Pᴴ = P := by rw [hP]; exact hdiagct _ _
          have hP'h : P'ᴴ = P' := by rw [hP']; exact hdiagct _ _
          have hPP : P * P = P := by
            have : (fun i => (π i : ℂ) * (π i : ℂ)) = fun i => (π i : ℂ) := by
              funext i; rw [hπ]; dsimp only; split_ifs <;> simp
            rw [hP, hcm _ _ _ hW1, this]
          have hP'P' : P' * P' = P' := by
            have : (fun i => ((1 - π i : ℝ) : ℂ) * ((1 - π i : ℝ) : ℂ))
                = fun i => ((1 - π i : ℝ) : ℂ) := by
              funext i; rw [hπ]; dsimp only; split_ifs <;> simp
            rw [hP', hcm _ _ _ hW1, this]
          have hsum : P + P' = 1 := by
            rw [hP, hP', ← Matrix.add_mul, ← Matrix.mul_add]
            have : Matrix.diagonal (fun i => (π i : ℂ)) + Matrix.diagonal (fun i => ((1 - π i : ℝ) : ℂ))
                = 1 := by
              ext i j
              by_cases h : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h]
            rw [this, Matrix.mul_one, hW2]
          have htnM : traceNorm (ρ - σ) = ∑ i, |l i| := by
            unfold traceNorm
            have : (ρ - σ)ᴴ * (ρ - σ) = W * Matrix.diagonal (fun i => ((l i * l i : ℝ) : ℂ)) * Wᴴ := by
              rw [hM.eq, hMe, hcm _ _ _ hW1]
              push_cast
              rfl
            rw [this, hsqrt _ _ hW1 (fun i => mul_self_nonneg _), htrd _ _ hW1, Complex.re_sum]
            simp [Real.sqrt_mul_self_eq_abs]
          have htrPM : (P * (ρ - σ)).trace.re = ∑ i, π i * l i := by
            rw [hP, hMe, hcm _ _ _ hW1, htrd _ _ hW1, Complex.re_sum]
            simp
          have htrM : ∑ i, l i = 0 := by
            have : (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, htrρ, htrσ, sub_self]
            rw [hMe, htrd _ _ hW1] at this
            exact_mod_cast this
          have hhalf : (1 / 2 : ℝ) * traceNorm (ρ - σ) = (P * (ρ - σ)).trace.re := by
            rw [htnM, htrPM]
            have : ∀ i, |l i| = 2 * (π i * l i) - l i := by
              intro i
              rw [hπ]
              simp only
              split_ifs with h
              · rw [abs_of_nonneg h]; ring
              · rw [abs_of_neg (lt_of_not_ge h)]; ring
            rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, ← Finset.mul_sum,
              htrM]
            ring
          obtain ⟨p, hp⟩ : ∃ p, p = (P * ρ).trace.re := ⟨_, rfl⟩
          obtain ⟨q, hq⟩ : ∃ q, q = (P * σ).trace.re := ⟨_, rfl⟩
          have hpq : (P * (ρ - σ)).trace.re = p - q := by
            rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hp, hq]
          have hP'eq : P' = 1 - P := by rw [← hsum]; abel
          have hp' : (P' * ρ).trace.re = 1 - p := by
            rw [hP'eq, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htrρ, Complex.sub_re,
              Complex.one_re, hp]
          have hq' : (P' * σ).trace.re = 1 - q := by
            rw [hP'eq, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htrσ, Complex.sub_re,
              Complex.one_re, hq]
          have hnn : ∀ E X : Matrix n n ℂ, Eᴴ = E → E * E = E → X.PosSemidef →
              0 ≤ (E * X).trace.re := by
            intro E X hE hEE hX
            have h := (hX.mul_mul_conjTranspose_same E).trace_nonneg
            rw [hE, Matrix.trace_mul_cycle, hEE] at h
            exact (Complex.nonneg_iff.mp h).1
          have hp0 : 0 ≤ p := by rw [hp]; exact hnn _ _ hPh hPP hρ.1
          have hq0 : 0 ≤ q := by rw [hq]; exact hnn _ _ hPh hPP hσ.1
          have hp1 : 0 ≤ 1 - p := by rw [← hp']; exact hnn _ _ hP'h hP'P' hρ.1
          have hq1 : 0 ≤ 1 - q := by rw [← hq']; exact hnn _ _ hP'h hP'P' hσ.1
          obtain ⟨U, d, hU1, hU2, hd, hXX, htX⟩ := htn (A * B)
          obtain ⟨g, hg⟩ : ∃ g : n → ℝ, g = fun i => if d i = 0 then 0 else 1 / Real.sqrt (d i) :=
            ⟨_, rfl⟩
          obtain ⟨V, hV⟩ : ∃ V, V = U * Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ * (A * B)ᴴ :=
            ⟨_, rfl⟩
          have hVX : (V * (A * B)).trace.re = f := by
            rw [hV, Matrix.mul_assoc _ (A * B)ᴴ, hXX, hcm _ _ _ hU1, htrd _ _ hU1, hfdef, htX,
              Complex.re_sum]
            congr 1
            funext i
            rw [hg]
            simp only
            split_ifs with h
            · simp [h]
            · have hpos : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hd i) (Ne.symm h))
              rw [← Complex.ofReal_mul, Complex.ofReal_re, div_mul_eq_mul_div, one_mul,
                div_eq_iff hpos.ne', Real.mul_self_sqrt (hd i)]
          have hVV : (1 - V * Vᴴ).PosSemidef := by
            have e : V * Vᴴ = U * Matrix.diagonal (fun i => ((g i * d i * g i : ℝ) : ℂ)) * Uᴴ := by
              have hVct : Vᴴ = (A * B) * (U * Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ) := by
                rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiagct]
              rw [hVct, hV, Matrix.mul_assoc (U * Matrix.diagonal (fun i => (g i : ℂ)) * Uᴴ) (A * B)ᴴ,
                ← Matrix.mul_assoc (A * B)ᴴ (A * B), hXX, ← Matrix.mul_assoc,
                hcm _ _ _ hU1, hcm _ _ _ hU1]
              push_cast
              rfl
            have e2 : 1 - V * Vᴴ
                = U * Matrix.diagonal (fun i => ((1 - g i * d i * g i : ℝ) : ℂ)) * Uᴴ := by
              rw [e]
              have : Matrix.diagonal (fun i => ((1 - g i * d i * g i : ℝ) : ℂ))
                  = 1 - Matrix.diagonal (fun i => ((g i * d i * g i : ℝ) : ℂ)) := by
                ext i j
                by_cases h : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h]
              rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2]
            rw [e2]
            apply Matrix.PosSemidef.mul_mul_conjTranspose_same
            rw [Matrix.posSemidef_diagonal_iff]
            intro i
            have : 0 ≤ 1 - g i * d i * g i := by
              rw [hg]
              simp only
              split_ifs with h
              · simp
              · have hsd := Real.mul_self_sqrt (hd i)
                rw [show 1 / Real.sqrt (d i) * d i * (1 / Real.sqrt (d i))
                    = d i / (Real.sqrt (d i) * Real.sqrt (d i)) by ring, hsd, div_self h]
                simp
            exact_mod_cast this
          have hterm : ∀ E : Matrix n n ℂ, Eᴴ = E → E * E = E →
              (V * (A * E * B)).trace.re
                ≤ Real.sqrt ((E * σ).trace.re) * Real.sqrt ((E * ρ).trace.re) := by
            intro E hE hEE
            have e1 : (V * (A * E * B)).trace = ((E * B * V) * (A * E)).trace := by
              calc (V * (A * E * B)).trace = (V * (A * E * (E * B))).trace := by
                    rw [← Matrix.mul_assoc (A * E) E B, Matrix.mul_assoc A E E, hEE]
                _ = ((E * B * V) * (A * E)).trace := by
                    rw [Matrix.trace_mul_comm (E * B * V), Matrix.trace_mul_comm V]
                    simp only [Matrix.mul_assoc]
            have hc1 : ((E * B * V) * (E * B * V)ᴴ).trace.re ≤ (E * σ).trace.re := by
              have h0 := (hVV.mul_mul_conjTranspose_same (E * B)).trace_nonneg
              have h0' := (Complex.nonneg_iff.mp h0).1
              have ex : (E * B) * (1 - V * Vᴴ) * (E * B)ᴴ
                  = E * σ * E - (E * B * V) * (E * B * V)ᴴ := by
                simp only [Matrix.conjTranspose_mul, hE, hBh]
                rw [← hBB]
                noncomm_ring
              rw [ex, Matrix.trace_sub, Complex.sub_re] at h0'
              have : (E * σ * E).trace = (E * σ).trace := by rw [Matrix.trace_mul_cycle, hEE]
              rw [this] at h0'
              linarith
            have hc2 : ((A * E)ᴴ * (A * E)).trace.re = (E * ρ).trace.re := by
              simp only [Matrix.conjTranspose_mul, hE, hAh]
              rw [show E * A * (A * E) = E * (A * A) * E by simp only [Matrix.mul_assoc], hAA,
                Matrix.trace_mul_cycle, hEE]
            calc (V * (A * E * B)).trace.re = ((E * B * V) * (A * E)).trace.re := by rw [e1]
              _ ≤ Real.sqrt (((E * B * V) * (E * B * V)ᴴ).trace.re)
                    * Real.sqrt (((A * E)ᴴ * (A * E)).trace.re) := hCS _ _
              _ ≤ Real.sqrt ((E * σ).trace.re) * Real.sqrt ((E * ρ).trace.re) := by
                    rw [hc2]
                    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc1) (Real.sqrt_nonneg _)
          have hsplit : (V * (A * B)).trace.re
              = (V * (A * P * B)).trace.re + (V * (A * P' * B)).trace.re := by
            have : A * B = A * P * B + A * P' * B := by
              rw [← Matrix.add_mul, ← Matrix.mul_add, hsum, Matrix.mul_one]
            rw [this, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
          have hfc : f ≤ Real.sqrt q * Real.sqrt p + Real.sqrt (1 - q) * Real.sqrt (1 - p) := by
            have t1 := hterm P hPh hPP
            have t2 := hterm P' hP'h hP'P'
            rw [← hq, ← hp] at t1
            rw [hq', hp'] at t2
            linarith [hVX, hsplit]
          obtain ⟨x, hxd⟩ : ∃ x, x = Real.sqrt p := ⟨_, rfl⟩
          obtain ⟨x', hx'd⟩ : ∃ x', x' = Real.sqrt (1 - p) := ⟨_, rfl⟩
          obtain ⟨y, hyd⟩ : ∃ y, y = Real.sqrt q := ⟨_, rfl⟩
          obtain ⟨y', hy'd⟩ : ∃ y', y' = Real.sqrt (1 - q) := ⟨_, rfl⟩
          have hx : x * x = p := by rw [hxd]; exact Real.mul_self_sqrt hp0
          have hx' : x' * x' = 1 - p := by rw [hx'd]; exact Real.mul_self_sqrt hp1
          have hy : y * y = q := by rw [hyd]; exact Real.mul_self_sqrt hq0
          have hy' : y' * y' = 1 - q := by rw [hy'd]; exact Real.mul_self_sqrt hq1
          rw [← hxd, ← hx'd, ← hyd, ← hy'd] at hfc
          have i1 : p - q = (x * y' - x' * y) * (x * y' + x' * y) := by
            linear_combination (-(y' * y')) * hx - p * hy' + (y * y) * hx' + (1 - p) * hy
          have i2 : 1 - (y * x + y' * x') ^ 2 = (x * y' - x' * y) ^ 2 := by
            linear_combination (-(y * y + y' * y')) * (hx + hx') - (hy + hy')
          have i3 : (x * y' + x' * y) ^ 2 + (x * y - x' * y') ^ 2 = 1 := by
            linear_combination (y * y + y' * y') * (hx + hx') + (hy + hy')
          have i4 : (x * y' + x' * y) ^ 2 ≤ 1 := by linarith [sq_nonneg (x * y - x' * y')]
          have i5 : f ^ 2 ≤ (y * x + y' * x') ^ 2 := pow_le_pow_left₀ hf0 hfc 2
          have key : (p - q) ^ 2 ≤ 1 - f ^ 2 := by
            rw [i1, mul_pow]
            have := mul_le_mul_of_nonneg_left i4 (sq_nonneg (x * y' - x' * y))
            rw [mul_one] at this
            linarith
          rw [hhalf, hpq]
          exact le_trans (le_abs_self _) (Real.abs_le_sqrt key)
        refine ⟨?_, ?_⟩
        · rw [hsqrtF]; linarith
        · rw [hfid]; exact partB)
