-- Prove2me | solution 1 for MPBSelect.Supplement.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:16:48.195454+00:00
-- url     : https://prove2.me/submissions/caeec1c6-7a9d-483e-9edc-7e19a0f22b19

import Mathlib
import Definitions.hex_ad.hex_46.Def_MPBSelect_Supplement_KRR

open Filter MeasureTheory
open scoped Topology

open MPBSelect
open MPBSelect.Supplement

/-- **Theorem 9 (limiting CGF of the kernel-ridge predictive means; corrected: invertible `K_i`).**
Kim, Kim, Song, *Selection of the Most Probable Best*, arXiv:2207.07533v2, Theorem 9,
p.28, equation (33).

If every count tends to infinity and `N_i^n(θ_b)/n → α_i(θ_b)`, the scaled CGF of the
closed-form KRR predictive means converges to the sum in (33). At `α_i(θ_b)=0`, the equation is
read in `EReal`: the quadratic term is `+∞` for `t_b ≠ 0` and zero for `t_b=0`.

**Formalization Note** (corrected: invertible `K_i`). The page's positive-definite kernels
(p.27: `Σ K(θ_ℓ,θ_ℓ')c_ℓc_ℓ' ≥ 0`) include kernels with a singular matrix `K_i`, e.g. `K ≡ 0`, for
which the predictive means are the constant `β_i 1_B` and (33) fails. The proof (p.ec31) uses
`K_i (K_i + κΣ_{i,n})⁻¹ → I`, which holds exactly when `K_i` is invertible; that hypothesis is
added. The predictive means are those of (31), i.e. the corrected closed form of Theorem 8
(`2κ Σ`); since `κ > 0` is arbitrary this is the same family of estimators as the printed (32).
The posterior means are those of (5) under an arbitrary normal prior. -/
theorem solution {k B : ℕ} (P : MPBSelect.Problem k B) (i : Fin k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (feature : Fin B → H) (hK : (kernelMatrix feature).det ≠ 0) (β κ : ℝ) (hκ : 0 < κ)
    (N : ℕ → Fin B → ℕ) (α : Fin B → ℝ)
    (hNpos : ∀ n b, 0 < N n b)
    (hNratio : ∀ b, Tendsto (fun n : ℕ => (N n b : ℝ) / (n : ℝ)) atTop (𝓝 (α b)))
    (hNinf : ∀ b, Tendsto (fun n => N n b) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin B → Ω → ℝ) (pr : GaussianPrior k B)
    (hX : IsGaussianMeanArray P i pr μ N X)
    (t : Fin B → ℝ) :
    Tendsto (fun n => scaledKernelCGF μ
      (fun m ω => krrClosedForm P i feature (N m) (fun b => X m b ω) β κ) n t)
      atTop (𝓝 (∑ b, cgfLimitTerm (P.y i b) (P.lam i b) (α b) (t b))) := by
        obtain ⟨m, hm⟩ : ∃ m : ℕ → Fin B → ℝ, m = fun n b =>
          (pr.prec i b * pr.mean i b + (N n b : ℝ) * P.y i b / P.lam i b ^ 2) /
              (pr.prec i b + (N n b : ℝ) / P.lam i b ^ 2) := ⟨_, rfl⟩
        obtain ⟨v, hv⟩ : ∃ v : ℕ → Fin B → ℝ, v = fun n b =>
          ((N n b : ℝ) / P.lam i b ^ 2) / (pr.prec i b + (N n b : ℝ) / P.lam i b ^ 2) ^ 2 := ⟨_, rfl⟩
        have hmgf : ∀ n c (s : ℝ), ProbabilityTheory.mgf (X n c) μ s
            = Real.exp (m n c * s + v n c * s ^ 2 / 2) := by
          intro n c s
          rw [ProbabilityTheory.mgf_gaussianReal (hX.2 n c).2 s, hm, hv]
          rfl
        have hCGF : ∀ (A : Matrix (Fin B) (Fin B) ℝ) (s : Fin B → ℝ) (n : ℕ),
            ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ b, s b * (β + (A.mulVec (fun c => X n c ω - β)) b))) ∂μ
            = ENNReal.ofReal (Real.exp (∑ b, s b * β + ∑ c, ((∑ b, s b * A b c) * (m n c - β)
                + (∑ b, s b * A b c) ^ 2 * v n c / 2))) := by
          intro A s n
          set w : Fin B → ℝ := fun c => ∑ b, s b * A b c with hw
          have hexp : ∀ x : Fin B → ℝ, ∑ b, s b * (β + (A.mulVec (fun c => x c - β)) b)
              = (∑ b, s b * β - ∑ c, w c * β) + ∑ c, w c * x c := by
            intro x
            simp only [Matrix.mulVec, dotProduct, hw, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
              Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
            rw [Finset.sum_comm (f := fun b c => s b * (A b c * x c)),
              Finset.sum_comm (f := fun b c => s b * (A b c * β))]
            simp only [mul_assoc]; ring
          have hZind : ProbabilityTheory.iIndepFun (fun c ω => w c * X n c ω) μ :=
            (hX.1 n).comp (fun c x => w c * x) (fun c => measurable_const.mul measurable_id)
          have hZmeas : ∀ c, Measurable (fun ω => w c * X n c ω) :=
            fun c => measurable_const.mul (hX.2 n c).1
          have hZmgf : ∀ c, ProbabilityTheory.mgf (fun ω => w c * X n c ω) μ 1
              = Real.exp (m n c * w c + v n c * w c ^ 2 / 2) := by
            intro c
            rw [ProbabilityTheory.mgf_const_mul, mul_one, hmgf]
          have hint : Integrable (fun ω => Real.exp (1 * (∑ c, fun ω => w c * X n c ω) ω)) μ := by
            refine hZind.integrable_exp_mul_sum hZmeas (fun c _ => ?_)
            rw [← ProbabilityTheory.mgf_pos_iff, hZmgf]
            exact Real.exp_pos _
          have hsum : ∀ ω, (∑ c, fun ω => w c * X n c ω) ω = ∑ c, w c * X n c ω := by
            intro ω; simp [Finset.sum_apply]
          simp_rw [hsum, one_mul] at hint
          have hmgfsum := hZind.mgf_sum hZmeas Finset.univ (t := 1)
          rw [Finset.prod_congr rfl (fun c _ => hZmgf c)] at hmgfsum
          simp only [ProbabilityTheory.mgf, hsum, one_mul] at hmgfsum
          simp_rw [hexp, Real.exp_add]
          rw [show (fun ω => ENNReal.ofReal (Real.exp (∑ b, s b * β - ∑ c, w c * β) *
              Real.exp (∑ c, w c * X n c ω))) = fun ω => ENNReal.ofReal (Real.exp (∑ b, s b * β - ∑ c, w c * β)) *
              ENNReal.ofReal (Real.exp (∑ c, w c * X n c ω)) from
            funext fun ω => ENNReal.ofReal_mul (Real.exp_pos _).le]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
            hmgfsum, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]
          congr 2
          have h1 : ∀ c, w c * (m n c - β) + w c ^ 2 * v n c / 2
              = (m n c * w c + v n c * w c ^ 2 / 2) - w c * β := by intro c; ring
          rw [← Real.exp_add]
          congr 1
          simp only [hw] at h1 ⊢
          rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_sub_distrib]
          ring
        obtain ⟨A, hA⟩ : ∃ A : ℕ → Matrix (Fin B) (Fin B) ℝ, A = fun n =>
          (kernelMatrix feature).transpose * (kernelMatrix feature +
            (2 * κ) • samplingVariance P i (N n))⁻¹ := ⟨_, rfl⟩
        obtain ⟨u, hu⟩ : ∃ u : ℕ → Fin B → ℝ, u = fun n c => ∑ b, t b * A n b c := ⟨_, rfl⟩
        obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℝ, F = fun n => ∑ b, t b * β +
            ∑ c, (u n c * (m n c - β) + (n : ℝ) * u n c ^ 2 * v n c / 2) := ⟨_, rfl⟩
        have hF : ∀ n : ℕ, 1 ≤ n → scaledKernelCGF μ
            (fun m ω => krrClosedForm P i feature (N m) (fun b => X m b ω) β κ) n t = ((F n : ℝ) : EReal) := by
          intro n hn
          have hn' : (n : ℝ) ≠ 0 := by positivity
          simp only [scaledKernelCGF, kernelCGF, krrClosedForm]
          have := hCGF (A n) (fun b => (n : ℝ) * t b) n
          rw [hA] at this
          simp only at this
          have key : ∀ c, ∑ b, (n:ℝ) * t b * ((kernelMatrix feature).transpose * (kernelMatrix feature +
            (2 * κ) • samplingVariance P i (N n))⁻¹) b c = n * u n c := by
            intro c; rw [hu, hA, Finset.mul_sum]; simp only [mul_assoc]
          simp only [key] at this
          rw [this, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_natCast,
            ← EReal.coe_inv, ← EReal.coe_mul]
          congr 1
          rw [hFdef, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl; intro b _; field_simp
          · apply Finset.sum_congr rfl; intro b _; field_simp
        -- analytic facts
        set K := kernelMatrix feature with hKdef
        have hKsymm : K.transpose = K := by
          ext b c; simp only [hKdef, kernelMatrix, Matrix.transpose_apply, real_inner_comm]
        have hlam : ∀ b, 0 < P.lam i b := fun b => P.lam_pos i b
        have hNreal : ∀ n b, (0:ℝ) < N n b := fun n b => by exact_mod_cast hNpos n b
        have he : ∀ b, Tendsto (fun n => ((N n b : ℝ))⁻¹) atTop (𝓝 0) := fun b =>
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (hNinf b))
        have hS : Tendsto (fun n => samplingVariance P i (N n)) atTop (𝓝 0) := by
          refine tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun c => ?_
          simp only [samplingVariance, Matrix.diagonal_apply, Matrix.zero_apply]
          split_ifs with hbc
          · simpa [div_eq_mul_inv] using (he b).const_mul (P.lam i b ^ 2)
          · exact tendsto_const_nhds
        have hKS : Tendsto (fun n => K + (2 * κ) • samplingVariance P i (N n)) atTop (𝓝 K) := by
          simpa using tendsto_const_nhds.add (hS.const_smul (2 * κ))
        have hMinv : Tendsto (fun n => (K + (2 * κ) • samplingVariance P i (N n))⁻¹) atTop (𝓝 K⁻¹) := by
          refine (continuousAt_matrix_inv K ?_).tendsto.comp hKS
          rw [Ring.inverse_eq_inv']
          exact continuousAt_inv₀ hK
        have hMent : ∀ b c, Tendsto (fun n => (K + (2 * κ) • samplingVariance P i (N n))⁻¹ b c)
            atTop (𝓝 (K⁻¹ b c)) := fun b c => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hMinv b) c
        have hdet : ∀ᶠ n in atTop, (K + (2 * κ) • samplingVariance P i (N n)).det ≠ 0 :=
          ((continuous_id.matrix_det.tendsto K).comp hKS).eventually_ne hK
        have hAeq : ∀ᶠ n in atTop, ∀ b c, A n b c = (if b = c then 1 else 0) -
            2 * κ * (P.lam i b ^ 2 / (N n b : ℝ) *
              (K + (2 * κ) • samplingVariance P i (N n))⁻¹ b c) := by
          filter_upwards [hdet] with n hn b c
          set M := (K + (2 * κ) • samplingVariance P i (N n))⁻¹ with hM
          have h1 : (K + (2 * κ) • samplingVariance P i (N n)) * M = 1 :=
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hn)
          have h2 : A n = 1 - (2 * κ) • (samplingVariance P i (N n) * M) := by
            rw [hA]; simp only []; rw [hKsymm, ← h1, add_mul, Matrix.smul_mul]; abel
          rw [h2, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, samplingVariance,
            Matrix.diagonal_mul, smul_eq_mul]
        obtain ⟨D, hDdef⟩ : ∃ D : ℕ → Fin B → ℝ, D = fun n c => ∑ b, t b * (P.lam i b ^ 2 / (N n b : ℝ) *
              (K + (2 * κ) • samplingVariance P i (N n))⁻¹ b c) := ⟨_, rfl⟩
        have hueq : ∀ᶠ n in atTop, ∀ c, u n c = t c - 2 * κ * D n c := by
          filter_upwards [hAeq] with n hn c
          rw [hu, hDdef]; simp only [hn]
          simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, if_true, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro b _; ring
        have hD0 : ∀ c, Tendsto (fun n => D n c) atTop (𝓝 0) := by
          intro c
          rw [hDdef]
          have : (0:ℝ) = ∑ b : Fin B, t b * (P.lam i b ^ 2 * 0 * K⁻¹ b c) := by simp
          rw [this]
          refine tendsto_finsetSum _ fun b _ => ?_
          refine tendsto_const_nhds.mul (((he b).const_mul (P.lam i b ^ 2)).mul (hMent b c)) |>.congr ?_
          intro n; simp [div_eq_mul_inv]
        have hut : ∀ c, Tendsto (fun n => u n c) atTop (𝓝 (t c)) := by
          intro c
          have : Tendsto (fun n => t c - 2 * κ * D n c) atTop (𝓝 (t c)) := by
            simpa using tendsto_const_nhds.sub ((hD0 c).const_mul (2 * κ))
          refine this.congr' ?_
          filter_upwards [hueq] with n hn using (hn c).symm
        have hml : ∀ b, Tendsto (fun n => m n b) atTop (𝓝 (P.y i b)) := by
          intro b
          have h : Tendsto (fun n => (pr.prec i b * pr.mean i b * P.lam i b ^ 2 * ((N n b : ℝ))⁻¹ + P.y i b) /
              (pr.prec i b * P.lam i b ^ 2 * ((N n b : ℝ))⁻¹ + 1)) atTop (𝓝 (P.y i b)) := by
            have := (((he b).const_mul (pr.prec i b * pr.mean i b * P.lam i b ^ 2)).add_const (P.y i b)).div
              (((he b).const_mul (pr.prec i b * P.lam i b ^ 2)).add_const 1) (by simp)
            convert this using 2 <;> simp
          refine h.congr fun n => ?_
          rw [hm]
          have := (hlam b).ne'; have := (hNreal n b).ne'
          field_simp
        -- Q-form for variance
        have hQ : ∀ b, Tendsto (fun n => P.lam i b ^ 2 / (pr.prec i b * P.lam i b ^ 2 * ((N n b : ℝ))⁻¹ + 1) ^ 2)
            atTop (𝓝 (P.lam i b ^ 2)) := by
          intro b
          have := tendsto_const_nhds (x := P.lam i b ^ 2) |>.div
            ((((he b).const_mul (pr.prec i b * P.lam i b ^ 2)).add_const 1).pow 2) (by simp)
          convert this using 2 <;> simp
        have hveq : ∀ n b, v n b = ((N n b : ℝ))⁻¹ *
            (P.lam i b ^ 2 / (pr.prec i b * P.lam i b ^ 2 * ((N n b : ℝ))⁻¹ + 1) ^ 2) := by
          intro n b
          rw [hv]
          have := (hlam b).ne'; have := (hNreal n b).ne'
          have : 0 < pr.prec i b * P.lam i b ^ 2 + N n b := by
            have := pr.prec_nonneg i b; have := hNreal n b; positivity
          field_simp
        have hnveq : ∀ n : ℕ, 1 ≤ n → ∀ b, (n : ℝ) * v n b = ((N n b : ℝ) / n)⁻¹ *
            (P.lam i b ^ 2 / (pr.prec i b * P.lam i b ^ 2 * ((N n b : ℝ))⁻¹ + 1) ^ 2) := by
          intro n hn b
          rw [hveq, inv_div]
          have : (n:ℝ) ≠ 0 := by positivity
          have := (hNreal n b).ne'
          field_simp
        have hv0 : ∀ b, Tendsto (fun n => v n b) atTop (𝓝 0) := by
          intro b
          simp_rw [hveq]
          simpa using (he b).mul (hQ b)
        have hαnn : ∀ b, 0 ≤ α b := fun b =>
          ge_of_tendsto' (hNratio b) fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hrpos : ∀ b, ∀ᶠ n : ℕ in atTop, (0:ℝ) < (N n b : ℝ) / n := by
          intro b
          filter_upwards [eventually_ge_atTop 1] with n hn
          have : (0:ℝ) < n := by exact_mod_cast hn
          exact div_pos (hNreal n b) this
        have hFev : ∀ᶠ n in atTop, scaledKernelCGF μ
            (fun m ω => krrClosedForm P i feature (N m) (fun b => X m b ω) β κ) n t = ((F n : ℝ) : EReal) :=
          (eventually_ge_atTop 1).mono hF
        have hvnn : ∀ n c, 0 ≤ v n c := by
          intro n c; rw [hv]; have := pr.prec_nonneg i c; positivity
        by_cases hcase : ∃ c, α c = 0 ∧ t c ≠ 0
        · obtain ⟨c0, hα0, ht0⟩ := hcase
          have htop : ∑ b, cgfLimitTerm (P.y i b) (P.lam i b) (α b) (t b) = ⊤ := by
            have hne : ∀ s : Finset (Fin B),
                ∑ b ∈ s, cgfLimitTerm (P.y i b) (P.lam i b) (α b) (t b) ≠ ⊥ := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha]
                refine EReal.add_ne_bot_iff.2 ⟨?_, ih⟩
                unfold cgfLimitTerm; split_ifs
                exacts [EReal.zero_ne_bot, top_ne_bot, EReal.coe_ne_bot _]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
            have : cgfLimitTerm (P.y i c0) (P.lam i c0) (α c0) (t c0) = ⊤ := by
              simp [cgfLimitTerm, hα0, ht0]
            rw [this]; exact EReal.top_add_of_ne_bot (hne _)
          rw [htop]
          have hnv : Tendsto (fun n : ℕ => (n:ℝ) * v n c0) atTop atTop := by
            have hr : Tendsto (fun n => (N n c0 : ℝ) / n) atTop (𝓝[>] 0) :=
              tendsto_nhdsWithin_iff.2 ⟨hα0 ▸ hNratio c0, hrpos c0⟩
            have := (tendsto_inv_nhdsGT_zero.comp hr).atTop_mul_pos (pow_pos (hlam c0) 2) (hQ c0)
            refine this.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            exact (hnveq n hn c0).symm
          have hG : Tendsto (fun n : ℕ => ∑ c, (n:ℝ) * u n c ^ 2 * v n c / 2) atTop atTop := by
            have h1 : Tendsto (fun n : ℕ => (n:ℝ) * v n c0 * (u n c0 ^ 2 / 2)) atTop atTop :=
              hnv.atTop_mul_pos (by positivity)
                (((hut c0).pow 2).div_const 2)
            refine tendsto_atTop_mono (fun n => ?_) h1
            have hnn : ∀ c ∈ Finset.univ, 0 ≤ (n:ℝ) * u n c ^ 2 * v n c / 2 := by
              intro c _
              have := hvnn n c
              positivity
            calc (n:ℝ) * v n c0 * (u n c0 ^ 2 / 2) = (n:ℝ) * u n c0 ^ 2 * v n c0 / 2 := by ring
              _ ≤ _ := Finset.single_le_sum hnn (Finset.mem_univ c0)
          have hL : Tendsto (fun n => ∑ b, t b * β + ∑ c, u n c * (m n c - β)) atTop
              (𝓝 (∑ b, t b * β + ∑ c, t c * (P.y i c - β))) :=
            tendsto_const_nhds.add (tendsto_finsetSum _ fun c _ => (hut c).mul ((hml c).sub_const β))
          have hFt : Tendsto F atTop atTop := by
            have := tendsto_atTop_add_left_of_le' _ _
              ((hL.eventually (eventually_gt_nhds (sub_one_lt _))).mono fun _ h => h.le) hG
            refine this.congr fun n => ?_
            rw [hFdef]; simp only [Finset.sum_add_distrib]; ring
          exact (EReal.tendsto_coe_atTop.comp hFt).congr' (hFev.mono fun n h => h.symm)
        · push Not at hcase
          have hterm : ∀ b, cgfLimitTerm (P.y i b) (P.lam i b) (α b) (t b) =
              ((P.y i b * t b + P.lam i b ^ 2 * t b ^ 2 / (2 * α b) : ℝ) : EReal) := by
            intro b
            unfold cgfLimitTerm
            split_ifs with h1 h2
            · simp [h1, h2]
            · exact absurd (hcase b h1) h2
            · rfl
          rw [Finset.sum_congr rfl (fun b _ => hterm b)]
          have hsumc : (∑ b, ((P.y i b * t b + P.lam i b ^ 2 * t b ^ 2 / (2 * α b) : ℝ) : EReal)) =
              ((∑ b, (P.y i b * t b + P.lam i b ^ 2 * t b ^ 2 / (2 * α b)) : ℝ) : EReal) :=
            (map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _).symm
          rw [hsumc]
          refine (EReal.tendsto_coe.2 ?_).congr' (hFev.mono fun n h => h.symm)
          have hFsplit : F = fun n => ∑ c, (t c * β + u n c * (m n c - β) +
              (n:ℝ) * u n c ^ 2 * v n c / 2) := by
            rw [hFdef]; funext n; simp only [Finset.sum_add_distrib]; ring
          rw [hFsplit]
          refine tendsto_finsetSum _ fun c _ => ?_
          have hlim1 : Tendsto (fun n => t c * β + u n c * (m n c - β)) atTop
              (𝓝 (t c * β + t c * (P.y i c - β))) :=
            tendsto_const_nhds.add ((hut c).mul ((hml c).sub_const β))
          have hlim2 : Tendsto (fun n : ℕ => (n:ℝ) * u n c ^ 2 * v n c / 2) atTop
              (𝓝 (P.lam i c ^ 2 * t c ^ 2 / (2 * α c))) := by
            by_cases hαc : α c = 0
            · have htc : t c = 0 := hcase c hαc
              rw [htc, hαc]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                mul_zero, zero_div]
              have hL : ∀ b, ∃ L, Tendsto (fun n : ℕ => t b * ((N n b : ℝ) / n)⁻¹) atTop (𝓝 L) := by
                intro b
                by_cases htb : t b = 0
                · exact ⟨0, by simp [htb]⟩
                · have hαb : α b ≠ 0 := fun h => htb (hcase b h)
                  exact ⟨t b * (α b)⁻¹, tendsto_const_nhds.mul ((hNratio b).inv₀ hαb)⟩
              choose L hL using hL
              have hnD : Tendsto (fun n : ℕ => (n:ℝ) * D n c) atTop
                  (𝓝 (∑ b, L b * (P.lam i b ^ 2 * K⁻¹ b c))) := by
                have := tendsto_finsetSum (s := Finset.univ) fun b _ =>
                  (hL b).mul (tendsto_const_nhds (x := P.lam i b ^ 2) |>.mul (hMent b c))
                refine this.congr' ?_
                filter_upwards [eventually_ge_atTop 1] with n hn
                have : (n:ℝ) ≠ 0 := by positivity
                rw [hDdef, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                have := (hNreal n b).ne'
                rw [inv_div]
                field_simp
              have hnu : Tendsto (fun n : ℕ => (n:ℝ) * u n c) atTop
                  (𝓝 (-(2 * κ) * ∑ b, L b * (P.lam i b ^ 2 * K⁻¹ b c))) := by
                refine (hnD.const_mul (-(2 * κ))).congr' ?_
                filter_upwards [hueq] with n hn
                rw [hn c, htc]; ring
              have := (((hnu.pow 2).mul (hv0 c)).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).div_const 2
              simp only [mul_zero, zero_div] at this
              refine this.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with n hn
              have : (n:ℝ) ≠ 0 := by positivity
              field_simp
            · have hnv : Tendsto (fun n : ℕ => (n:ℝ) * v n c) atTop
                  (𝓝 ((α c)⁻¹ * P.lam i c ^ 2)) := by
                refine (((hNratio c).inv₀ hαc).mul (hQ c)).congr' ?_
                filter_upwards [eventually_ge_atTop 1] with n hn
                exact (hnveq n hn c).symm
              have := (((hut c).pow 2).mul hnv).div_const 2
              convert this using 1
              · funext n; ring
              · congr 1; field_simp
          convert hlim1.add hlim2 using 2
          ring
