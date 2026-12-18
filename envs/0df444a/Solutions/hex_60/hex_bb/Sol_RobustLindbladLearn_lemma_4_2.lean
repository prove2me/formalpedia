-- Prove2me | solution 1 for RobustLindbladLearn.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:32:16.574763+00:00
-- url     : https://prove2.me/submissions/00a37f05-7c64-41c5-8ab6-1f25f633d4a5

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator
import Theorems.hex_18.hex_93.Thm_RobustLindbladLearn_lemma_4_3

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped BigOperators Matrix ComplexOrder Classical

open RobustLindbladLearn
open LindbladTolerant.Testing

namespace RL42

section ExpSum

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma exp_hasSum (X : Matrix m m ℂ) :
    HasSum (fun i : ℕ => ((i.factorial : ℂ)⁻¹) • X ^ i) (NormedSpace.exp X) := by
  letI : NormedRing (Matrix m m ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix m m ℂ) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X

end ExpSum

section HS

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma hsNorm_eq (X : Op I) :
    hsNorm X = @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup (m := I) (n := I) (α := ℂ)).toNorm X := by
  rw [@Matrix.frobenius_norm_def I I ℂ _ _ _ X, hsNorm, Real.sqrt_eq_rpow]
  congr 1
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [Complex.normSq_eq_norm_sq, Real.rpow_two]

lemma hsNorm_nonneg (X : Op I) : 0 ≤ hsNorm X := Real.sqrt_nonneg _

lemma hsNorm_sub_le_sum {ι : Type*} (s : Finset ι) (f : ι → Op I) :
    hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  letI := Matrix.frobeniusNormedAddCommGroup (m := I) (n := I) (α := ℂ)
  simp only [hsNorm_eq]
  exact norm_sum_le _ _

lemma hsNorm_smul (c : ℂ) (X : Op I) : hsNorm (c • X) = ‖c‖ * hsNorm X := by
  letI := Matrix.frobeniusNormedAddCommGroup (m := I) (n := I) (α := ℂ)
  letI := Matrix.frobeniusNormedSpace (m := I) (n := I) (R := ℂ) (α := ℂ)
  simp only [hsNorm_eq]
  exact norm_smul c X

lemma hsNorm_continuous : Continuous (fun X : Op I => hsNorm X) := by
  unfold hsNorm
  apply Real.continuous_sqrt.comp
  apply continuous_finset_sum; intro i _
  apply continuous_finset_sum; intro j _
  exact Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))

lemma app_continuous {n : ℕ} (Q : MOp n) : Continuous (fun Y : SOp n => app Y Q) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  show Continuous (fun Y : SOp n => ∑ r, ∑ s, Y (i, j) (r, s) * Q r s)
  apply continuous_finset_sum; intro r _
  apply continuous_finset_sum; intro s _
  exact (continuous_id.matrix_elem (i, j) (r, s)).mul continuous_const

lemma app_add {n : ℕ} (Y Z : SOp n) (Q : MOp n) : app (Y + Z) Q = app Y Q + app Z Q := by
  ext a b
  simp only [app, applySuper, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma app_zero {n : ℕ} (Q : MOp n) : app (0 : SOp n) Q = 0 := by
  ext a b
  simp [app, applySuper]

/-- `Y ↦ app Y Q` as an additive map. -/
def appHom {n : ℕ} (Q : MOp n) : SOp n →+ MOp n where
  toFun Y := app Y Q
  map_zero' := app_zero Q
  map_add' Y Z := app_add Y Z Q

lemma app_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SOp n) (Q : MOp n) :
    app (∑ i ∈ s, f i) Q = ∑ i ∈ s, app (f i) Q :=
  map_sum (appHom Q) f s

lemma app_smul {n : ℕ} (c : ℂ) (Y : SOp n) (Q : MOp n) : app (c • Y) Q = c • app Y Q := by
  ext a b
  simp only [app, applySuper, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  ring

end HS

end RL42

open RL42 in
/-- Lemma 4.2 (Polynomial Approximations to Heisenberg Evolution), arXiv:2606.23652v2, p. 28. In
the setting of Lemma 4.3 (local summands supported on their regions, adjoints annihilating the
identity, weighted strength `α`), for `q ≥ 1`, an operator `Q` supported on at most `q` sites,
`κ = ⌈q/k⌉`, every `ε ∈ (0, 1)` and every `t ∈ [0, (4αk)^{−1}]` (`t·4αk ≤ 1`, all `t ≥ 0` when `α = 0`), the Taylor polynomial
`Q^{(d)}(t) = Σ_{m=0}^d (t^m/m!)(L†)^m(Q)` of degree `d = κ + ⌈log₂(1/ε)⌉` satisfies (33)
`‖e^{tL†}(Q) − Q^{(d)}(t)‖₂ ≤ ε‖Q‖₂`. -/
theorem solution (n k : ℕ) (hk : 1 ≤ k) (K : Finset (Fin n) → SOp n)
    (hK : ∀ e ∈ regions n k, SupOpOn e (K e) ∧ app (adjHS (K e)) 1 = 0)
    (q : ℕ) (hq : 1 ≤ q) (A : Finset (Fin n)) (hA : A.card ≤ q) (Q : MOp n) (hQ : SuppOn A Q)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t * (4 * (⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e),
      norm22 (adjHS (K e))) * k) ≤ 1) :
    hsNorm (app (evolution (adjHS (∑ e ∈ regions n k, K e)) t) Q -
      ∑ m ∈ Finset.range ((q + k - 1) / k + ⌈Real.logb 2 (1 / ε)⌉₊ + 1),
        ((t ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) •
          app ((adjHS (∑ e ∈ regions n k, K e)) ^ m) Q) ≤ ε * hsNorm Q := by
  set Lad := adjHS (∑ e ∈ regions n k, K e) with hLdef
  set α := ⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e), norm22 (adjHS (K e)) with hαdef
  set κ := (q + k - 1) / k with hκdef
  set c := ⌈Real.logb 2 (1 / ε)⌉₊ with hcdef
  set M := κ + c + 1 with hMdef
  have hκ1 : 1 ≤ κ := by
    rw [hκdef, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hα0 : 0 ≤ α := by
    apply Real.iSup_nonneg; intro u
    apply Finset.sum_nonneg; intro e _
    apply Real.sSup_nonneg
    rintro r ⟨X, -, rfl⟩
    exact div_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)
  have hx0 : 0 ≤ t * α * k := by positivity
  have hx1 : t * α * k ≤ 1 / 4 := by nlinarith
  -- bound on the m-th term
  have hm : ∀ m : ℕ, hsNorm (app (Lad ^ m) Q) ≤ hsNorm Q * (α * k) ^ m *
      ((Nat.factorial (m + κ - 1) : ℝ) / (Nat.factorial (κ - 1) : ℝ)) := by
    intro m
    obtain ⟨Qm, hsum, -, -, hbound⟩ := RobustLindbladLearn.lemma_4_3 n k hk K hK q hq A hA Q hQ m
    rw [hsum]
    exact (hsNorm_sub_le_sum _ _).trans hbound
  have hterm : ∀ m : ℕ, (t ^ m / (Nat.factorial m : ℝ)) * hsNorm (app (Lad ^ m) Q) ≤
      hsNorm Q * 2 ^ (κ - 1) * (1 / 2) ^ m := by
    intro m
    have hfac : ((Nat.factorial (m + κ - 1) : ℝ)) =
        ((m + (κ - 1)).choose (κ - 1) : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial (κ - 1) : ℝ) := by
      have h1 : m + κ - 1 = m + (κ - 1) := by omega
      rw [h1]
      exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial m (κ - 1)).symm
    have hch : ((m + (κ - 1)).choose (κ - 1) : ℝ) ≤ 2 ^ (m + (κ - 1)) := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have hmf : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
    have hkf : (0 : ℝ) < Nat.factorial (κ - 1) := by exact_mod_cast Nat.factorial_pos _
    have hQ0 := hsNorm_nonneg Q
    calc (t ^ m / (Nat.factorial m : ℝ)) * hsNorm (app (Lad ^ m) Q)
        ≤ (t ^ m / (Nat.factorial m : ℝ)) * (hsNorm Q * (α * k) ^ m *
            ((Nat.factorial (m + κ - 1) : ℝ) / (Nat.factorial (κ - 1) : ℝ))) := by
          apply mul_le_mul_of_nonneg_left (hm m)
          positivity
      _ = hsNorm Q * (t * α * k) ^ m * ((m + (κ - 1)).choose (κ - 1) : ℝ) := by
          rw [hfac, mul_pow, mul_pow]
          field_simp
          ring
      _ ≤ hsNorm Q * (1 / 4) ^ m * 2 ^ (m + (κ - 1)) := by
          apply mul_le_mul _ hch (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ hQ0
          exact pow_le_pow_left₀ hx0 hx1 m
      _ = hsNorm Q * 2 ^ (κ - 1) * (1 / 2) ^ m := by
          rw [pow_add]
          have : ((1 : ℝ) / 4) ^ m * 2 ^ m = (1 / 2) ^ m := by
            rw [← mul_pow]; norm_num
          calc hsNorm Q * (1 / 4) ^ m * (2 ^ m * 2 ^ (κ - 1))
              = hsNorm Q * 2 ^ (κ - 1) * ((1 / 4) ^ m * 2 ^ m) := by ring
            _ = _ := by rw [this]
  -- the numeric tail bound
  have htail : ∀ N, M ≤ N → ∑ m ∈ Finset.Ico M N, (t ^ m / (Nat.factorial m : ℝ)) *
      hsNorm (app (Lad ^ m) Q) ≤ ε * hsNorm Q := by
    intro N hN
    have hQ0 := hsNorm_nonneg Q
    calc ∑ m ∈ Finset.Ico M N, (t ^ m / (Nat.factorial m : ℝ)) * hsNorm (app (Lad ^ m) Q)
        ≤ ∑ m ∈ Finset.Ico M N, hsNorm Q * 2 ^ (κ - 1) * (1 / 2) ^ m :=
          Finset.sum_le_sum (fun m _ => hterm m)
      _ = hsNorm Q * 2 ^ (κ - 1) * ∑ m ∈ Finset.Ico M N, (1 / 2 : ℝ) ^ m := by
          rw [Finset.mul_sum]
      _ ≤ hsNorm Q * 2 ^ (κ - 1) * ((1 / 2 : ℝ) ^ M / (1 - 1 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ = hsNorm Q * (1 / 2 : ℝ) ^ (c + 1) := by
          rw [hMdef]
          have hκe : κ + c + 1 = (κ - 1) + (c + 1) + 1 := by omega
          rw [hκe, pow_add, pow_add]
          have h2 : (2 : ℝ) ^ (κ - 1) * (1 / 2) ^ (κ - 1) = 1 := by rw [← mul_pow]; norm_num
          calc hsNorm Q * 2 ^ (κ - 1) * ((1 / 2) ^ (κ - 1) * (1 / 2) ^ (c + 1) * (1 / 2) ^ 1 /
                (1 - 1 / 2))
              = hsNorm Q * (1 / 2) ^ (c + 1) * (2 ^ (κ - 1) * (1 / 2) ^ (κ - 1)) := by ring
            _ = _ := by rw [h2, mul_one]
      _ ≤ ε * hsNorm Q := by
          have hcε : (1 / 2 : ℝ) ^ c ≤ ε := by
            have hlog : Real.logb 2 (1 / ε) ≤ c := Nat.le_ceil _
            have h2c : 1 / ε ≤ (2 : ℝ) ^ c := by
              have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
              rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at this
            rw [div_pow, one_pow]
            rw [div_le_iff₀ (by positivity)]
            rw [div_le_iff₀ hε0] at h2c
            linarith
          have h3 : (1 / 2 : ℝ) ^ (c + 1) ≤ (1 / 2) ^ c :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hQ0' := hsNorm_nonneg Q
          nlinarith
  -- partial sums of the exponential series
  have hpart : ∀ N : ℕ, app (∑ i ∈ Finset.range N, ((i.factorial : ℂ)⁻¹) • ((t : ℂ) • Lad) ^ i) Q =
      ∑ m ∈ Finset.range N, ((t ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) • app (Lad ^ m) Q := by
    intro N
    rw [app_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [smul_pow, smul_smul, app_smul]
    congr 1
    push_cast
    ring
  have hT : Filter.Tendsto (fun N : ℕ => app (∑ i ∈ Finset.range N,
      ((i.factorial : ℂ)⁻¹) • ((t : ℂ) • Lad) ^ i) Q) Filter.atTop
      (nhds (app (evolution Lad t) Q)) := by
    have h1 := (exp_hasSum ((t : ℂ) • Lad)).tendsto_sum_nat
    exact ((app_continuous Q).tendsto _).comp h1
  set T := ∑ m ∈ Finset.range M, ((t ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) • app (Lad ^ m) Q with hTdef
  have hcont : Continuous (fun Y : MOp n => hsNorm (Y - T)) :=
    hsNorm_continuous.comp (continuous_id.sub continuous_const)
  apply le_of_tendsto ((hcont.tendsto _).comp hT)
  rw [Filter.eventually_atTop]
  refine ⟨M, fun N hN => ?_⟩
  show hsNorm (app (∑ i ∈ Finset.range N, ((i.factorial : ℂ)⁻¹) • ((t : ℂ) • Lad) ^ i) Q - T) ≤ _
  rw [hpart, hTdef, ← Finset.sum_Ico_eq_sub _ hN]
  calc hsNorm (∑ m ∈ Finset.Ico M N, ((t ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) • app (Lad ^ m) Q)
      ≤ ∑ m ∈ Finset.Ico M N, hsNorm (((t ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) • app (Lad ^ m) Q) :=
        hsNorm_sub_le_sum _ _
    _ = ∑ m ∈ Finset.Ico M N, (t ^ m / (Nat.factorial m : ℝ)) * hsNorm (app (Lad ^ m) Q) := by
        apply Finset.sum_congr rfl; intro m _
        rw [hsNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ ε * hsNorm Q := htail N hN
