-- Prove2me | solution 1 for BosonAntiConc.corollary_1_E
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:50:36.126491+00:00
-- url     : https://prove2.me/submissions/157e0658-3988-49a9-86dc-be88e6c3fc07
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
import Theorems.hex_0f.hex_7b.Thm_BosonAntiConc_theorem_7
import Theorems.hex_9b.hex_ec.Thm_BosonAntiConc_theorem_2_B
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

namespace C1W312

variable {m : ℕ}

lemma hsEquiv_apply {n : ℕ} (A : Op m n) (p : Cfg m n × Cfg m n) :
    (hsEquiv m n A) p = A p.1 p.2 := rfl

lemma hs_inner {n : ℕ} (A B : Op m n) :
    inner ℂ (hsEquiv m n A) (hsEquiv m n B) = (Aᴴ * B).trace := by
  rw [PiLp.inner_apply]
  simp only [hsEquiv_apply, RCLike.inner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [mul_comm]
  rfl

lemma fockProj_mul_left {n : ℕ} (c : Cfg m n) (A : Op m n) (T X : Cfg m n) :
    (fockProj c * A) T X = if T = c then A c X else 0 := by
  rw [Matrix.mul_apply]
  simp only [fockProj, ite_and]
  by_cases hT : T = c
  · simp [hT]
  · simp [hT]

lemma mul_fockProj_right {n : ℕ} (s : Cfg m n) (A : Op m n) (c X : Cfg m n) :
    (A * fockProj s) c X = if X = s then A c s else 0 := by
  rw [Matrix.mul_apply]
  by_cases hX : X = s
  · subst hX
    rw [if_pos rfl, Finset.sum_eq_single X]
    · simp [fockProj]
    · intro b _ hb; simp [fockProj, hb]
    · intro h; exact absurd (Finset.mem_univ X) h
  · rw [if_neg hX]
    apply Finset.sum_eq_zero
    intro y _
    simp [fockProj, hX]

lemma trace_fock_fock {n : ℕ} (c s : Cfg m n) (A B : Op m n) :
    (fockProj c * A * fockProj s * B).trace = A c s * B s c := by
  have hassoc : fockProj c * A * fockProj s * B = fockProj c * (A * fockProj s * B) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.trace]
  simp only [Matrix.diag, fockProj_mul_left, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.mul_apply]
  simp only [mul_fockProj_right, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma fockProj_herm {n : ℕ} (R : Cfg m n) : (fockProj R).IsHermitian := by
  ext T S
  simp only [fockProj, Matrix.conjTranspose_apply]
  by_cases h : T = R ∧ S = R
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h, star_one]
  · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h, star_zero]

/-- the columns of `φ_n(U)` are unit vectors: `Σ_S p_U(S) = 1` (from the Hilbert–Schmidt
unitarity of `ω_n(U)`, Theorem 2 (Appendix B)) -/
lemma col_norm (n : ℕ) (h : n ≤ m) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    ∑ S : Cfg m n, pU m n h (U : Matrix (Fin m) (Fin m) ℂ) S = 1 := by
  set X := fockProj (Scf m n h) with hX
  have hU := (BosonAntiConc.theorem_2_B m).2.1 U n X X
  rw [hs_inner, hs_inner] at hU
  set φ := phi m n (U : Matrix (Fin m) (Fin m) ℂ) with hφ
  have hω : omegaU m n U X = φ * X * φᴴ := rfl
  rw [hω] at hU
  have hXh : Xᴴ = X := (fockProj_herm _).eq
  have e1 : (φ * X * φᴴ)ᴴ * (φ * X * φᴴ) = φ * (X * (φᴴ * φ) * X * φᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hXh]
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm] at hU
  have e2 : X * (φᴴ * φ) * X * φᴴ * φ = X * (φᴴ * φ) * X * (φᴴ * φ) := by
    simp only [Matrix.mul_assoc]
  rw [e2, hXh, hX, trace_fock_fock] at hU
  have e3 : fockProj (Scf m n h) * fockProj (Scf m n h) =
      fockProj (Scf m n h) * 1 * fockProj (Scf m n h) * 1 := by
    simp only [Matrix.mul_one]
  rw [e3, trace_fock_fock, Matrix.one_apply_eq, mul_one] at hU
  have hM : (φᴴ * φ) (Scf m n h) (Scf m n h) =
      ((∑ S : Cfg m n, pU m n h (U : Matrix (Fin m) (Fin m) ℂ) S : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro S _
    unfold pU
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [hM] at hU
  have hsq : (∑ S : Cfg m n, pU m n h (U : Matrix (Fin m) (Fin m) ℂ) S) ^ 2 = 1 := by
    have := hU
    rw [← Complex.ofReal_mul] at this
    have h2 := congrArg Complex.re this
    simp only [Complex.ofReal_re, Complex.one_re] at h2
    rw [sq]; exact h2
  have hnn : 0 ≤ ∑ S : Cfg m n, pU m n h (U : Matrix (Fin m) (Fin m) ℂ) S :=
    Finset.sum_nonneg (fun S _ => Complex.normSq_nonneg _)
  nlinarith [hsq, hnn]

end C1W312

namespace C1W312

variable {m : ℕ}

lemma pU_cont (n : ℕ) (h : n ≤ m) (S : Cfg m n) :
    Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ =>
      pU m n h (U : Matrix (Fin m) (Fin m) ℂ) S) := by
  unfold pU phi
  apply Complex.continuous_normSq.comp
  apply Continuous.div_const
  unfold Matrix.permanent
  apply continuous_finsetSum
  intro σ _
  apply continuous_finsetProd
  intro i _
  unfold subMat
  exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

lemma pU_nonneg (n : ℕ) (h : n ≤ m) (U : Matrix (Fin m) (Fin m) ℂ) (S : Cfg m n) :
    0 ≤ pU m n h U S := Complex.normSq_nonneg _

lemma pU_le_one (n : ℕ) (h : n ≤ m) (U : Matrix.unitaryGroup (Fin m) ℂ) (S : Cfg m n) :
    pU m n h (U : Matrix (Fin m) (Fin m) ℂ) S ≤ 1 := by
  rw [← col_norm n h U]
  exact Finset.single_le_sum (fun S _ => pU_nonneg n h _ S) (Finset.mem_univ S)

/-- the elementary Cauchy–Schwarz step `(∫_A Z)² ≤ μ(A) ∫_A Z²` -/
lemma cs_set {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X → ℝ) (hZ : Integrable Z μ) (hZ2 : Integrable (fun x => Z x ^ 2) μ)
    (A : Set X) (hA : MeasurableSet A) :
    (∫ x in A, Z x ∂μ) ^ 2 ≤ μ.real A * ∫ x in A, Z x ^ 2 ∂μ := by
  have hq : ∀ t : ℝ, 0 ≤ μ.real A * (t * t) + (-2 * ∫ x in A, Z x ∂μ) * t +
      ∫ x in A, Z x ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ x in A, (Z x - t) ^ 2 ∂μ :=
      setIntegral_nonneg hA (fun x _ => sq_nonneg _)
    have e : ∫ x in A, (Z x - t) ^ 2 ∂μ =
        ∫ x in A, Z x ^ 2 ∂μ - 2 * t * ∫ x in A, Z x ∂μ + t ^ 2 * μ.real A := by
      have h1 : (fun x => (Z x - t) ^ 2) = fun x => (Z x ^ 2 - (2 * t) * Z x) + t ^ 2 := by
        funext x; ring
      rw [h1, integral_add, integral_sub, integral_const_mul, setIntegral_const]
      · simp only [smul_eq_mul]; ring
      · exact hZ2.integrableOn
      · exact (hZ.const_mul _).integrableOn
      · exact (hZ2.sub (hZ.const_mul _)).integrableOn
      · exact integrableOn_const (by simp) (by simp)
    rw [e] at h0
    nlinarith [h0]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

end C1W312

namespace C1W312

variable {m : ℕ}

/-- **Paley–Zygmund**: `(1-α)² ≤ Pr[p_U(S) ≥ α/|Φ|] · P₂(m,n)` -/
lemma pz (n : ℕ) (h : n ≤ m) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) ^ 2 ≤ antiConcProb m n α * P2 m n := by
  unfold antiConcProb P2
  rw [dif_pos h, dif_pos h]
  set N := (Fintype.card (Cfg m n) : ℝ) with hNdef
  have hN : 0 < N := by
    rw [hNdef]; exact_mod_cast Fintype.card_pos_iff.mpr ⟨Scf m n h⟩
  set μ := QAdvFew.PoQOracle.Supplement.haarU (Fin m) with hμ
  set Z : Cfg m n → Matrix.unitaryGroup (Fin m) ℂ → ℝ :=
    fun S U => pU m n h (U : Matrix (Fin m) (Fin m) ℂ) S with hZdef
  have hZm : ∀ S, Measurable (Z S) := fun S => (pU_cont n h S).measurable
  have hZi : ∀ S, Integrable (Z S) μ := by
    intro S
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hZm S).aestronglyMeasurable
      (ae_of_all _ (fun U => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (pU_nonneg n h _ S)]
    exact pU_le_one n h U S
  have hZ2i : ∀ S, Integrable (fun U => Z S U ^ 2) μ := by
    intro S
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((hZm S).pow_const 2).aestronglyMeasurable (ae_of_all _ (fun U => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 := pU_nonneg n h (U : Matrix (Fin m) (Fin m) ℂ) S
    have h1 := pU_le_one n h U S
    change pU m n h (U : Matrix (Fin m) (Fin m) ℂ) S ^ 2 ≤ 1
    nlinarith
  set A : Cfg m n → Set (Matrix.unitaryGroup (Fin m) ℂ) :=
    fun S => {U | α / N ≤ Z S U} with hAdef
  have hAm : ∀ S, MeasurableSet (A S) := fun S => measurableSet_le measurable_const (hZm S)
  -- the mean is `1/|Φ|`
  have F1 : ∑ S : Cfg m n, ∫ U, Z S U ∂μ = 1 := by
    rw [← integral_finsetSum _ (fun S _ => hZi S)]
    have : (fun U => ∑ S : Cfg m n, Z S U) = fun _ => (1 : ℝ) := by
      funext U; exact col_norm n h U
    rw [this]
    simp
  -- truncation
  have F3 : ∀ S, ∫ U, Z S U ∂μ ≤ (∫ U in A S, Z S U ∂μ) + α / N := by
    intro S
    rw [← integral_add_compl (hAm S) (hZi S)]
    have hle : ∫ U in (A S)ᶜ, Z S U ∂μ ≤ ∫ U in (A S)ᶜ, α / N ∂μ := by
      apply setIntegral_mono_on (hZi S).integrableOn
        (integrableOn_const (by simp) (by simp)) (hAm S).compl
      intro U hU
      simp only [Set.mem_compl_iff, hAdef, Set.mem_ofPred_eq, not_le] at hU
      exact hU.le
    rw [setIntegral_const, smul_eq_mul] at hle
    have hr : μ.real (A S)ᶜ ≤ 1 := by
      rw [hμ]; exact measureReal_le_one
    have hαN : 0 ≤ α / N := div_nonneg hα0 hN.le
    nlinarith [measureReal_nonneg (μ := μ) (s := (A S)ᶜ)]
  have F4 : 1 - α ≤ ∑ S : Cfg m n, ∫ U in A S, Z S U ∂μ := by
    have := Finset.sum_le_sum (fun S (_ : S ∈ Finset.univ) => F3 S)
    rw [F1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [← hNdef] at this
    have : (N : ℝ) * (α / N) = α := by field_simp
    linarith
  -- Cauchy–Schwarz for each `S`
  have F5 : ∀ S, (∫ U in A S, Z S U ∂μ) ^ 2 ≤ μ.real (A S) * ∫ U, Z S U ^ 2 ∂μ := by
    intro S
    have h1 := cs_set μ (Z S) (hZi S) (hZ2i S) (A S) (hAm S)
    have h2 : ∫ U in A S, Z S U ^ 2 ∂μ ≤ ∫ U, Z S U ^ 2 ∂μ :=
      setIntegral_le_integral (hZ2i S) (ae_of_all _ (fun U => sq_nonneg _))
    nlinarith [measureReal_nonneg (μ := μ) (s := A S)]
  -- discrete Cauchy–Schwarz
  have hb : ∀ S, 0 ≤ ∫ U, Z S U ^ 2 ∂μ := fun S => integral_nonneg (fun U => sq_nonneg _)
  have F6 : (∑ S : Cfg m n, ∫ U in A S, Z S U ∂μ) ^ 2 ≤
      (∑ S : Cfg m n, μ.real (A S)) * ∑ S : Cfg m n, ∫ U, Z S U ^ 2 ∂μ := by
    have ha : ∀ S, ∫ U in A S, Z S U ∂μ ≤
        Real.sqrt (μ.real (A S)) * Real.sqrt (∫ U, Z S U ^ 2 ∂μ) := by
      intro S
      rw [← Real.sqrt_mul measureReal_nonneg]
      exact (le_abs_self _).trans (Real.abs_le_sqrt (F5 S))
    have hs := Finset.sum_le_sum (fun S (_ : S ∈ Finset.univ) => ha S)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun S => Real.sqrt (μ.real (A S))) (fun S => Real.sqrt (∫ U, Z S U ^ 2 ∂μ))
    simp only [Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt (hb _)] at hcs
    have h0 : 0 ≤ ∑ S : Cfg m n, ∫ U in A S, Z S U ∂μ := by linarith
    calc (∑ S : Cfg m n, ∫ U in A S, Z S U ∂μ) ^ 2
        ≤ (∑ S : Cfg m n, Real.sqrt (μ.real (A S)) * Real.sqrt (∫ U, Z S U ^ 2 ∂μ)) ^ 2 :=
          pow_le_pow_left₀ h0 hs 2
      _ ≤ _ := hcs
  have h1α : 0 ≤ 1 - α := by linarith
  calc (1 - α) ^ 2 ≤ (∑ S : Cfg m n, ∫ U in A S, Z S U ∂μ) ^ 2 := pow_le_pow_left₀ h1α F4 2
    _ ≤ (∑ S : Cfg m n, μ.real (A S)) * ∑ S : Cfg m n, ∫ U, Z S U ^ 2 ∂μ := F6
    _ = 1 / N * (∑ S : Cfg m n, μ.real (A S)) * (N * ∑ S : Cfg m n, ∫ U, Z S U ^ 2 ∂μ) := by
        field_simp

end C1W312

namespace C1W312

lemma antiConcProb_nonneg (m n : ℕ) (α : ℝ) : 0 ≤ antiConcProb m n α := by
  unfold antiConcProb
  split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun S _ => measureReal_nonneg))
  · exact le_rfl

end C1W312

open C1W312 in
theorem solution (c β : ℝ) (hc : 1 ≤ c) (hβ1 : 1 ≤ β) (hβ2 : β < 2) (m : ℕ → ℕ)
    (hmn : ∀ᶠ n in atTop, |(m n : ℝ) - c * (n : ℝ) ^ β| ≤ 1 ∧ n ≤ m n)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (1 - ε) * (1 - α) ^ 2 / (1 + (m n : ℝ) / n) ≤ antiConcProb (m n) n α := by
  intro ε hε
  have h7 := (BosonAntiConc.theorem_7 c β (by linarith) hβ1 m hmn).2.2.1 hβ2 (β / 2)
    (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := h7.bound
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hγ : 0 < β / 2 / 2 := by linarith
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- `C' n^{-β/4} → 0`
  have E4 : ∀ᶠ n : ℕ in atTop, C' * (n : ℝ) ^ (-(β / 2) / 2) < ε / 2 := by
    have ht : Tendsto (fun n : ℕ => C' * (n : ℝ) ^ (-(β / 2 / 2))) atTop (𝓝 (C' * 0)) :=
      ((tendsto_rpow_neg_atTop hγ).comp hnat).const_mul C'
    rw [mul_zero] at ht
    have := ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
    filter_upwards [this] with n hn
    rwa [show -(β / 2) / 2 = -(β / 2 / 2) by ring]
  -- `C' n^{β-2} → 0`
  have E5 : ∀ᶠ n : ℕ in atTop, C' * (n : ℝ) ^ (β - 2) < ε * c / 4 := by
    have ht : Tendsto (fun n : ℕ => C' * (n : ℝ) ^ (-(2 - β))) atTop (𝓝 (C' * 0)) :=
      ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 - β)).comp hnat).const_mul C'
    rw [mul_zero] at ht
    have := ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε * c / 4))
    filter_upwards [this] with n hn
    rwa [show β - 2 = -(2 - β) by ring]
  -- `n^β → ∞`
  have E6 : ∀ᶠ n : ℕ in atTop, 2 / c ≤ (n : ℝ) ^ β :=
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < β)).comp hnat).eventually_ge_atTop _
  filter_upwards [hmn, hC, E4, E5, E6, eventually_ge_atTop 1] with n hmn' hCn h4 h5 h6 hn1
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hdist, hnm⟩ := hmn'
  set f := P2 (m n) n - (m n : ℝ) / n - 1 with hf
  set D := 1 + (m n : ℝ) / n with hD
  have hmn0 : (0 : ℝ) ≤ (m n : ℝ) / n := by positivity
  have hD1 : 1 ≤ D := by linarith
  -- the error bound
  have hg0 : 0 ≤ (n : ℝ) ^ (-(β / 2) / 2) + (n : ℝ) ^ (2 * β - 3) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg0] at hCn
  have hCC : C * ((n : ℝ) ^ (-(β / 2) / 2) + (n : ℝ) ^ (2 * β - 3)) ≤
      C' * ((n : ℝ) ^ (-(β / 2) / 2) + (n : ℝ) ^ (2 * β - 3)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hg0
  have hsplit : (n : ℝ) ^ (2 * β - 3) = (n : ℝ) ^ (β - 2) * (n : ℝ) ^ (β - 1) := by
    rw [← Real.rpow_add hn]; ring_nf
  have hmlow : c / 2 * (n : ℝ) ^ (β - 1) ≤ (m n : ℝ) / n := by
    rw [Real.rpow_sub_one hn.ne', le_div_iff₀ hn]
    have h1 : c * (n : ℝ) ^ β - 1 ≤ m n := by
      have := (abs_le.mp hdist).1; linarith
    have h2 : 1 ≤ c / 2 * (n : ℝ) ^ β := by
      have : 2 / c * c = 2 := by field_simp
      nlinarith
    field_simp
    nlinarith
  have hpow : 0 ≤ (n : ℝ) ^ (β - 1) := by positivity
  have hferr : |f| ≤ ε / 2 * D := by
    have e1 : C' * (n : ℝ) ^ (2 * β - 3) ≤ ε / 2 * ((m n : ℝ) / n) := by
      rw [hsplit, ← mul_assoc]
      calc C' * (n : ℝ) ^ (β - 2) * (n : ℝ) ^ (β - 1) ≤ ε * c / 4 * (n : ℝ) ^ (β - 1) :=
            mul_le_mul_of_nonneg_right h5.le hpow
        _ = ε / 2 * (c / 2 * (n : ℝ) ^ (β - 1)) := by ring
        _ ≤ ε / 2 * ((m n : ℝ) / n) := mul_le_mul_of_nonneg_left hmlow (by linarith)
    have : |f| ≤ C' * (n : ℝ) ^ (-(β / 2) / 2) + C' * (n : ℝ) ^ (2 * β - 3) := by
      rw [← mul_add]; exact hCn.trans hCC
    rw [hD]; nlinarith
  by_cases hε1 : 1 ≤ ε
  · have : (1 - ε) * (1 - α) ^ 2 / D ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    exact this.trans (antiConcProb_nonneg _ _ _)
  · push_neg at hε1
    have hP2 : P2 (m n) n = D + f := by rw [hf, hD]; ring
    have hfa := abs_le.mp hferr
    have hPpos : 0 < P2 (m n) n := by rw [hP2]; nlinarith
    have hkey : (1 - ε) * P2 (m n) n ≤ D := by rw [hP2]; nlinarith
    have hpz := pz n hnm α hα0 hα1
    have hDpos : 0 < D := by linarith
    rw [div_le_iff₀ hDpos]
    have h1α : 0 ≤ (1 - α) ^ 2 := sq_nonneg _
    have hA := antiConcProb_nonneg (m n) n α
    calc (1 - ε) * (1 - α) ^ 2 = (1 - α) ^ 2 * (1 - ε) := by ring
      _ ≤ antiConcProb (m n) n α * P2 (m n) n * (1 - ε) :=
          mul_le_mul_of_nonneg_right hpz (by linarith)
      _ = antiConcProb (m n) n α * ((1 - ε) * P2 (m n) n) := by ring
      _ ≤ antiConcProb (m n) n α * D := mul_le_mul_of_nonneg_left hkey hA
