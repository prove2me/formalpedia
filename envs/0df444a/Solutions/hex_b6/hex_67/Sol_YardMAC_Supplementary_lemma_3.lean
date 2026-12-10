-- Prove2me | solution 1 for YardMAC.Supplementary.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T01:04:33.707509+00:00
-- url     : https://prove2.me/submissions/3f6d6f30-5e1f-4835-a7a1-b667aa20653d

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_31.hex_d9.Def_YardMAC_Supplementary_Entropy
import Definitions.hex_af.hex_4e.Def_QAlgorithms_Defs_QuantumOutputMetrics
import Definitions.hex_3c.hex_b3.Def_QAlgorithms_Defs_Learning
import Definitions.hex_92.hex_74.Def_QAlgorithms_Papers_Independent_Claimed50_P12
import Theorems.hex_9c.hex_8b.Thm_QAlgorithms_Papers_Independent_Claimed50_P12_backgroundAlickiFannes
import Theorems.hex_4f.hex_b1.Thm_QAlgorithms_Arunachalam_vnEntropy_subadditive

noncomputable section

open QAlgorithms Matrix Set Finset Polynomial
open scoped MatrixOrder ComplexOrder ComplexConjugate

theorem binEntropy2_concave : ConcaveOn ℝ (Set.Icc 0 1) binEntropy2 := by
  have hdiv : binEntropy2 = fun x => (Real.log 2)⁻¹ • Real.binEntropy x := by
    funext x; simp [binEntropy2, div_eq_inv_mul]
  rw [hdiv]
  exact Real.strictConcave_binEntropy.concaveOn.smul
    (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)

theorem binEntropy2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEntropy2 x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_pos (by norm_num)).le

theorem binEntropy2_le_one (x : ℝ) : binEntropy2 x ≤ 1 := by
  rw [binEntropy2, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

theorem binEntropy2_eq (x : ℝ) :
    binEntropy2 x = -(x * Real.logb 2 x) - (1 - x) * Real.logb 2 (1 - x) := by
  rw [binEntropy2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog, Real.logb]; ring

theorem afw_le {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    (1 + d) * Real.logb 2 (1 + d) - d * Real.logb 2 d ≤ 2 * binEntropy2 (2 * d) + 8 * d := by
  rcases eq_or_lt_of_le hd0 with hd | hd
  · simp [← hd, binEntropy2]
  · have h1 : (0 : ℝ) < 1 + d := by linarith
    have hafw : (1 + d) * Real.logb 2 (1 + d) - d * Real.logb 2 d
        = (1 + d) * binEntropy2 (d / (1 + d)) := by
      rw [binEntropy2_eq]
      have hsub : 1 - d / (1 + d) = 1 / (1 + d) := by field_simp; ring
      rw [hsub, Real.logb_div hd.ne' h1.ne', Real.logb_div one_ne_zero h1.ne', Real.logb_one]
      field_simp; ring
    rw [hafw]
    set lam := (1 + d) * (1 - 2 * d) with hlam
    have hlam0 : 0 ≤ lam := mul_nonneg (by linarith) (by linarith)
    have hlam1 : lam ≤ 1 := by rw [hlam]; nlinarith
    have harg : 2 * d = lam * (d / (1 + d)) + (1 - lam) * 1 := by
      rw [hlam]; field_simp; ring
    have hmem1 : d / (1 + d) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by linarith : (0 : ℝ) < 1 + d)]; linarith
    have hmem2 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hconc := binEntropy2_concave.2 hmem1 hmem2 hlam0 (by linarith : (0 : ℝ) ≤ 1 - lam) (by ring)
    simp only [smul_eq_mul] at hconc
    have hone : binEntropy2 1 = 0 := by simp [binEntropy2, Real.binEntropy_one]
    rw [hone] at hconc
    have harg2 : lam * (d / (1 + d)) + (1 - lam) * (1 : ℝ) = 2 * d := harg.symm
    rw [harg2] at hconc
    by_cases hdq : d ≤ 1 / 4
    · have hHnn : 0 ≤ binEntropy2 (d / (1 + d)) := binEntropy2_nonneg hmem1.1 hmem1.2
      have h2lam : (1 + d) ≤ 2 * lam := by rw [hlam]; nlinarith
      have hle1 : (1 + d) * binEntropy2 (d / (1 + d)) ≤ 2 * (lam * binEntropy2 (d / (1 + d))) := by
        nlinarith [mul_le_mul_of_nonneg_right h2lam hHnn]
      have hle2 : lam * binEntropy2 (d / (1 + d)) ≤ binEntropy2 (2 * d) := by linarith [hconc]
      linarith
    · have hle1 : (1 + d) * binEntropy2 (d / (1 + d)) ≤ 1 + d := by
        have h := binEntropy2_le_one (d / (1 + d))
        nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 + d)]
      have hHnn2 : 0 ≤ binEntropy2 (2 * d) := binEntropy2_nonneg (by linarith) (by linarith)
      have hdq' : (1 : ℝ) / 4 < d := lt_of_not_ge hdq
      linarith

theorem trace_cfc_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : ℂ) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

theorem vnEntropy_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) :
    vnEntropy ρ = ∑ i, -(hρ.eigenvalues i * Real.logb 2 (hρ.eigenvalues i)) := by
  unfold vnEntropy
  rw [trace_cfc_eq_sum hρ]
  have h1 : ((∑ i, ((hρ.eigenvalues i * Real.logb 2 (hρ.eigenvalues i) : ℝ) : ℂ))).re
      = ∑ i, hρ.eigenvalues i * Real.logb 2 (hρ.eigenvalues i) := by
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [h1, ← Finset.sum_neg_distrib]

theorem entropy_sum_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    0 ≤ ∑ i, -(lam i * Real.logb 2 (lam i)) ∧
    (∑ i, -(lam i * Real.logb 2 (lam i))) ≤ Real.logb 2 (Fintype.card ι : ℝ) := by
  have hle1 : ∀ i, lam i ≤ 1 := by
    intro i
    have := Finset.single_le_sum (fun j _ => hlam j) (Finset.mem_univ i)
    rwa [hsum] at this
  constructor
  · apply Finset.sum_nonneg
    intro i _
    by_cases hi : lam i = 0
    · simp [hi]
    · have hlog : Real.logb 2 (lam i) ≤ 0 := Real.logb_nonpos (by norm_num) (hlam i) (hle1 i)
      have : lam i * Real.logb 2 (lam i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hlam i) hlog
      linarith
  · -- Gibbs: ∑ -λᵢ log₂ λᵢ ≤ log₂(card) ⟺ ∑ λᵢ log₂(n λᵢ) ≥ 0
    have hne : Nonempty ι := by
      by_contra h; rw [not_nonempty_iff] at h; simp [h] at hsum
    have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hterm : ∀ i, 0 < lam i → lam i * Real.log ((Fintype.card ι : ℝ) * lam i)
        ≥ lam i * (1 - ((Fintype.card ι : ℝ) * lam i)⁻¹) := by
      intro i hi
      have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) * lam i := mul_pos hcard hi
      have := Real.one_sub_inv_le_log_of_pos hpos
      exact mul_le_mul_of_nonneg_left this hi.le
    have hsumge : (∑ i, lam i * Real.log ((Fintype.card ι : ℝ) * lam i))
        ≥ 1 - (Finset.univ.filter (fun i => 0 < lam i)).card / (Fintype.card ι : ℝ) := by
      have h1 : ∀ i, lam i * Real.log ((Fintype.card ι : ℝ) * lam i)
          ≥ lam i * (1 - ((Fintype.card ι : ℝ) * lam i)⁻¹) := by
        intro i
        by_cases hi : lam i = 0
        · simp [hi]
        · exact hterm i (lt_of_le_of_ne (hlam i) (Ne.symm hi))
      have h2 : (∑ i, lam i * (1 - ((Fintype.card ι : ℝ) * lam i)⁻¹)) ≤ (∑ i, lam i * Real.log ((Fintype.card ι : ℝ) * lam i)) := Finset.sum_le_sum (fun i _ => h1 i)
      have h3 : (∑ i, lam i * (1 - ((Fintype.card ι : ℝ) * lam i)⁻¹))
          = 1 - (Finset.univ.filter (fun i => 0 < lam i)).card / (Fintype.card ι : ℝ) := by
        have hsplit : ∀ i, lam i * (1 - ((Fintype.card ι : ℝ) * lam i)⁻¹)
            = lam i - lam i * ((Fintype.card ι : ℝ) * lam i)⁻¹ := fun i => by ring
        rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib, hsum]
        have hpart : (∑ i, lam i * ((Fintype.card ι : ℝ) * lam i)⁻¹)
            = (Finset.univ.filter (fun i => 0 < lam i)).card / (Fintype.card ι : ℝ) := by
          have hgoal : (∑ i, lam i * ((Fintype.card ι : ℝ) * lam i)⁻¹)
              = ∑ i ∈ Finset.univ.filter (fun i => 0 < lam i), lam i * ((Fintype.card ι : ℝ) * lam i)⁻¹ := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : 0 < lam i
            · rw [if_pos hi]
            · rw [if_neg hi]
              have : lam i = 0 := le_antisymm (le_of_not_gt (by simpa using hi)) (hlam i)
              simp [this]
          rw [hgoal]
          have : ∀ i, lam i * ((Fintype.card ι : ℝ) * lam i)⁻¹
              = if 0 < lam i then (Fintype.card ι : ℝ)⁻¹ else 0 := by
            intro i
            by_cases hi : 0 < lam i
            · rw [if_pos hi, _root_.mul_inv_rev]
              field_simp
            · rw [if_neg hi]
              have : lam i = 0 := le_antisymm (le_of_not_gt hi) (hlam i)
              simp [this]
          have hconst : ∀ i ∈ Finset.univ.filter (fun i => 0 < lam i),
              lam i * ((Fintype.card ι : ℝ) * lam i)⁻¹ = (Fintype.card ι : ℝ)⁻¹ := by
            intro i hi
            rw [Finset.mem_filter] at hi
            rw [this i, if_pos hi.2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          simp [div_eq_inv_mul, mul_comm]
        rw [hpart]
      linarith [h2, h3.ge]
    have hcardge : ((Finset.univ.filter (fun i => 0 < lam i)).card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hgibbs : 0 ≤ ∑ i, lam i * Real.log ((Fintype.card ι : ℝ) * lam i) := by
      have : (0:ℝ) ≤ 1 - (Finset.univ.filter (fun i => 0 < lam i)).card / (Fintype.card ι : ℝ) := by
        rw [sub_nonneg, div_le_one hcard]; exact hcardge
      linarith [hsumge, this]
    -- Convert: ∑ -λ log₂ λ = log₂ n - (1/log2)∑ λ ln(nλ) ≤ log₂ n
    have heq : (∑ i, -(lam i * Real.logb 2 (lam i)))
        = Real.logb 2 (Fintype.card ι : ℝ)
          - (∑ i, lam i * Real.log ((Fintype.card ι : ℝ) * lam i)) / Real.log 2 := by
      have hterm_eq : ∀ i, -(lam i * Real.logb 2 (lam i))
          = lam i * Real.logb 2 (Fintype.card ι : ℝ) - lam i * Real.logb 2 ((Fintype.card ι : ℝ) * lam i) := by
        intro i
        by_cases hi : lam i = 0
        · simp [hi]
        · rw [Real.logb_mul hcard.ne' hi]; ring
      rw [Finset.sum_congr rfl (fun i _ => hterm_eq i), Finset.sum_sub_distrib]
      have hA : (∑ i, lam i * Real.logb 2 (Fintype.card ι : ℝ)) = Real.logb 2 (Fintype.card ι : ℝ) := by
        rw [← Finset.sum_mul]; simp [hsum]
      have hB : (∑ i, lam i * Real.logb 2 ((Fintype.card ι : ℝ) * lam i))
          = (∑ i, lam i * Real.log ((Fintype.card ι : ℝ) * lam i)) / Real.log 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [Real.logb]; ring
      rw [hA, hB]
    rw [heq]
    have : 0 ≤ (∑ i, lam i * Real.log ((Fintype.card ι : ℝ) * lam i)) / Real.log 2 :=
      div_nonneg hgibbs hlog2.le
    linarith


theorem vnEntropy_bounds_of_density {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    0 ≤ vnEntropy ρ ∧ vnEntropy ρ ≤ Real.logb 2 (Fintype.card ι : ℝ) := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hlam : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hρ.1.eigenvalues_nonneg i
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at ht
    change (1 : ℂ) = ∑ i, (hH.eigenvalues i : ℂ) at ht
    exact_mod_cast ht.symm
  rw [vnEntropy_eq_sum hH]
  exact entropy_sum_bounds _ hlam hsum

theorem traceLeft_density {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (traceLeft ρ) := by
  refine ⟨?_, ?_⟩
  · have h : traceLeft ρ = ∑ a : A, ρ.submatrix (Prod.mk a) (Prod.mk a) := by
      ext b b'
      simp [traceLeft, Matrix.submatrix, Matrix.sum_apply]
    rw [h]
    exact Matrix.posSemidef_sum _ (fun a _ => hρ.1.submatrix _)
  · have e1 : (traceLeft ρ).trace = ∑ b, ∑ a, ρ (a, b) (a, b) := rfl
    have e2 : ρ.trace = ∑ ab : A × B, ρ ab ab := rfl
    rw [e1]
    rw [show (∑ b, ∑ a, ρ (a, b) (a, b)) = ρ.trace from by rw [e2, Fintype.sum_prod_type, Finset.sum_comm]]
    exact hρ.2

theorem traceRight_density {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (traceRight ρ) := by
  refine ⟨?_, ?_⟩
  · have h : traceRight ρ = ∑ b : B, ρ.submatrix (fun a => (a, b)) (fun a => (a, b)) := by
      ext a a'
      simp [traceRight, Matrix.submatrix, Matrix.sum_apply]
    rw [h]
    exact Matrix.posSemidef_sum _ (fun b _ => hρ.1.submatrix _)
  · have e1 : (traceRight ρ).trace = ∑ a, ∑ b, ρ (a, b) (a, b) := rfl
    have e2 : ρ.trace = ∑ ab : A × B, ρ ab ab := rfl
    rw [e1]
    rw [show (∑ a, ∑ b, ρ (a, b) (a, b)) = ρ.trace from by rw [e2, Fintype.sum_prod_type]]
    exact hρ.2

universe u v
theorem sum_f_eq_of_roots {m : Type u} {n : Type v} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    (∑ i, f ((isHermitian_conjTranspose_mul_self M).eigenvalues i))
    = ∑ j, f ((isHermitian_mul_conjTranspose_self M).eigenvalues j) := by
  have h1 := isHermitian_conjTranspose_mul_self M
  have h2 := isHermitian_mul_conjTranspose_self M
  have hcp := Matrix.charpoly_mul_comm' Mᴴ M
  have hr1 := h1.roots_charpoly_eq_eigenvalues
  have hr2 := h2.roots_charpoly_eq_eigenvalues
  have hP1 : (Mᴴ * M).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hP2 : (M * Mᴴ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hrootspow : ∀ (k : ℕ) (P : ℂ[X]) (hP : P ≠ 0), (X ^ k * P).roots = k • {0} + P.roots := by
    intro k P hP
    rw [Polynomial.roots_mul (by simp [hP]), Polynomial.roots_pow]
    simp [Polynomial.roots_X]
  have hsum_eq_u : ∀ {w : Type u} [Fintype w] (g : w → ℝ),
      (∑ i, f (g i)) = ((Multiset.map (fun i => ((g i : ℝ) : ℂ)) Finset.univ.val).map (fun z : ℂ => f z.re)).sum := by
    intro w _ g
    rw [Finset.sum, Multiset.map_map]
    congr 1
  have hsum_eq_v : ∀ {w : Type v} [Fintype w] (g : w → ℝ),
      (∑ i, f (g i)) = ((Multiset.map (fun i => ((g i : ℝ) : ℂ)) Finset.univ.val).map (fun z : ℂ => f z.re)).sum := by
    intro w _ g
    rw [Finset.sum, Multiset.map_map]
    congr 1
  have hzero : ∀ (k : ℕ) (s : Multiset ℂ),
      ((k • {0} + s).map (fun z : ℂ => f z.re)).sum = (s.map (fun z : ℂ => f z.re)).sum := by
    intro k s
    rw [Multiset.map_add, Multiset.sum_add]
    have : ((k • ({0} : Multiset ℂ)).map (fun z : ℂ => f z.re)).sum = 0 := by
      rw [Multiset.map_nsmul, Multiset.sum_nsmul]
      simp [hf0]
    rw [this, zero_add]
  calc (∑ i, f (h1.eigenvalues i))
      = (((Mᴴ * M).charpoly.roots).map (fun z : ℂ => f z.re)).sum := by
        rw [hr1]; exact hsum_eq_v h1.eigenvalues
    _ = (((X ^ Fintype.card m * (Mᴴ * M).charpoly).roots).map (fun z : ℂ => f z.re)).sum := by
        rw [hrootspow _ _ hP1, hzero]
    _ = (((X ^ Fintype.card n * (M * Mᴴ).charpoly).roots).map (fun z : ℂ => f z.re)).sum := by rw [hcp]
    _ = (((M * Mᴴ).charpoly.roots).map (fun z : ℂ => f z.re)).sum := by
        rw [hrootspow _ _ hP2, hzero]
    _ = ∑ j, f (h2.eigenvalues j) := by
        rw [hr2]; exact (hsum_eq_u h2.eigenvalues).symm


theorem vnEntropy_gram_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) :
    vnEntropy (Mᴴ * M) = vnEntropy (M * Mᴴ) := by
  rw [vnEntropy_eq_sum (isHermitian_conjTranspose_mul_self M),
      vnEntropy_eq_sum (isHermitian_mul_conjTranspose_self M)]
  exact sum_f_eq_of_roots M (fun x => -(x * Real.logb 2 x)) (by simp)


theorem vnEntropy_reindex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian) :
    vnEntropy (ρ.reindex e e) = vnEntropy ρ := by
  have h2 : (ρ.reindex e e).IsHermitian := hρ.reindex e
  rw [vnEntropy_eq_sum h2, vnEntropy_eq_sum hρ]
  have hcp : (ρ.reindex e e).charpoly = ρ.charpoly := Matrix.charpoly_reindex e ρ
  have hr1 := h2.roots_charpoly_eq_eigenvalues
  have hr2 := hρ.roots_charpoly_eq_eigenvalues
  rw [hcp] at hr1
  rw [hr1] at hr2
  -- hr2 : map (ofReal ∘ eig_ρ) univ = map (ofReal ∘ eig_reindex) univ
  have hmi := congrArg (Multiset.map (fun z : ℂ => -(z.re * Real.logb 2 z.re))) hr2
  simp only [Multiset.map_map, Function.comp_apply, RCLike.ofReal_re] at hmi
  rw [Finset.sum, Finset.sum]
  exact congrArg Multiset.sum hmi


theorem vnEntropy_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) :
    vnEntropy ρᵀ = vnEntropy ρ := by
  have h2 : ρᵀ.IsHermitian := by
    have hρeq : ρᴴ = ρ := hρ.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, hρeq]
  rw [vnEntropy_eq_sum h2, vnEntropy_eq_sum hρ]
  have hcp : ρᵀ.charpoly = ρ.charpoly := Matrix.charpoly_transpose ρ
  have hr1 := h2.roots_charpoly_eq_eigenvalues
  have hr2 := hρ.roots_charpoly_eq_eigenvalues
  rw [hcp] at hr1
  rw [hr1] at hr2
  have hmi := congrArg (Multiset.map (fun z : ℂ => -(z.re * Real.logb 2 z.re))) hr2
  simp only [Multiset.map_map, Function.comp_apply] at hmi
  rw [Finset.sum, Finset.sum]
  exact congrArg Multiset.sum hmi

theorem vnEntropy_pureDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    vnEntropy (pureDensity ψ) = 0 := by
  have hH : (pureDensity ψ).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [pureDensity, Matrix.of_apply, Matrix.conjTranspose_apply]
    simp [Complex.star_def, map_mul, mul_comm]
  have hidem : pureDensity ψ * pureDensity ψ = pureDensity ψ := by
    have hnorm : (∑ k, ψ k * conj (ψ k)) = 1 := by
      have h1 : ∀ k, ψ k * conj (ψ k) = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
        intro k
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Complex.ofReal_sum,
        ← EuclideanSpace.norm_sq_eq, hψ]
      simp
    ext i j
    simp only [pureDensity, Matrix.of_apply, Matrix.mul_apply]
    have hfactor : ∀ k, ψ i * conj (ψ k) * (ψ k * conj (ψ j))
        = (ψ i * conj (ψ j)) * (ψ k * conj (ψ k)) := fun k => by ring
    rw [Finset.sum_congr rfl (fun k _ => hfactor k), ← Finset.mul_sum, hnorm]
    simp
  rw [vnEntropy_eq_sum hH]
  apply Finset.sum_eq_zero
  intro i _
  -- λ = eigenvalues i satisfies λ² = λ via eigenvectorBasis
  set v : EuclideanSpace ℂ ι := hH.eigenvectorBasis i with hv
  have hvne : (v : ι → ℂ) ≠ 0 := by
    intro hv0
    have hnorm := hH.eigenvectorBasis.orthonormal.1 (i := i)
    rw [← hv] at hnorm
    have : v = 0 := by ext j; simpa using congrFun hv0 j
    rw [this] at hnorm
    simp at hnorm
  have heig : (pureDensity ψ) *ᵥ (v : ι → ℂ) = (hH.eigenvalues i : ℂ) • (v : ι → ℂ) := by
    have h := hH.mulVec_eigenvectorBasis i
    exact h
  have heig2 : (pureDensity ψ) *ᵥ ((pureDensity ψ) *ᵥ (v : ι → ℂ)) = (hH.eigenvalues i : ℂ) • (v : ι → ℂ) := by
    rw [Matrix.mulVec_mulVec, hidem]
    exact heig
  rw [heig, Matrix.mulVec_smul, heig] at heig2
  rw [smul_smul] at heig2
  -- λ² • v = λ • v, v ≠ 0 ⇒ λ² = λ in ℂ, then λ ∈ {0,1} in ℝ
  have hlam : (hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) = (hH.eigenvalues i : ℂ) := by
    by_contra hne
    have hsub : ((hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) - (hH.eigenvalues i : ℂ)) • (v : ι → ℂ) = 0 := by
      rw [sub_smul, heig2, sub_self]
    rw [smul_eq_zero] at hsub
    rcases hsub with h0 | h0
    · have : (hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) - (hH.eigenvalues i : ℂ) = 0 := h0
      exact hne (sub_eq_zero.mp this)
    · exact hvne h0
  have hlamR : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast hlam
  have hfact : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linear_combination hlamR
  rcases mul_eq_zero.mp hfact with h0 | h0
  · simp [h0]
  · have : hH.eigenvalues i = 1 := by linarith [sub_eq_zero.mp h0]
    simp [this]

theorem araki_lieb {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    vnEntropy (traceRight ρ) ≤ vnEntropy ρ + vnEntropy (traceLeft ρ) := by
  -- Purification via S = √ρ on D × D, D = A × B
  set S : Matrix (A × B) (A × B) ℂ := cfc Real.sqrt ρ with hS
  have hSnn : 0 ≤ S := cfc_nonneg (fun x _ => Real.sqrt_nonneg x)
  have hSherm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hSnn).isHermitian
  have hSsq : S * S = ρ := by
    rw [hS, ← cfc_mul Real.sqrt Real.sqrt ρ Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn]
    have hspec : ∀ x ∈ spectrum ℝ ρ, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hρ.1.nonneg hx
    have hcong : cfc (fun x => Real.sqrt x * Real.sqrt x) ρ = cfc id ρ :=
      cfc_congr (fun x hx => Real.mul_self_sqrt (hspec x hx))
    rw [hcong]; exact cfc_id ℝ ρ hρ.1.isHermitian
  -- Pure state Ψ on D × D from vec(S): Ψ p = S p.1 p.2
  set Ψ : EuclideanSpace ℂ ((A × B) × (A × B)) := WithLp.toLp 2 (fun pq => S pq.1 pq.2) with hΨ
  have hΨnorm : ‖Ψ‖ = 1 := by
    have htr : (∑ pq : (A × B) × (A × B), ‖S pq.1 pq.2‖ ^ 2) = (S * Sᴴ).trace.re := by
      rw [Fintype.sum_prod_type, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hsq : ‖Ψ‖ ^ 2 = 1 := by
      have h1 : ‖Ψ‖ ^ 2 = (S * Sᴴ).trace.re := by
        rw [EuclideanSpace.norm_sq_eq]
        exact htr
      have hSSadj : S * Sᴴ = ρ := by
        have hSeq : Sᴴ = S := hSherm.eq
        rw [hSeq]; exact hSsq
      rw [h1, hSSadj]
      have : ρ.trace.re = 1 := by rw [hρ.2]; simp
      exact this
    nlinarith [norm_nonneg Ψ]
  -- Pure density matrix on (A×B)×(A×B)
  set Ω : Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ := pureDensity Ψ with hΩ
  have hΩdens : IsDensityMatrix Ω := by
    refine ⟨pureDensity_posSemidef Ψ, ?_⟩
    show (pureDensity Ψ).trace = 1
    rw [Matrix.trace]
    simp only [pureDensity, Matrix.of_apply, Matrix.diag_apply]
    have h1 : (∑ pq : (A × B) × (A × B), Ψ pq * conj (Ψ pq)) = ((‖Ψ‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ pq : (A × B) × (A × B), Ψ pq * conj (Ψ pq) = ((‖Ψ pq‖ ^ 2 : ℝ) : ℂ) := by
        intro pq
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [Finset.sum_congr rfl (fun pq _ => hterm pq), ← Complex.ofReal_sum,
        EuclideanSpace.norm_sq_eq]
    rw [h1, hΨnorm]; simp
  -- Marginals of Ω: AB-system (first factor) traced over R=(A×B): partial traces
  -- Tr_R Ω = ρ via S*S=ρ; Tr_{AB} Ω = SᴴS = ρ as well (S Hermitian).
  have hΨapp : ∀ pq, Ψ pq = S pq.1 pq.2 := fun pq => rfl
  have hΩ_apply : ∀ p q, Ω p q = S p.1 p.2 * conj (S q.1 q.2) := by
    intro p q
    rw [hΩ]
    simp only [pureDensity, Matrix.of_apply, hΨapp]
  have hTrR : traceRight Ω = ρ := by
    ext i j
    simp only [traceRight, Matrix.of_apply, hΩ_apply]
    have hS2 : S * Sᴴ = ρ := by rw [hSherm.eq]; exact hSsq
    have := congrFun (congrFun hS2 i) j
    rw [Matrix.mul_apply] at this
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at this ⊢
    exact this
  -- Coefficient matrix N : A → (B × (A × B)), N a (b, r) = Ψ ((a, b), r) = S (a, b) r
  set N : Matrix A (B × (A × B)) ℂ := Matrix.of (fun a br => S (a, br.1) br.2) with hN
  have hNN : N * Nᴴ = traceRight ρ := by
    ext a a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hN, Matrix.of_apply, traceRight]
    rw [Fintype.sum_prod_type]
    have hρeq : ∀ x y, ρ x y = ∑ r, S x r * conj (S y r) := by
      intro x y
      have h2 : S * Sᴴ = ρ := by rw [hSherm.eq]; exact hSsq
      have := congrFun (congrFun h2 x) y
      rw [Matrix.mul_apply] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro r _
      simp [Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [hρeq (a, b) (a', b)]
    apply Finset.sum_congr rfl
    intro r _
    rfl
  -- BR marginal Ω_BR := traceLeft over A of reindexed Ω; equals (Nᴴ * N)ᵀ entrywise conj
  set e : ((A × B) × (A × B)) ≃ (A × (B × (A × B))) :=
    { toFun := fun p => (p.1.1, (p.1.2, p.2))
      invFun := fun p => ((p.1, p.2.1), p.2.2)
      left_inv := fun ⟨⟨a, b⟩, r⟩ => rfl
      right_inv := fun ⟨a, b, r⟩ => rfl } with he
  set Ω' : Matrix (A × (B × (A × B))) (A × (B × (A × B))) ℂ := Ω.reindex e e with hΩ'
  have hΩ'_dens : IsDensityMatrix Ω' := by
    have h1 : Ω'.PosSemidef := by
      rw [hΩ', Matrix.reindex]
      exact (Matrix.posSemidef_submatrix_equiv e.symm).mpr hΩdens.1
    refine ⟨h1, ?_⟩
    have htr : Ω'.trace = Ω.trace := by
      rw [hΩ', Matrix.trace, Matrix.trace, ← e.sum_comp]
      apply Finset.sum_congr rfl
      intro p _
      rfl
    rw [htr]
    exact hΩdens.2
  -- BR marginal: Ω_BR = traceLeft Ω' (on B × (A × B))
  set ΩBR : Matrix (B × (A × B)) (B × (A × B)) ℂ := traceLeft Ω' with hΩBR
  have hΩBRdens : IsDensityMatrix ΩBR := traceLeft_density hΩ'_dens
  have hΩBR_apply : ∀ x y, ΩBR x y = ∑ a, S (a, x.1) x.2 * conj (S (a, y.1) y.2) := by
    intro x y
    rw [hΩBR]
    simp only [traceLeft, Matrix.of_apply, hΩ', Matrix.reindex_apply, Matrix.submatrix_apply, hΩ_apply]
    rfl
  -- ΩBR = (Nᴴ * N)ᵀ entrywise: (NᴴN) x y = ∑ a conj(N a x) N a y; ΩBR x y = conj of that with x↔y... compute directly:
  have hΩBR_eq : ΩBR = (Nᴴ * N)ᵀ := by
    ext x y
    rw [hΩBR_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, hN, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_comm]
    rfl
  -- B-marginal of ΩBR: traceRight ΩBR = traceLeft ρ
  have hBBR : traceRight ΩBR = traceLeft ρ := by
    ext b b'
    simp only [traceRight, Matrix.of_apply, hΩBR_apply, traceLeft]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    have h2 : S * Sᴴ = ρ := by rw [hSherm.eq]; exact hSsq
    have := congrFun (congrFun h2 (a, b)) (a, b')
    rw [Matrix.mul_apply] at this
    simp only [Matrix.conjTranspose_apply] at this
    rw [← this]
    rfl
  -- R-marginal of ΩBR: traceLeft ΩBR = ρᵀ (entropy = S(ρ))
  have hRBR : traceLeft ΩBR = ρᵀ := by
    ext r r'
    simp only [traceLeft, Matrix.of_apply, hΩBR_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun p : A × B => S p r * conj (S p r'))]
    have h2 : S * S = ρ := hSsq
    have h3 := congrFun (congrFun h2 r') r
    rw [Matrix.mul_apply] at h3
    rw [← h3]
    apply Finset.sum_congr rfl
    intro x _
    have hSh : ∀ i j, conj (S i j) = S j i := by
      intro i j
      have h := congrFun (congrFun hSherm.eq j) i
      simpa [Matrix.conjTranspose] using h
    rw [hSh x r']
    ring
  -- Entropy chain
  have hSΩBR : vnEntropy ΩBR = vnEntropy (traceRight ρ) := by
    rw [hΩBR_eq, vnEntropy_transpose (by exact isHermitian_conjTranspose_mul_self N)]
    rw [← hNN]
    exact vnEntropy_gram_eq N
  have hsub := QAlgorithms.Arunachalam.vnEntropy_subadditive ΩBR hΩBRdens
  rw [hBBR, hRBR, vnEntropy_transpose hρ.1.isHermitian] at hsub
  rw [hSΩBR] at hsub
  linarith [hsub]

theorem araki_lieb_mirror {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    vnEntropy (traceLeft ρ) ≤ vnEntropy ρ + vnEntropy (traceRight ρ) := by
  set ρ' := ρ.reindex (Equiv.prodComm A B) (Equiv.prodComm A B) with hρ'
  have hρ'dens : IsDensityMatrix ρ' := by
    refine ⟨?_, ?_⟩
    · rw [hρ']
      exact (Matrix.posSemidef_submatrix_equiv (Equiv.prodComm A B).symm).mpr hρ.1
    · have htr : ρ'.trace = ρ.trace := by
        rw [hρ', Matrix.trace, Matrix.trace, ← (Equiv.prodComm A B).sum_comp]
        apply Finset.sum_congr rfl
        intro p _
        rfl
      rw [htr]
      exact hρ.2
  have h1 : traceRight ρ' = traceLeft ρ := by
    ext b b'
    simp only [traceRight, traceLeft, Matrix.of_apply, hρ', Matrix.reindex_apply, Matrix.submatrix_apply]
    rfl
  have h2 : traceLeft ρ' = traceRight ρ := by
    ext a a'
    simp only [traceLeft, traceRight, Matrix.of_apply, hρ', Matrix.reindex_apply, Matrix.submatrix_apply]
    rfl
  have h := araki_lieb hρ'dens
  rw [h1, h2, vnEntropy_reindex (Equiv.prodComm A B) hρ.1.isHermitian] at h
  exact h

theorem traceNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    0 ≤ traceNorm M := by
  rw [traceNorm]
  have hnn : (cfc Real.sqrt (Mᴴ * M)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg (fun x _ => Real.sqrt_nonneg x))
  have := hnn.trace_nonneg
  exact Complex.nonneg_iff.mp this |>.1


theorem binEntropy2_mono_half {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/2))
    (hy : y ∈ Set.Icc (0 : ℝ) (1/2)) (hxy : x ≤ y) :
    binEntropy2 x ≤ binEntropy2 y := by
  have hdiv : binEntropy2 = fun x => (Real.log 2)⁻¹ • Real.binEntropy x := by
    funext x; simp [binEntropy2, div_eq_inv_mul]
  have hmono : MonotoneOn binEntropy2 (Set.Icc 0 (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1/2))
    · rw [hdiv]
      exact (continuousOn_const (α := ℝ) (β := ℝ) (c := (Real.log 2)⁻¹)).smul (Real.binEntropy_continuous.continuousOn)
    · intro x hx
      rw [interior_Icc] at hx
      rw [hdiv]
      exact ((Real.differentiableAt_binEntropy hx.1.ne' (by linarith [hx.2] : x ≠ 1)).const_smul ((Real.log 2)⁻¹)).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hderiv : deriv binEntropy2 x = (Real.log (1 - x) - Real.log x) / Real.log 2 := by
        rw [hdiv]
        simp only [smul_eq_mul]
        rw [deriv_const_mul _ (Real.differentiableAt_binEntropy hx.1.ne' (by linarith [hx.2] : x ≠ 1))]
        rw [Real.deriv_binEntropy]
        field_simp
      rw [hderiv]
      have hpos : (0 : ℝ) < x := hx.1
      have hlt : x ≤ 1 - x := by linarith [hx.2]
      have hlog : Real.log x ≤ Real.log (1 - x) := Real.log_le_log hpos hlt
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      exact div_nonneg (by linarith) hlog2.le
  exact hmono hx hy hxy

theorem solution {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ σ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hdist : traceNorm (ρ - σ) ≤ ε) :
    |YardMAC.Supplementary.coherentInfo ρ - YardMAC.Supplementary.coherentInfo σ| ≤
      2 * binEntropy2 ε + 4 * Real.logb 2 (Fintype.card A) * ε := by
  -- δ = halved trace norm; generalizedTraceDistance ρ σ = δ for densities
  set δ := (2 : ℝ)⁻¹ * traceNorm (ρ - σ) with hδdef
  have hδ0 : 0 ≤ δ := by rw [hδdef]; have := traceNorm_nonneg (ρ - σ); positivity
  have hδle : δ ≤ ε / 2 := by rw [hδdef]; linarith [hdist]
  have hgen : QAlgorithms.Papers.Independent.Claimed50.P12.generalizedTraceDistance ρ σ = δ := by
    rw [QAlgorithms.Papers.Independent.Claimed50.P12.generalizedTraceDistance, traceDistance, hδdef]
    have htr : (ρ - σ).trace.re = 0 := by
      rw [Matrix.trace_sub, hρ.2, hσ.2]; simp
    rw [htr]; simp [hδdef]
  have hcoh : YardMAC.Supplementary.coherentInfo ρ - YardMAC.Supplementary.coherentInfo σ
      = -((vnEntropy ρ - vnEntropy (traceLeft ρ)) - (vnEntropy σ - vnEntropy (traceLeft σ))) := by
    unfold YardMAC.Supplementary.coherentInfo; ring
  rw [hcoh, abs_neg]
  set L := Real.logb 2 (Fintype.card A : ℝ) with hL
  have hLnn : 0 ≤ L := by
    rw [hL]
    by_cases hcard : Fintype.card A = 0
    · simp [hcard]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hcard)
  -- Trivial bound |condEnt diff| ≤ 2L (subadditivity + Araki–Lieb both directions)
  have htriv : |(vnEntropy ρ - vnEntropy (traceLeft ρ)) - (vnEntropy σ - vnEntropy (traceLeft σ))| ≤ 2 * L := by
    have hsubρ := QAlgorithms.Arunachalam.vnEntropy_subadditive ρ hρ
    have hsubσ := QAlgorithms.Arunachalam.vnEntropy_subadditive σ hσ
    have halρ := araki_lieb hρ
    have halρ' := araki_lieb_mirror hρ
    have halσ := araki_lieb hσ
    have halσ' := araki_lieb_mirror hσ
    have hσB := vnEntropy_bounds_of_density (traceLeft_density hρ)
    have hσA := vnEntropy_bounds_of_density (traceRight_density hρ)
    have hσB' := vnEntropy_bounds_of_density (traceLeft_density hσ)
    have hσA' := vnEntropy_bounds_of_density (traceRight_density hσ)
    have hcardA : (Fintype.card A : ℝ) ≥ 1 ∨ Fintype.card A = 0 := by
      rcases Nat.eq_zero_or_pos (Fintype.card A) with h | h
      · exact Or.inr h
      · exact Or.inl (by exact_mod_cast h)
    have hLdef' : L = Real.logb 2 (Fintype.card A : ℝ) := hL
    rw [abs_le]
    constructor <;> nlinarith [hsubρ, hsubσ, halρ, halρ', halσ, halσ', hσA.2, hσB.2, hσA'.2, hσB'.2, hLnn, hLdef'.ge]
  by_cases hcard1 : Fintype.card A = 1
  · -- |A| = 1: L = 0; trivial bound gives |D| ≤ 0 ≤ RHS (RHS = 2H(ε) ≥ 0)
    have hL0 : L = 0 := by rw [hL, hcard1]; simp
    have hHnn : 0 ≤ binEntropy2 ε := binEntropy2_nonneg hε0 hε1
    rw [hL0] at htriv
    rw [hL, hcard1]
    simp only [Nat.cast_one, Real.logb_one, mul_zero, add_zero]
    linarith [htriv, hHnn]
  · -- card A ≠ 1. If card A = 0 then ρ cannot be a density (trace over empty index = 0 ≠ 1):
    have hcardpos : 0 < Fintype.card A := by
      rcases Nat.eq_zero_or_pos (Fintype.card A) with h | h
      · exfalso
        have ht := hρ.2
        rw [Matrix.trace] at ht
        have hne : IsEmpty A := Fintype.card_eq_zero_iff.mp h
        have : (Finset.univ : Finset (A × B)) = ∅ := by
          rw [Finset.univ_eq_empty_iff]
          exact ⟨fun ⟨a, b⟩ => (hne.false a).elim⟩
        rw [this] at ht
        simp at ht
      · exact h
    have hLge1 : (1 : ℝ) ≤ L := by
      rw [hL]
      have h2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast (by omega : 2 ≤ Fintype.card A)
      calc (1 : ℝ) = Real.logb 2 2 := by simp
        _ ≤ Real.logb 2 (Fintype.card A : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
    -- Nonempty instances for AF theorem
    have hneA : Nonempty A := Fintype.card_pos_iff.mp hcardpos
    have hneB : Nonempty B := by
      by_contra h
      rw [not_nonempty_iff] at h
      exfalso
      have ht := hρ.2
      rw [Matrix.trace] at ht
      simp [h, Finset.univ_eq_empty] at ht
    by_cases hεhalf : ε ≤ 1 / 2
    · -- ε ≤ 1/2: use AF at δ (δ ≤ ε/2 ≤ 1/4 < 1/2 ✓), entropy part = 2H(2δ) ≤ 2H(ε) by monotonicity
      have hδlt : δ < 1 / 2 := by linarith [hδle, hεhalf, hδ0]
      have hAF := QAlgorithms.Papers.Independent.Claimed50.P12.backgroundAlickiFannes ρ σ hρ hσ
        (by rw [hgen]; exact hδlt)
      rw [hgen] at hAF
      have hid : (-4 * δ * Real.logb 2 (2 * δ) - 2 * (1 - 2 * δ) * Real.logb 2 (1 - 2 * δ))
          = 2 * binEntropy2 (2 * δ) := by
        rw [binEntropy2_eq]; ring
      have hmono := binEntropy2_mono_half (x := 2 * δ) (y := ε)
        ⟨by linarith, by linarith⟩ ⟨hε0, hεhalf⟩ (by linarith [hδle])
      have h8 : 8 * δ * L ≤ 4 * ε * L := by
        rw [hL]
        have := mul_le_mul_of_nonneg_right (by linarith [hδle] : (8 : ℝ) * δ ≤ 4 * ε) hLnn
        linarith [this]
      refine hAF.trans ?_
      have hrewrite : (8 * δ * Real.logb 2 (Fintype.card A : ℝ) - 4 * δ * Real.logb 2 (2 * δ)
          - 2 * (1 - 2 * δ) * Real.logb 2 (1 - 2 * δ))
          = 8 * δ * L + 2 * binEntropy2 (2 * δ) := by
        rw [hL]; linarith [hid]
      rw [hrewrite]
      have hgoal : (2 : ℝ) * binEntropy2 ε + 4 * ε * L ≥ 8 * δ * L + 2 * binEntropy2 (2 * δ) := by linarith [hmono, h8]
      rw [hL] at hgoal ⊢
      linarith [hgoal]
    · -- ε > 1/2: trivial bound 2L ≤ 2H(ε) + 4εL
      have hεhalf' : (1 : ℝ) / 2 < ε := lt_of_not_ge hεhalf
      have hHnn : 0 ≤ binEntropy2 ε := binEntropy2_nonneg hε0 hε1
      refine htriv.trans ?_
      have hgoal : (2 : ℝ) * L ≤ 2 * binEntropy2 ε + 4 * ε * L := by
        nlinarith [hLge1, hHnn, hεhalf'.le, hLnn]
      rw [hL] at hgoal ⊢
      linarith [hgoal]
end
