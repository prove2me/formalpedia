-- Prove2me | solution 1 for GaussFlowTest.theorem_F_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:08:39.031569+00:00
-- url     : https://prove2.me/submissions/f626471f-55c5-4866-be13-3919299d639c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Theorems.hex_7d.hex_8a.Thm_GaussFlowTest_proposition_F_15
import Theorems.hex_b7.hex_44.Thm_GaussFlowTest_lemma_F_11
import Theorems.hex_64.hex_1e.Thm_GaussFlowTest_eq_D_101
import Theorems.hex_28.hex_88.Thm_GaussFlowTest_lemma_F_14

namespace W3F12

open GaussFlowTest GaussTesting

section TP
variable {ι : Type*}

theorem summable_norm_mul (f g : Ell2 ι) : Summable (fun i => ‖f i‖ * ‖g i‖) := by
  have hf := (memℓp_two_iff _).1 f.2
  have hg := (memℓp_two_iff _).1 g.2
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) ((hf.add hg).div_const 2)
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]

theorem norm_inner_C (a b : ℂ) : ‖inner ℂ a b‖ = ‖a‖ * ‖b‖ := by
  rw [RCLike.inner_apply', norm_mul, RCLike.norm_conj]

theorem summable_inner_norm (f g : Ell2 ι) : Summable (fun i => ‖inner ℂ (f i) (g i)‖) := by
  refine (summable_norm_mul f g).congr (fun i => ?_)
  rw [norm_inner_C]

theorem prodVec_apply {k : ℕ} (us : Fin k → Ell2 ι) (x : Fin k → ι) :
    prodVec us x = ∏ j, us j (x j) := rfl

theorem inner_prodVec : ∀ (k : ℕ) (us vs : Fin k → Ell2 ι),
    inner ℂ (prodVec us) (prodVec vs) = ∏ c, inner ℂ (us c) (vs c)
  | 0, us, vs => by
    rw [lp.inner_eq_tsum]
    rw [tsum_eq_single (fun i : Fin 0 => i.elim0) (fun b hb => absurd (Subsingleton.elim b _) hb)]
    simp [prodVec_apply]
  | k + 1, us, vs => by
    have ih := inner_prodVec k (fun c => us c.succ) (fun c => vs c.succ)
    rw [Fin.prod_univ_succ, ← ih]
    simp only [lp.inner_eq_tsum]
    rw [tsum_mul_tsum_of_summable_norm (summable_inner_norm _ _) (summable_inner_norm _ _),
      ← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).tsum_eq]
    congr 1
    ext ⟨y, x'⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, prodVec_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    simp only [RCLike.inner_apply', map_mul, map_prod]
    ring

theorem tpow_eq_prodVec (k : ℕ) (ψ : Ell2 ι) : tpow k ψ = prodVec (fun _ => ψ) := rfl

theorem inner_tpow (k : ℕ) (ψ φ : Ell2 ι) : inner ℂ (tpow k ψ) (tpow k φ) = (inner ℂ ψ φ) ^ k := by
  rw [tpow_eq_prodVec, tpow_eq_prodVec, inner_prodVec]
  simp

theorem norm_tpow (k : ℕ) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) : ‖tpow k ψ‖ = 1 := by
  have h := inner_tpow k ψ ψ
  have e1 : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [e1, one_pow] at h
  have h3 : ‖tpow k ψ‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h]; simp
  have h4 : 0 ≤ ‖tpow k ψ‖ := norm_nonneg _
  nlinarith

end TP

theorem re_inner_self' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  have := @inner_self_eq_norm_sq ℂ _ _ _ _ x
  simpa using this

theorem inner_self_proj {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) (t : Ell2 α) :
    inner ℂ t (proj K t) = inner ℂ (proj K t) (proj K t) := by
  have h : inner ℂ (t - proj K t) (proj K t) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
      (Submodule.sub_starProjection_mem_orthogonal _)
  rw [inner_sub_left, sub_eq_zero] at h
  exact h

theorem rejProb_eq {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (ψ : Ell2 ι) :
    rejProb K ψ = 1 - ‖proj K (tpow q ψ)‖ ^ 2 := by
  rw [rejProb, inner_self_proj, re_inner_self']

theorem pyth {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) (t : Ell2 α) :
    ‖t - proj K t‖ ^ 2 = ‖t‖ ^ 2 - ‖proj K t‖ ^ 2 := by
  rw [← re_inner_self', inner_sub_left, inner_sub_right, inner_sub_right, inner_self_proj]
  have h2 : inner ℂ (proj K t) t = inner ℂ (proj K t) (proj K t) := by
    rw [← inner_conj_symm, inner_self_proj, inner_conj_symm]
  rw [h2]
  simp only [Complex.sub_re, re_inner_self']
  ring

/-- a perfectly accepted unit vector is fixed by the projector -/
theorem fix_of_rej0 {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (g : Ell2 ι)
    (hg : ‖g‖ = 1) (h0 : rejProb K g = 0) : proj K (tpow q g) = tpow q g := by
  have h1 : ‖proj K (tpow q g)‖ ^ 2 = 1 := by rw [rejProb_eq] at h0; linarith
  have h2 := pyth K (tpow q g)
  rw [h1, norm_tpow q g hg] at h2
  have h3 : ‖tpow q g - proj K (tpow q g)‖ = 0 := by
    have : ‖tpow q g - proj K (tpow q g)‖ ^ 2 = 0 := by rw [h2]; norm_num
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rw [norm_eq_zero, sub_eq_zero] at h3
  exact h3.symm

/-- the universal upper bound from one perfectly accepted target -/
theorem rej_le {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (g ψ : Ell2 ι)
    (hg : ‖g‖ = 1) (hfix : proj K (tpow q g) = tpow q g) :
    rejProb K ψ ≤ 1 - ‖inner ℂ g ψ‖ ^ (2 * q) := by
  rw [rejProb_eq]
  have h1 : inner ℂ (tpow q g) (tpow q ψ) = inner ℂ (tpow q g) (proj K (tpow q ψ)) := by
    conv_lhs => rw [← hfix]
    unfold proj
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  have h2 : ‖inner ℂ (tpow q g) (proj K (tpow q ψ))‖ ≤ ‖proj K (tpow q ψ)‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (tpow q g) (proj K (tpow q ψ))
    rwa [norm_tpow q g hg, one_mul] at this
  rw [← h1, inner_tpow, norm_pow] at h2
  have h3 : (‖inner ℂ g ψ‖ ^ q) ^ 2 ≤ ‖proj K (tpow q ψ)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  rw [← pow_mul, mul_comm] at h3
  linarith

theorem distTo_eq_max {α : Type*} (ψ : Ell2 α) (T : Set (Ell2 α)) (g : Ell2 α) (hg : g ∈ T)
    (hmax : ∀ g' ∈ T, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖) : distTo ψ T = pdist ψ g := by
  unfold distTo
  apply le_antisymm
  · have hbdd : BddBelow (pdist ψ '' T) := ⟨0, by
      rintro _ ⟨g', _, rfl⟩
      exact Real.sqrt_nonneg _⟩
    exact csInf_le hbdd ⟨g, hg, rfl⟩
  · apply le_csInf (Set.Nonempty.image (pdist ψ) ⟨g, hg⟩)
    rintro _ ⟨g', hg', rfl⟩
    unfold pdist
    apply Real.sqrt_le_sqrt
    have := hmax g' hg'
    nlinarith [norm_nonneg (inner ℂ g' ψ)]

theorem pdist_sq {α : Type*} (ψ g : Ell2 α) (hg : ‖g‖ = 1) (hψ : ‖ψ‖ = 1) :
    pdist ψ g ^ 2 = 1 - ‖inner ℂ g ψ‖ ^ 2 := by
  unfold pdist
  have h := norm_inner_le_norm (𝕜 := ℂ) g ψ
  rw [hg, hψ, one_mul] at h
  exact Real.sq_sqrt (by nlinarith [norm_nonneg (inner ℂ g ψ)])

theorem Uq_pdist {α : Type*} (q : ℕ) (ψ g : Ell2 α) (hg : ‖g‖ = 1) (hψ : ‖ψ‖ = 1) :
    Uq q (pdist ψ g ^ 2) = 1 - ‖inner ℂ g ψ‖ ^ (2 * q) := by
  rw [Uq, pdist_sq ψ g hg hψ, pow_mul]
  ring

theorem ellB_lower (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 3 * x / 32 ≤ ellB x := by
  unfold ellB ellK
  have hy0 : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
  have hy1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
  split_ifs with ha hb hb
  · have hy2 : x / 2 ≤ x * (1 - x) := by nlinarith
    nlinarith [mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ 3 / 4 - x * (1 - x))]
  · exfalso; nlinarith
  · nlinarith
  · exfalso; norm_num at hb

theorem quadrature_smul {n : ℕ} (m : Fin n ⊕ Fin n) (c : ℂ) (f : (Fin n → ℕ) → ℂ)
    (x : Fin n → ℕ) : quadrature m (fun y => c * f y) x = c * quadrature m f x := by
  rcases m with j | j <;> simp only [quadrature, lower, raise] <;> ring

theorem Gb_smul {n : ℕ} (g : Ell2 (Fin n → ℕ)) (hg : g ∈ Gb n) (c : ℂ) (hc : ‖c‖ = 1) :
    c • g ∈ Gb n := by
  obtain ⟨hn, S, hS, r, heq⟩ := hg
  refine ⟨by rw [norm_smul, hc, hn, one_mul], S, hS, r, fun j x => ?_⟩
  have e : (fun y => (c • g : Ell2 (Fin n → ℕ)) y) = fun y => c * g y := by
    funext y; rfl
  rw [e]
  simp only [quadrature_smul]
  have := heq j x
  have e2 : (c • g : Ell2 (Fin n → ℕ)) x = c * g x := rfl
  rw [e2]
  calc ∑ m, ((S (Sum.inl j) m : ℂ) + Complex.I * (S (Sum.inr j) m : ℂ)) *
        (c * quadrature m (fun y => g y) x) +
      ((r (Sum.inl j) : ℂ) + Complex.I * (r (Sum.inr j) : ℂ)) * (c * g x)
      = c * (∑ m, ((S (Sum.inl j) m : ℂ) + Complex.I * (S (Sum.inr j) m : ℂ)) *
        quadrature m (fun y => g y) x +
      ((r (Sum.inl j) : ℂ) + Complex.I * (r (Sum.inr j) : ℂ)) * g x) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun m _ => by ring)
        · ring
    _ = 0 := by rw [this, mul_zero]

end W3F12

open GaussFlowTest
open GaussTesting Asymptotics

theorem solution (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    (ellB (distTo ψ (Gb n) ^ 2) ≤ Rdiff4 ψ ∧ Rdiff4 ψ ≤ Uq 4 (distTo ψ (Gb n) ^ 2)) ∧
    (4 / 9 * ellB (distTo ψ (Gb n) ^ 2) ≤ 4 / 9 * Rdiff4 ψ ∧
      4 / 9 * Rdiff4 ψ ≤ rejProb (testGq n 3) ψ ∧
      rejProb (testGq n 3) ψ ≤ Uq 3 (distTo ψ (Gb n) ^ 2)) ∧
    (3 / 32 * distTo ψ (Gb n) ^ 2 ≤ Rdiff4 ψ ∧ distTo ψ (Gb n) ^ 2 / 24 ≤ rejProb (testGq n 3) ψ) ∧
    ((Rdiff4 ψ = 0 ↔ ψ ∈ Gb n) ∧ (rejProb (testGq n 3) ψ = 0 ↔ ψ ∈ Gb n)) := by
  obtain ⟨-, -, ⟨g, hg, hmax⟩⟩ := lemma_F_14 n ψ hψ
  have hg1 : ‖g‖ = 1 := hg.1
  have hd : distTo ψ (Gb n) = pdist ψ g := W3F12.distTo_eq_max ψ (Gb n) g hg hmax
  have hc3 : rejProb (testGq n 3) g = 0 :=
    ((eq_D_101 n 3 (by norm_num)).1.2.2.2.2 (by norm_num)) g hg
  have hc4 : rejProb (testGq n 4) g = 0 :=
    ((eq_D_101 n 4 (by norm_num)).1.2.2.2.2 (by norm_num)) g hg
  have hfix3 := W3F12.fix_of_rej0 (testGq n 3) g hg1 hc3
  have hfix4 := W3F12.fix_of_rej0 (testGq n 4) g hg1 hc4
  have hfixD : proj (testDiff4 n) (tpow 4 g) = tpow 4 g := by
    obtain ⟨-, hpos, -⟩ := lemma_F_11 n
    have h0 := hpos.re_inner_nonneg_left (tpow 4 g)
    set x := tpow 4 g with hx
    have h : 0 ≤ (inner ℂ (((4 / 9 : ℂ) • (1 - Pall n) - (4 / 9 : ℂ) • (1 - proj (testDiff4 n))) x)
        x).re := h0
    have hT : ((4 / 9 : ℂ) • (1 - Pall n) - (4 / 9 : ℂ) • (1 - proj (testDiff4 n))) x =
        -((4 / 9 : ℂ) • (x - proj (testDiff4 n) x)) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, Pall]
      rw [hfix4, sub_self, smul_zero, zero_sub]
    rw [hT, inner_neg_left, inner_smul_left, inner_sub_left] at h
    have h2 : inner ℂ (proj (testDiff4 n) x) x =
        inner ℂ (proj (testDiff4 n) x) (proj (testDiff4 n) x) := by
      rw [← inner_conj_symm, W3F12.inner_self_proj, inner_conj_symm]
    rw [h2] at h
    have hc : (starRingEnd ℂ) (4 / 9 : ℂ) = 4 / 9 := by rw [map_div₀, map_ofNat, map_ofNat]
    rw [hc] at h
    have h3 : (inner ℂ x x - inner ℂ (proj (testDiff4 n) x) (proj (testDiff4 n) x)).re =
        ‖x - proj (testDiff4 n) x‖ ^ 2 := by
      rw [Complex.sub_re, W3F12.re_inner_self', W3F12.re_inner_self', W3F12.pyth]
    have h4 : (-((4 / 9 : ℂ) * (inner ℂ x x - inner ℂ (proj (testDiff4 n) x)
        (proj (testDiff4 n) x)))).re = -(4 / 9) * ‖x - proj (testDiff4 n) x‖ ^ 2 := by
      rw [Complex.neg_re, ← h3]
      have : ((4 / 9 : ℂ) * (inner ℂ x x - inner ℂ (proj (testDiff4 n) x)
          (proj (testDiff4 n) x))).re = 4 / 9 * (inner ℂ x x - inner ℂ (proj (testDiff4 n) x)
          (proj (testDiff4 n) x)).re := by
        rw [show (4 / 9 : ℂ) = ((4 / 9 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
      rw [this]; ring
    rw [h4] at h
    have h5 : ‖x - proj (testDiff4 n) x‖ ^ 2 ≤ 0 := by linarith
    have h6 : ‖x - proj (testDiff4 n) x‖ = 0 := by
      have := sq_nonneg ‖x - proj (testDiff4 n) x‖
      have h7 : ‖x - proj (testDiff4 n) x‖ ^ 2 = 0 := le_antisymm h5 this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h7
    rw [norm_eq_zero, sub_eq_zero] at h6
    exact h6.symm
  have hR3 : rejProb (testGq n 3) ψ ≤ Uq 3 (distTo ψ (Gb n) ^ 2) := by
    rw [hd, W3F12.Uq_pdist 3 ψ g hg1 hψ]
    exact W3F12.rej_le _ g ψ hg1 hfix3
  have hRD : Rdiff4 ψ ≤ Uq 4 (distTo ψ (Gb n) ^ 2) := by
    rw [hd, W3F12.Uq_pdist 4 ψ g hg1 hψ]
    exact W3F12.rej_le _ g ψ hg1 hfixD
  have hB : ellB (distTo ψ (Gb n) ^ 2) ≤ Rdiff4 ψ :=
    (le_max_left _ _).trans (proposition_F_15.1 n ψ hψ)
  have hF11 : 4 / 9 * Rdiff4 ψ ≤ rejProb (testGq n 3) ψ := (lemma_F_11 n).2.2 ψ hψ
  have hin1 : ‖inner ℂ g ψ‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) g ψ
    rwa [hg1, hψ, one_mul] at this
  have hdsq : distTo ψ (Gb n) ^ 2 = 1 - ‖inner ℂ g ψ‖ ^ 2 := by
    rw [hd, W3F12.pdist_sq ψ g hg1 hψ]
  have hd0 : 0 ≤ distTo ψ (Gb n) ^ 2 := sq_nonneg _
  have hd1 : distTo ψ (Gb n) ^ 2 ≤ 1 := by rw [hdsq]; nlinarith [norm_nonneg (inner ℂ g ψ)]
  have hB32 := W3F12.ellB_lower _ hd0 hd1
  -- membership from zero distance
  have hmem : distTo ψ (Gb n) ^ 2 = 0 → ψ ∈ Gb n := by
    intro h0
    have h1 : ‖inner ℂ g ψ‖ = 1 := by
      have : ‖inner ℂ g ψ‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg (inner ℂ g ψ)]
    have hg0 : g ≠ 0 := by intro h; rw [h, norm_zero] at hg1; norm_num at hg1
    have hψ0 : ψ ≠ 0 := by intro h; rw [h, norm_zero] at hψ; norm_num at hψ
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) hg0 hψ0).1 (by rw [h1, hg1, hψ, one_mul])
    have hr1 : ‖r‖ = 1 := by
      have := congrArg norm hr
      rw [norm_smul, hg1, mul_one, hψ] at this
      exact this.symm
    rw [hr]
    exact W3F12.Gb_smul g hg r hr1
  have hzero : ψ ∈ Gb n → distTo ψ (Gb n) ^ 2 = 0 := by
    intro hψG
    have h1 : 1 ≤ ‖inner ℂ g ψ‖ := by
      have hpp : ‖inner ℂ ψ ψ‖ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
      have := hmax ψ hψG
      rw [hpp] at this
      exact this
    rw [hdsq]; nlinarith
  refine ⟨⟨hB, hRD⟩, ⟨by linarith, hF11, hR3⟩, ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
  · constructor
    · intro h0
      apply hmem
      linarith
    · intro hψG
      have h0 := hzero hψG
      rw [h0] at hRD hB
      have : Uq 4 0 = 0 := by simp [Uq]
      rw [this] at hRD
      have hB0 : 0 ≤ ellB 0 := by have := W3F12.ellB_lower 0 le_rfl (by norm_num); linarith
      linarith
  · constructor
    · intro h0
      apply hmem
      linarith
    · intro hψG
      have h0 := hzero hψG
      rw [h0] at hR3
      have : Uq 3 0 = 0 := by simp [Uq]
      rw [this] at hR3
      have : 0 ≤ Rdiff4 ψ := by linarith
      linarith
