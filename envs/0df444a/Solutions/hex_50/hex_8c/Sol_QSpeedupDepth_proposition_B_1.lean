-- Prove2me | solution 1 for QSpeedupDepth.proposition_B_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:03:35.362074+00:00
-- url     : https://prove2.me/submissions/56909459-769b-4905-ad52-c68934974d2b

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

open QSpeedupDepth

namespace HybridAux

variable {N t d : ℕ}

lemma oracle_apply {anc : ℕ} (x : Cube N) (v : QState N t anc) (b : QBasis N t anc) :
    (oracle x v) b = phase x b * v b := rfl

lemma norm_phase {anc : ℕ} (x : Cube N) (b : QBasis N t anc) : ‖phase x b‖ = 1 := by
  unfold phase
  rw [norm_prod]
  refine Finset.prod_eq_one (fun j _ => ?_)
  split_ifs <;> simp

lemma norm_oracle {anc : ℕ} (x : Cube N) (v : QState N t anc) : ‖oracle x v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [oracle_apply, norm_mul, norm_phase, one_mul]

lemma oracle_sub {anc : ℕ} (x : Cube N) (u v : QState N t anc) :
    oracle x (u - v) = oracle x u - oracle x v := by
  ext b
  simp only [oracle_apply, PiLp.sub_apply]
  ring

lemma norm_preAux (A : ParallelQueryAlg N t d) (x : Cube N) :
    ∀ (k : ℕ) (h : k < d), ‖A.preAux x k h‖ = 1
  | 0, h => by
    rw [ParallelQueryAlg.preAux, LinearIsometryEquiv.norm_map, A.init_norm]
  | k + 1, h => by
    rw [ParallelQueryAlg.preAux, LinearIsometryEquiv.norm_map, norm_oracle, norm_preAux A x k]

lemma norm_psi (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    ‖A.psi r x‖ = 1 := by
  unfold ParallelQueryAlg.psi
  rw [dif_pos ⟨hr1, hrd⟩]
  exact norm_preAux A x _ _

lemma norm_finalState (A : ParallelQueryAlg N t d) (x : Cube N) : ‖A.finalState x‖ = 1 := by
  unfold ParallelQueryAlg.finalState
  split_ifs with h
  · rw [norm_oracle, norm_psi A d x h le_rfl]
  · exact A.init_norm

/-- The pre-query state of round `k + 2` is `U_{k+2} O_x ψ^{(k+1)}(x)`. -/
lemma psi_succ (A : ParallelQueryAlg N t d) (k : ℕ) (x : Cube N) (hk : k + 2 ≤ d) :
    A.psi (k + 2) x = A.U ⟨k + 1, by omega⟩ (oracle x (A.psi (k + 1) x)) := by
  unfold ParallelQueryAlg.psi
  rw [dif_pos ⟨by omega, hk⟩, dif_pos ⟨by omega, by omega⟩]
  rfl

lemma psi_one (A : ParallelQueryAlg N t d) (x y : Cube N) : A.psi 1 x = A.psi 1 y := by
  unfold ParallelQueryAlg.psi
  by_cases h : 1 ≤ 1 ∧ 1 ≤ d
  · rw [dif_pos h, dif_pos h]
    rfl
  · rw [dif_neg h, dif_neg h]

/-- Basis states that do not query `∆(x, y)` get the same phase. -/
lemma phase_eq_of_not_hit {anc : ℕ} (x y : Cube N) (b : QBasis N t anc)
    (hb : ¬ (qset b ∩ delta x y).Nonempty) : phase x b = phase y b := by
  have hj : ∀ j, x (b.1 j).1 = y (b.1 j).1 := by
    intro j
    by_contra hne
    apply hb
    refine ⟨(b.1 j).1, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  unfold phase
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [hj j]

/-- `‖(O_x − O_y) v‖ ≤ 2 ‖Π_{∩∆(x,y)} v‖`. -/
lemma norm_oracle_sub_le {anc : ℕ} (x y : Cube N) (v : QState N t anc) :
    ‖oracle x v - oracle y v‖ ≤ 2 * ‖projHit (delta x y) v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2, ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun b _ => ?_)
  have hproj : (projHit (delta x y) v) b =
      if (qset b ∩ delta x y).Nonempty then v b else 0 := rfl
  have hsub : (oracle x v - oracle y v) b = (phase x b - phase y b) * v b := by
    rw [PiLp.sub_apply, oracle_apply, oracle_apply]; ring
  rw [hproj, hsub]
  by_cases hb : (qset b ∩ delta x y).Nonempty
  · rw [if_pos hb, norm_mul]
    have hph : ‖phase x b - phase y b‖ ≤ 2 := by
      calc ‖phase x b - phase y b‖ ≤ ‖phase x b‖ + ‖phase y b‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_phase, norm_phase]; norm_num
    have h0 := norm_nonneg (phase x b - phase y b)
    have h1 := norm_nonneg (v b)
    have : (‖phase x b - phase y b‖ * ‖v b‖) ^ 2 ≤ (2 * ‖v b‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h0 h1) (mul_le_mul_of_nonneg_right hph h1) 2
    nlinarith [this]
  · rw [if_neg hb, phase_eq_of_not_hit x y b hb, sub_self, zero_mul]
    simp

/-- One hybrid step. -/
lemma hybrid_step (A : ParallelQueryAlg N t d) (k : ℕ) (x y : Cube N) (hk : k + 2 ≤ d) :
    ‖A.psi (k + 2) x - A.psi (k + 2) y‖ ≤
        ‖A.psi (k + 1) x - A.psi (k + 1) y‖ + 2 * ‖projHit (delta x y) (A.psi (k + 1) x)‖ ∧
    ‖A.psi (k + 2) x - A.psi (k + 2) y‖ ≤
        ‖A.psi (k + 1) x - A.psi (k + 1) y‖ + 2 * ‖projHit (delta x y) (A.psi (k + 1) y)‖ := by
  rw [psi_succ A k x hk, psi_succ A k y hk, ← map_sub, LinearIsometryEquiv.norm_map]
  set u := A.psi (k + 1) x
  set v := A.psi (k + 1) y
  constructor
  · have : oracle x u - oracle y v = oracle y (u - v) + (oracle x u - oracle y u) := by
      rw [oracle_sub]; abel
    rw [this]
    calc ‖oracle y (u - v) + (oracle x u - oracle y u)‖
        ≤ ‖oracle y (u - v)‖ + ‖oracle x u - oracle y u‖ := norm_add_le _ _
      _ ≤ ‖u - v‖ + 2 * ‖projHit (delta x y) u‖ := by
          rw [norm_oracle]; linarith [norm_oracle_sub_le x y u]
  · have : oracle x u - oracle y v = oracle x (u - v) + (oracle x v - oracle y v) := by
      rw [oracle_sub]; abel
    rw [this]
    calc ‖oracle x (u - v) + (oracle x v - oracle y v)‖
        ≤ ‖oracle x (u - v)‖ + ‖oracle x v - oracle y v‖ := norm_add_le _ _
      _ ≤ ‖u - v‖ + 2 * ‖projHit (delta x y) v‖ := by
          rw [norm_oracle]; linarith [norm_oracle_sub_le x y v]

/-- A two-outcome measurement with operator `M` (a contraction) cannot separate unit vectors more
than their distance: `(√p − √q)² + (√(1−p) − √(1−q))² ≤ ‖u − v‖²`, `p = ‖Mu‖²`, `q = ‖Mv‖²`. -/
lemma measure_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : E →ₗ[ℂ] E) (hM : ∀ w, ‖M w‖ ≤ ‖w‖) (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (Real.sqrt (‖M u‖ ^ 2) - Real.sqrt (‖M v‖ ^ 2)) ^ 2 +
        (Real.sqrt (1 - ‖M u‖ ^ 2) - Real.sqrt (1 - ‖M v‖ ^ 2)) ^ 2 ≤ ‖u - v‖ ^ 2 := by
  set α := ‖M u‖ with hαdef
  set β := ‖M v‖ with hβdef
  have hα0 : 0 ≤ α := norm_nonneg _
  have hβ0 : 0 ≤ β := norm_nonneg _
  have hα1 : α ≤ 1 := hu ▸ hM u
  have hβ1 : β ≤ 1 := hv ▸ hM v
  have hA : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hB : 0 ≤ 1 - β ^ 2 := by nlinarith
  set α' := Real.sqrt (1 - α ^ 2) with hα'def
  set β' := Real.sqrt (1 - β ^ 2) with hβ'def
  have hα'sq : α' ^ 2 = 1 - α ^ 2 := Real.sq_sqrt hA
  have hβ'sq : β' ^ 2 = 1 - β ^ 2 := Real.sq_sqrt hB
  rw [Real.sqrt_sq hα0, Real.sqrt_sq hβ0]
  -- the positive semidefinite form `⟨w, w⟩ − ⟨Mw, Mw⟩` along `u + s v`
  set ρ := (inner ℂ u v).re - (inner ℂ (M u) (M v)).re with hρdef
  have hquad : ∀ s : ℝ, 0 ≤ (1 - β ^ 2) * (s * s) + (2 * ρ) * s + (1 - α ^ 2) := by
    intro s
    have h1 := hM (u + (s : ℂ) • v)
    have h2 : ‖M (u + (s : ℂ) • v)‖ ^ 2 ≤ ‖u + (s : ℂ) • v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [map_add, map_smul] at h2
    rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)] at h2
    rw [inner_smul_right, inner_smul_right, norm_smul, norm_smul] at h2
    simp only [RCLike.re_to_complex] at h2
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h2
    have hs : ‖(s : ℂ)‖ = |s| := by simp
    rw [hs, mul_pow, mul_pow, sq_abs, hu, hv, ← hαdef, ← hβdef] at h2
    rw [hρdef]
    nlinarith [h2]
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have hρsq : ρ ^ 2 ≤ (1 - α ^ 2) * (1 - β ^ 2) := by nlinarith [hdisc]
  have hρle : ρ ≤ α' * β' := by
    rw [hα'def, hβ'def, ← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hρsq
  have hMuv : (inner ℂ (M u) (M v)).re ≤ α * β := by
    have := re_inner_le_norm (𝕜 := ℂ) (M u) (M v)
    simpa only [RCLike.re_to_complex] using this
  have hre : (inner ℂ u v).re ≤ α * β + α' * β' := by
    have : (inner ℂ u v).re = ρ + (inner ℂ (M u) (M v)).re := by
      rw [hρdef]; ring
    linarith
  rw [norm_sub_sq (𝕜 := ℂ), hu, hv]
  simp only [RCLike.re_to_complex]
  nlinarith [hre, hα'sq, hβ'sq]

end HybridAux

open HybridAux in
/-- **Proposition B.1** (hybrid method, parallel queries; arXiv:2608.19158v1, p. 49). For a
`t`-parallel `d`-round algorithm and `x, y`: (i) `‖ψ^{(1)}(x) − ψ^{(1)}(y)‖ = 0`; (ii) for
`r ∈ {2, …, d}`, `‖ψ^{(r)}(x) − ψ^{(r)}(y)‖ ≤ ‖ψ^{(r−1)}(x) − ψ^{(r−1)}(y)‖ + 2‖Π_{∩∆(x,y)} ψ^{(r−1)}(x)‖`
and the same with `ψ^{(r−1)}(y)`; (iii) `‖Ψ(x) − Ψ(y)‖² ≥ (√f(x) − √f(y))² + (√(1−f(x)) − √(1−f(y)))²`. -/
theorem solution : ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d) (x y : Cube N),
    ‖A.psi 1 x - A.psi 1 y‖ = 0 ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ d →
      ‖A.psi r x - A.psi r y‖ ≤
          ‖A.psi (r - 1) x - A.psi (r - 1) y‖ + 2 * ‖projHit (delta x y) (A.psi (r - 1) x)‖ ∧
      ‖A.psi r x - A.psi r y‖ ≤
          ‖A.psi (r - 1) x - A.psi (r - 1) y‖ + 2 * ‖projHit (delta x y) (A.psi (r - 1) y)‖) ∧
    (Real.sqrt (A.acc x) - Real.sqrt (A.acc y)) ^ 2 +
        (Real.sqrt (1 - A.acc x) - Real.sqrt (1 - A.acc y)) ^ 2 ≤
      ‖A.finalState x - A.finalState y‖ ^ 2 := by
  intro N t d A x y
  refine ⟨?_, ?_, ?_⟩
  · rw [psi_one A x y, sub_self, norm_zero]
  · intro r hr2 hrd
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    have := hybrid_step A k x y hrd
    simpa only [show k + 2 - 1 = k + 1 by omega] using this
  · exact measure_le A.M0 A.M0_contr (A.finalState x) (A.finalState y)
      (norm_finalState A x) (norm_finalState A y)
