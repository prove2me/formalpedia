-- Prove2me | solution 1 for QSpeedupDepth.corollary_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:08:40.685494+00:00
-- url     : https://prove2.me/submissions/3ba9907f-83a3-46be-a8ea-6f7bc5c226bb

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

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


/-- Telescoping the hybrid steps: `‖ψ^{(k+1)}(x) − ψ^{(k+1)}(y)‖ ≤ 2 Σ_{r ≤ k} ‖Π_{∩∆} ψ^{(r)}(x)‖`. -/
lemma psi_diff_le (A : ParallelQueryAlg N t d) (x y : Cube N) :
    ∀ k : ℕ, k + 1 ≤ d → ‖A.psi (k + 1) x - A.psi (k + 1) y‖ ≤
      2 * ∑ r ∈ Finset.range k, ‖projHit (delta x y) (A.psi (r + 1) x)‖
  | 0, _ => by rw [psi_one A x y, sub_self, norm_zero]; simp
  | k + 1, hk => by
    have h1 := (hybrid_step A k x y hk).1
    have h2 := psi_diff_le A x y k (by omega)
    rw [Finset.sum_range_succ]
    linarith

/-- The final states differ by at most `2 Σ_{r ∈ [d]} ‖Π_{∩∆} ψ^{(r)}(x)‖`. -/
lemma final_diff_le (A : ParallelQueryAlg N t d) (x y : Cube N) :
    ‖A.finalState x - A.finalState y‖ ≤
      2 * ∑ r ∈ Finset.range d, ‖projHit (delta x y) (A.psi (r + 1) x)‖ := by
  unfold ParallelQueryAlg.finalState
  by_cases hd : 1 ≤ d
  · rw [if_pos hd, if_pos hd]
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    set u := A.psi (k + 1) x
    set v := A.psi (k + 1) y
    have hsplit : oracle x u - oracle y v = oracle y (u - v) + (oracle x u - oracle y u) := by
      rw [oracle_sub]; abel
    rw [hsplit, Finset.sum_range_succ]
    have h1 := norm_add_le (oracle y (u - v)) (oracle x u - oracle y u)
    have h2 := norm_oracle_sub_le x y u
    have h3 := psi_diff_le A x y k le_rfl
    rw [norm_oracle] at h1
    linarith
  · rw [if_neg hd, if_neg hd, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun r _ => norm_nonneg _))


/-- Keep the coordinates whose set of queried indices satisfies `P`. -/
noncomputable def projP {anc : ℕ} (P : Finset (Fin N) → Prop) [DecidablePred P]
    (v : QState N t anc) : QState N t anc :=
  WithLp.toLp 2 (fun b => if P (qset b) then v b else 0)

lemma projP_apply {anc : ℕ} (P : Finset (Fin N) → Prop) [DecidablePred P] (v : QState N t anc)
    (b : QBasis N t anc) : (projP P v) b = if P (qset b) then v b else 0 := rfl

lemma norm_projP_sq {anc : ℕ} (P : Finset (Fin N) → Prop) [DecidablePred P] (v : QState N t anc) :
    ‖projP P v‖ ^ 2 = ∑ b, if P (qset b) then ‖v b‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun b _ => sq_nonneg _))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [projP_apply]
  split_ifs <;> simp

lemma norm_projP_sub_le {anc : ℕ} (P : Finset (Fin N) → Prop) [DecidablePred P]
    (u v : QState N t anc) : ‖projP P u‖ - ‖projP P v‖ ≤ ‖u - v‖ := by
  have hsub : projP P u - projP P v = projP P (u - v) := by
    ext b; simp only [PiLp.sub_apply, projP_apply]; split_ifs <;> simp
  have h1 : ‖projP P u‖ - ‖projP P v‖ ≤ ‖projP P u - projP P v‖ := norm_sub_norm_le _ _
  have h2 : ‖projP P (u - v)‖ ≤ ‖u - v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [projP_apply]
    split_ifs
    · exact le_refl _
    · simp
  rw [hsub] at h1
  linarith

/-- `Pr_{S ∼ D_x^{(r)}}[P(S)] = ‖Π_P ψ^{(r)}(x)‖²`. -/
lemma prS_Dx_eq (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) (P : Finset (Fin N) → Prop)
    [DecidablePred P] : prS (A.Dx r x) P = ‖projP P (A.psi r x)‖ ^ 2 := by
  classical
  rw [norm_projP_sq]
  unfold prS ParallelQueryAlg.Dx ParallelQueryAlg.wSet
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  have hpush : ∀ S : Finset (Fin N), (if P S then ∑ a : QBasis N t A.anc,
      (if qset a = S then ‖(A.psi r x) a‖ ^ 2 else 0) else 0) =
      ∑ a : QBasis N t A.anc, (if P S then (if qset a = S then ‖(A.psi r x) a‖ ^ 2 else 0) else 0) := by
    intro S; split_ifs <;> simp
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single (qset b)]
  · by_cases h : P (qset b) <;> simp [h]
  · intro S _ hS
    have : ¬ qset b = S := fun h => hS h.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma projHit_eq_projP {anc : ℕ} (B : Finset (Fin N)) (v : QState N t anc) :
    projHit B v = projP (fun S => (S ∩ B).Nonempty) v := rfl

/-- `dist_D(x, y) = ‖Π_{∩∆} ψ‖²` for `D = D_x^{(r)}`. -/
lemma distD_eq (A : ParallelQueryAlg N t d) (r : ℕ) (x y : Cube N) :
    distD (A.Dx r x) x y = ‖projHit (delta x y) (A.psi r x)‖ ^ 2 := by
  classical
  unfold distD
  rw [prS_Dx_eq, projHit_eq_projP]

/-- Union bound: `‖Π_{∩B} ψ‖² ≤ Σ_{i ∈ B} w_i`. -/
lemma projHit_sq_le (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) (B : Finset (Fin N)) :
    ‖projHit B (A.psi r x)‖ ^ 2 ≤ ∑ i ∈ B, A.w i r x := by
  classical
  rw [projHit_eq_projP, norm_projP_sq]
  unfold ParallelQueryAlg.w
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun b _ => ?_)
  have hcard : ∑ i ∈ B, (if i ∈ qset b then ‖(A.psi r x) b‖ ^ 2 else 0) =
      ((qset b ∩ B).card : ℝ) * ‖(A.psi r x) b‖ ^ 2 := by
    have hfil : B.filter (fun i => i ∈ qset b) = qset b ∩ B := by
      ext i; simp [and_comm]
    rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  by_cases h : (qset b ∩ B).Nonempty
  · rw [if_pos h]
    have : (1 : ℝ) ≤ ((qset b ∩ B).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h
    nlinarith [sq_nonneg ‖(A.psi r x) b‖]
  · rw [if_neg h]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

lemma sum_range_shift (f : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range n, f (r + 1) = ∑ r ∈ Finset.Icc 1 n, f r := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_add' f 0 n 1]

end HybridAux

open HybridAux in
/-- **Corollary 5.6** (arXiv:2608.19158v1, p. 18). For a `t`-parallel `d`-round algorithm: (i) the
round-1 weights `w_i^{(1)}, w_S^{(1)}` do not depend on the input; (ii) for `x ≠ y`, if a test `φ` has
`Pr_{D_x^{(r)}}[φ] ≥ γ` and `Pr_{D_y^{(r)}}[φ] ≤ γ/2`, then `Σ_{r'<r} √dist_{D_x^{(r')}}(x, y) ≤
Σ_{r'<r} √dist_{w^{(r')}(x)}(x, y)` and `Σ_{r'<r} √dist_{D_x^{(r')}}(x, y) ≥ c √γ`; (iii) for `x ≠ y`,
`(√f(x) − √f(y))² ≤ (2 Σ_{r ∈ [d]} √dist_{D_x^{(r)}}(x, y))² ≤ (2 Σ_{r ∈ [d]} √dist_{w^{(r)}(x)}(x, y))²`. -/
theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d),
    ((∀ (i : Fin N) (x y : Cube N), A.w i 1 x = A.w i 1 y) ∧
      ∀ (S : Finset (Fin N)) (x y : Cube N), A.wSet S 1 x = A.wSet S 1 y) ∧
    (∀ x y : Cube N, x ≠ y → ∀ r : ℕ, 1 ≤ r → r ≤ d → ∀ (γ : ℝ) (φ : Finset (Fin N) → Prop),
      γ ≤ prS (A.Dx r x) φ → prS (A.Dx r y) φ ≤ γ / 2 →
        ∑ r' ∈ Finset.Icc 1 (r - 1), Real.sqrt (distD (A.Dx r' x) x y) ≤
          ∑ r' ∈ Finset.Icc 1 (r - 1), Real.sqrt (distW (A.wvec r' x) x y) ∧
        c * Real.sqrt γ ≤ ∑ r' ∈ Finset.Icc 1 (r - 1), Real.sqrt (distD (A.Dx r' x) x y)) ∧
    (∀ x y : Cube N, x ≠ y →
      (2 * ∑ r ∈ Finset.Icc 1 d, Real.sqrt (distD (A.Dx r x) x y)) ^ 2 ≤
          (2 * ∑ r ∈ Finset.Icc 1 d, Real.sqrt (distW (A.wvec r x) x y)) ^ 2 ∧
        (Real.sqrt (A.acc x) - Real.sqrt (A.acc y)) ^ 2 ≤
          (2 * ∑ r ∈ Finset.Icc 1 d, Real.sqrt (distD (A.Dx r x) x y)) ^ 2) := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro N t d A
  -- termwise comparison `√dist_D ≤ √dist_w`
  have hterm : ∀ (r : ℕ) (x y : Cube N),
      Real.sqrt (distD (A.Dx r x) x y) ≤ Real.sqrt (distW (A.wvec r x) x y) := by
    intro r x y
    apply Real.sqrt_le_sqrt
    rw [distD_eq]
    exact projHit_sq_le A r x (delta x y)
  -- `√dist_D = ‖Π_{∩∆} ψ‖`
  have hsqrtD : ∀ (r : ℕ) (x y : Cube N),
      Real.sqrt (distD (A.Dx r x) x y) = ‖projHit (delta x y) (A.psi r x)‖ := by
    intro r x y
    rw [distD_eq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i x y
    unfold ParallelQueryAlg.w
    rw [psi_one A x y]
  · intro S x y
    unfold ParallelQueryAlg.wSet
    rw [psi_one A x y]
  · intro x y _ r hr1 hrd γ φ hγx hγy
    classical
    refine ⟨Finset.sum_le_sum (fun r' _ => hterm r' x y), ?_⟩
    -- the hybrid bound up to round `r`
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hdiff := psi_diff_le A x y k hrd
    have hsum : ∑ r' ∈ Finset.range k, ‖projHit (delta x y) (A.psi (r' + 1) x)‖ =
        ∑ r' ∈ Finset.Icc 1 (k + 1 - 1), Real.sqrt (distD (A.Dx r' x) x y) := by
      rw [show k + 1 - 1 = k by omega, ← sum_range_shift]
      refine Finset.sum_congr rfl (fun r' _ => ?_)
      rw [hsqrtD]
    rw [hsum] at hdiff
    -- the test `φ` separates the two states
    have hx : prS (A.Dx (k + 1) x) φ = ‖projP φ (A.psi (k + 1) x)‖ ^ 2 := prS_Dx_eq A _ x φ
    have hy : prS (A.Dx (k + 1) y) φ = ‖projP φ (A.psi (k + 1) y)‖ ^ 2 := prS_Dx_eq A _ y φ
    have hsep := norm_projP_sub_le φ (A.psi (k + 1) x) (A.psi (k + 1) y)
    rcases lt_or_ge γ 0 with hγ | hγ
    · rw [Real.sqrt_eq_zero'.mpr hγ.le, mul_zero]
      exact Finset.sum_nonneg (fun r' _ => Real.sqrt_nonneg _)
    · have h1 : Real.sqrt γ ≤ ‖projP φ (A.psi (k + 1) x)‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (projP φ (A.psi (k + 1) x)))]
        exact Real.sqrt_le_sqrt (hx ▸ hγx)
      have h2 : ‖projP φ (A.psi (k + 1) y)‖ ≤ Real.sqrt (γ / 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (projP φ (A.psi (k + 1) y)))]
        exact Real.sqrt_le_sqrt (hy ▸ hγy)
      have h3 : Real.sqrt (γ / 2) ≤ 3 / 4 * Real.sqrt γ := by
        rw [Real.sqrt_div' γ (by norm_num : (0:ℝ) ≤ 2), div_le_iff₀ (by positivity)]
        have hs2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg γ]
      nlinarith [Real.sqrt_nonneg γ]
  · intro x y _
    have hDsum : ∑ r ∈ Finset.Icc 1 d, Real.sqrt (distD (A.Dx r x) x y) ≤
        ∑ r ∈ Finset.Icc 1 d, Real.sqrt (distW (A.wvec r x) x y) :=
      Finset.sum_le_sum (fun r _ => hterm r x y)
    have hD0 : 0 ≤ ∑ r ∈ Finset.Icc 1 d, Real.sqrt (distD (A.Dx r x) x y) :=
      Finset.sum_nonneg (fun r _ => Real.sqrt_nonneg _)
    refine ⟨pow_le_pow_left₀ (by linarith) (by linarith) 2, ?_⟩
    have hmeas := measure_le A.M0 A.M0_contr (A.finalState x) (A.finalState y)
      (norm_finalState A x) (norm_finalState A y)
    have hmeas' : (Real.sqrt (A.acc x) - Real.sqrt (A.acc y)) ^ 2 ≤
        ‖A.finalState x - A.finalState y‖ ^ 2 := by
      have := sq_nonneg (Real.sqrt (1 - ‖A.M0 (A.finalState x)‖ ^ 2) -
        Real.sqrt (1 - ‖A.M0 (A.finalState y)‖ ^ 2))
      have e1 : A.acc x = ‖A.M0 (A.finalState x)‖ ^ 2 := rfl
      have e2 : A.acc y = ‖A.M0 (A.finalState y)‖ ^ 2 := rfl
      rw [e1, e2]
      linarith
    have hfin := final_diff_le A x y
    have hsum : ∑ r ∈ Finset.range d, ‖projHit (delta x y) (A.psi (r + 1) x)‖ =
        ∑ r ∈ Finset.Icc 1 d, Real.sqrt (distD (A.Dx r x) x y) := by
      rw [← sum_range_shift]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hsqrtD]
    rw [hsum] at hfin
    have hfin2 := pow_le_pow_left₀ (norm_nonneg _) hfin 2
    linarith
