-- Prove2me | solution 1 for QSpeedupDepth.proposition_A_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:05:53.771381+00:00
-- url     : https://prove2.me/submissions/e3bdce68-b8b7-46be-8800-c1b33fd0505b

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

lemma delta_flip (x : Cube N) (i : Fin N) : delta x (QSpeedupDepth.flip i x) = {i} := by
  ext j
  unfold delta QSpeedupDepth.flip
  rw [Finset.mem_filter, Finset.mem_singleton]
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [h]

lemma projHit_single_sq (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (x : Cube N) :
    ‖projHit {i} (A.psi r x)‖ ^ 2 = A.w i r x := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun b _ => sq_nonneg _))]
  unfold ParallelQueryAlg.w
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hproj : (projHit {i} (A.psi r x)) b =
      if (qset b ∩ {i}).Nonempty then (A.psi r x) b else 0 := rfl
  have hiff : (qset b ∩ {i}).Nonempty ↔ i ∈ qset b := by
    constructor
    · rintro ⟨j, hj⟩
      rw [Finset.mem_inter, Finset.mem_singleton] at hj
      exact hj.2 ▸ hj.1
    · intro h; exact ⟨i, Finset.mem_inter.mpr ⟨h, Finset.mem_singleton_self i⟩⟩
  rw [hproj]
  by_cases h : i ∈ qset b
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; simp

lemma acc_le_one (A : ParallelQueryAlg N t d) (x : Cube N) : A.acc x ≤ 1 := by
  unfold ParallelQueryAlg.acc
  have h := A.M0_contr (A.finalState x)
  rw [norm_finalState] at h
  have h0 := norm_nonneg (A.M0 (A.finalState x))
  nlinarith

lemma acc_nonneg (A : ParallelQueryAlg N t d) (x : Cube N) : 0 ≤ A.acc x := by
  unfold ParallelQueryAlg.acc; positivity

/-- The pointwise influence bound `(f(x) − f(x^{⊕i}))² ≤ 16 d W_i(x)`. -/
lemma pointwise (A : ParallelQueryAlg N t d) (i : Fin N) (x : Cube N) :
    (A.acc x - A.acc (QSpeedupDepth.flip i x)) ^ 2 ≤ 16 * d * A.W i x := by
  set y := QSpeedupDepth.flip i x
  set fx := A.acc x
  set fy := A.acc y
  have hfx0 := acc_nonneg A x
  have hfy0 := acc_nonneg A y
  have hfx1 := acc_le_one A x
  have hfy1 := acc_le_one A y
  -- `(f(x) − f(y))² ≤ 4 (√f(x) − √f(y))²`
  have hsq : (fx - fy) ^ 2 ≤ 4 * (Real.sqrt fx - Real.sqrt fy) ^ 2 := by
    have ex : fx = Real.sqrt fx ^ 2 := (Real.sq_sqrt hfx0).symm
    have ey : fy = Real.sqrt fy ^ 2 := (Real.sq_sqrt hfy0).symm
    have hsx : Real.sqrt fx ≤ 1 := Real.sqrt_le_one.mpr hfx1
    have hsy : Real.sqrt fy ≤ 1 := Real.sqrt_le_one.mpr hfy1
    have hsx0 := Real.sqrt_nonneg fx
    have hsy0 := Real.sqrt_nonneg fy
    have hfac : fx - fy = (Real.sqrt fx - Real.sqrt fy) * (Real.sqrt fx + Real.sqrt fy) := by
      rw [ex, ey]; ring_nf
      rw [Real.sq_sqrt (sq_nonneg _), Real.sq_sqrt (sq_nonneg _)] <;> first | rfl | skip
      all_goals nlinarith [Real.sqrt_nonneg fx, Real.sqrt_nonneg fy]
    rw [hfac, mul_pow]
    have : (Real.sqrt fx + Real.sqrt fy) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (Real.sqrt fx - Real.sqrt fy)]
  -- `(√f(x) − √f(y))² ≤ ‖Ψ(x) − Ψ(y)‖²`
  have hmeas := measure_le A.M0 A.M0_contr (A.finalState x) (A.finalState y)
    (norm_finalState A x) (norm_finalState A y)
  have hmeas' : (Real.sqrt fx - Real.sqrt fy) ^ 2 ≤ ‖A.finalState x - A.finalState y‖ ^ 2 := by
    have := sq_nonneg (Real.sqrt (1 - ‖A.M0 (A.finalState x)‖ ^ 2) -
      Real.sqrt (1 - ‖A.M0 (A.finalState y)‖ ^ 2))
    have e1 : fx = ‖A.M0 (A.finalState x)‖ ^ 2 := rfl
    have e2 : fy = ‖A.M0 (A.finalState y)‖ ^ 2 := rfl
    rw [e1, e2]
    linarith
  -- the hybrid bound with `∆(x, y) = {i}`
  set h : ℕ → ℝ := fun r => ‖projHit (delta x y) (A.psi (r + 1) x)‖ with hhdef
  have hfin := final_diff_le A x y
  have hfin0 : 0 ≤ ‖A.finalState x - A.finalState y‖ := norm_nonneg _
  have hfin2 : ‖A.finalState x - A.finalState y‖ ^ 2 ≤
      (2 * ∑ r ∈ Finset.range d, h r) ^ 2 := pow_le_pow_left₀ hfin0 hfin 2
  have hcs : (∑ r ∈ Finset.range d, h r) ^ 2 ≤ d * ∑ r ∈ Finset.range d, h r ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range d) (f := h)
    simpa using this
  have hW : ∑ r ∈ Finset.range d, h r ^ 2 = A.W i x := by
    unfold ParallelQueryAlg.W
    have e : ∀ r, h r ^ 2 = A.w i (r + 1) x := by
      intro r
      simp only [hhdef]
      rw [show y = QSpeedupDepth.flip i x from rfl, delta_flip]
      exact projHit_single_sq A i (r + 1) x
    simp_rw [e]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_add' (fun r => A.w i r x) 0 d 1]
  calc (fx - fy) ^ 2 ≤ 4 * (Real.sqrt fx - Real.sqrt fy) ^ 2 := hsq
    _ ≤ 4 * ‖A.finalState x - A.finalState y‖ ^ 2 := by linarith
    _ ≤ 4 * (2 * ∑ r ∈ Finset.range d, h r) ^ 2 := by linarith
    _ = 16 * (∑ r ∈ Finset.range d, h r) ^ 2 := by ring
    _ ≤ 16 * (d * ∑ r ∈ Finset.range d, h r ^ 2) := by linarith
    _ = 16 * d * A.W i x := by rw [hW]; ring

end HybridAux

open HybridAux in
/-- **Proposition A.2** (arXiv:2608.19158v1, p. 48). For a `d`-round (`t`-parallel) algorithm and every
`i ∈ [N]`, `E_x[W_i(x)] ≥ c · Inf_i(f)/d` with `Inf_i(f) = E_x[(f(x) − f(x^{⊕i}))²]` (`c` absolute). -/
theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d) (i : Fin N),
    c * Inf A.acc i / d ≤ A.EW i := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  intro N t d A i
  have hW0 : ∀ x, 0 ≤ A.W i x := fun x =>
    Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))
  have hEW0 : 0 ≤ A.EW i := by
    unfold ParallelQueryAlg.EW EX
    exact div_nonneg (Finset.sum_nonneg (fun x _ => hW0 x)) (by positivity)
  have hInf : Inf A.acc i ≤ 16 * d * A.EW i := by
    unfold Inf ParallelQueryAlg.EW EX
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => pointwise A i x)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [hEW0]
  · have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_iff₀ hdpos]
    nlinarith [hInf]
