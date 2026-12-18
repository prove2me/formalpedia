-- Prove2me | solution 1 for TDHamSim.OptimalQuery.proposition_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:05:30.887204+00:00
-- url     : https://prove2.me/submissions/c7a918b7-2c71-4a01-882e-62c6a798ad32

import Definitions.hex_07.hex_03.Def_TDHamSim_OptimalQuery_Continuous

open scoped Matrix.Norms.L2Operator

set_option autoImplicit false

namespace P11Aux

open TDHamSim.QueryOptimal TDHamSim.OptimalQuery.Continuous MeasureTheory
open scoped Matrix

variable {n : ℕ}

/-- The `k`-th smooth piece of the sampled propagator. -/
noncomputable def piece (H : ℝ → Mat (Bits n)) (T : ℝ) (p k : ℕ) (y : ℝ) : Mat (Bits n) :=
  expStep (H (grid (2 ^ p) T k)) (y - grid (2 ^ p) T k) * sampledPrefix H T p k

lemma expStep_zero (K : Mat (Bits n)) : expStep K 0 = 1 := by
  simp [expStep]

lemma prefix_succ (H : ℝ → Mat (Bits n)) (T : ℝ) (p k : ℕ) :
    sampledPrefix H T p (k + 1) =
      expStep (H (grid (2 ^ p) T k)) (T / (2 ^ p : ℕ)) * sampledPrefix H T p k := by
  unfold sampledPrefix
  rw [List.range_succ, List.map_append, List.foldl_append]
  simp

lemma grid_succ_sub (T : ℝ) (p k : ℕ) :
    grid (2 ^ p) T (k + 1) - grid (2 ^ p) T k = T / (2 ^ p : ℕ) := by
  unfold grid; push_cast; ring

lemma Mpos (p : ℕ) : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity

/-- `k ≤ y M / T` iff `grid k ≤ y`. -/
lemma le_ratio_iff (T : ℝ) (hT : 0 < T) (p : ℕ) (k : ℕ) (y : ℝ) :
    grid (2 ^ p) T k ≤ y ↔ (k : ℝ) ≤ y * ((2 ^ p : ℕ) : ℝ) / T := by
  unfold grid
  have hM := Mpos p
  rw [div_le_iff₀ hM, le_div_iff₀ hT]

lemma ratio_le_iff (T : ℝ) (hT : 0 < T) (p : ℕ) (k : ℕ) (y : ℝ) :
    y ≤ grid (2 ^ p) T k ↔ y * ((2 ^ p : ℕ) : ℝ) / T ≤ (k : ℝ) := by
  unfold grid
  have hM := Mpos p
  rw [le_div_iff₀ hM, div_le_iff₀ hT]

lemma ratio_lt_iff (T : ℝ) (hT : 0 < T) (p : ℕ) (k : ℕ) (y : ℝ) :
    y < grid (2 ^ p) T k ↔ y * ((2 ^ p : ℕ) : ℝ) / T < (k : ℝ) := by
  unfold grid
  have hM := Mpos p
  rw [lt_div_iff₀ hM, div_lt_iff₀ hT]

lemma idx_val (p : ℕ) (T t : ℝ) :
    (sampleIndex p T t : ℕ) = min ⌊t * ((2 ^ p : ℕ) : ℝ) / T⌋₊ (2 ^ p - 1) := rfl

lemma one_le_M (p : ℕ) : 1 ≤ 2 ^ p := Nat.one_le_two_pow

lemma sampledProp_eq (H : ℝ → Mat (Bits n)) (T : ℝ) (p : ℕ) (y : ℝ) :
    sampledProp H T p y = piece H T p (sampleIndex p T y) y := rfl

/-- On the closed `k`-th interval the sampled propagator is the `k`-th piece. -/
lemma sampledProp_piece (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T) (p k : ℕ)
    (hk : k < 2 ^ p) (y : ℝ) (h1 : grid (2 ^ p) T k ≤ y) (h2 : y ≤ grid (2 ^ p) T (k + 1)) :
    sampledProp H T p y = piece H T p k y := by
  rw [sampledProp_eq]
  have r1 := (le_ratio_iff T hT p k y).mp h1
  have r2 := (ratio_le_iff T hT p (k + 1) y).mp h2
  rw [Nat.cast_succ] at r2
  have hr0 : 0 ≤ y * ((2 ^ p : ℕ) : ℝ) / T := le_trans (Nat.cast_nonneg k) r1
  rcases lt_or_eq_of_le h2 with h2' | h2'
  · have r3 := (ratio_lt_iff T hT p (k + 1) y).mp h2'
    rw [Nat.cast_succ] at r3
    have hfl : ⌊y * ((2 ^ p : ℕ) : ℝ) / T⌋₊ = k := by
      rw [Nat.floor_eq_iff hr0]; exact ⟨r1, r3⟩
    have : (sampleIndex p T y : ℕ) = k := by
      rw [idx_val, hfl]; omega
    rw [this]
  · have hfl : ⌊y * ((2 ^ p : ℕ) : ℝ) / T⌋₊ = k + 1 := by
      rw [Nat.floor_eq_iff hr0]
      have : y * ((2 ^ p : ℕ) : ℝ) / T = (k : ℝ) + 1 := by
        rw [h2']; unfold grid; push_cast
        field_simp
      rw [this, Nat.cast_succ]; constructor <;> linarith
    by_cases hkM : k + 1 ≤ 2 ^ p - 1
    · have : (sampleIndex p T y : ℕ) = k + 1 := by
        rw [idx_val, hfl]; omega
      rw [this]
      unfold piece
      rw [h2', sub_self, expStep_zero, one_mul, prefix_succ, grid_succ_sub]
    · have : (sampleIndex p T y : ℕ) = k := by
        rw [idx_val, hfl]; omega
      rw [this]

/-- The sampling index lies in the right interval. -/
lemma idx_bounds (T : ℝ) (hT : 0 < T) (p : ℕ) (y : ℝ) (hy0 : 0 ≤ y) (hyT : y ≤ T) :
    grid (2 ^ p) T (sampleIndex p T y) ≤ y ∧ y ≤ grid (2 ^ p) T ((sampleIndex p T y : ℕ) + 1) := by
  have hM := Mpos p
  have hr0 : 0 ≤ y * ((2 ^ p : ℕ) : ℝ) / T := by positivity
  have hrM : y * ((2 ^ p : ℕ) : ℝ) / T ≤ ((2 ^ p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hT]; nlinarith
  constructor
  · rw [le_ratio_iff T hT]
    rw [idx_val]
    have := Nat.floor_le hr0
    calc ((min ⌊y * ((2 ^ p : ℕ) : ℝ) / T⌋₊ (2 ^ p - 1) : ℕ) : ℝ)
        ≤ (⌊y * ((2 ^ p : ℕ) : ℝ) / T⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
      _ ≤ _ := this
  · rw [ratio_le_iff T hT, idx_val]
    by_cases hc : ⌊y * ((2 ^ p : ℕ) : ℝ) / T⌋₊ ≤ 2 ^ p - 1
    · rw [min_eq_left hc, Nat.cast_succ]
      exact (Nat.lt_floor_add_one _).le
    · push Not at hc
      rw [min_eq_right hc.le, Nat.sub_add_cancel (one_le_M p)]
      exact hrM

/-- For `y ∈ [0, T)`, the sampling interval is half open on the right. -/
lemma idx_lt (T : ℝ) (hT : 0 < T) (p : ℕ) (y : ℝ) (hy0 : 0 ≤ y) (hyT : y < T) :
    y < grid (2 ^ p) T ((sampleIndex p T y : ℕ) + 1) := by
  have hM := Mpos p
  have hr0 : 0 ≤ y * ((2 ^ p : ℕ) : ℝ) / T := by positivity
  have hrM : y * ((2 ^ p : ℕ) : ℝ) / T < ((2 ^ p : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hT]; nlinarith
  have hc : ⌊y * ((2 ^ p : ℕ) : ℝ) / T⌋₊ ≤ 2 ^ p - 1 := by
    have := Nat.floor_lt hr0 |>.mpr (show y * ((2 ^ p : ℕ) : ℝ) / T < ((2 ^ p : ℕ) : ℝ) from hrM)
    omega
  rw [ratio_lt_iff T hT, idx_val, min_eq_left hc, Nat.cast_succ]
  exact Nat.lt_floor_add_one _


lemma expStep_eq (K : Mat (Bits n)) (τ : ℝ) :
    expStep K τ = NormedSpace.exp (τ • ((-Complex.I) • K)) := by
  unfold expStep
  congr 1
  ext i j
  simp [Matrix.smul_apply]
  ring

lemma piece_hasDerivAt (H : ℝ → Mat (Bits n)) (T : ℝ) (p k : ℕ) (y : ℝ) :
    HasDerivAt (piece H T p k)
      (((-Complex.I) • H (grid (2 ^ p) T k)) * piece H T p k y) y := by
  set A : Mat (Bits n) := (-Complex.I) • H (grid (2 ^ p) T k) with hA
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (y - grid (2 ^ p) T k)
  have h2 := (h1.comp_sub_const y (grid (2 ^ p) T k)).mul_const (sampledPrefix H T p k)
  have hfun : piece H T p k = fun y => NormedSpace.exp ((y - grid (2 ^ p) T k) • A) *
      sampledPrefix H T p k := by
    funext z; unfold piece; rw [expStep_eq]
  rw [hfun]
  refine h2.congr_deriv ?_
  simp only [mul_assoc]

lemma piece_continuous (H : ℝ → Mat (Bits n)) (T : ℝ) (p k : ℕ) :
    Continuous (piece H T p k) :=
  continuous_iff_continuousAt.mpr fun y => (piece_hasDerivAt H T p k y).continuousAt

lemma sampledProp_continuousOn (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T) (p : ℕ) :
    ContinuousOn (sampledProp H T p) (Set.Icc 0 T) := by
  have hcov : Set.Icc 0 T ⊆ ⋃ k : Fin (2 ^ p),
      Set.Icc (grid (2 ^ p) T k) (grid (2 ^ p) T ((k : ℕ) + 1)) := by
    intro y hy
    rw [Set.mem_iUnion]
    exact ⟨sampleIndex p T y, idx_bounds T hT p y hy.1 hy.2⟩
  refine ContinuousOn.mono ?_ hcov
  refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun _ => isClosed_Icc) ?_
  intro k
  refine (piece_continuous H T p k).continuousOn.congr ?_
  intro y hy
  exact sampledProp_piece H T hT p k k.2 y hy.1 hy.2

lemma sampledProp_hasDerivWithinAt (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T) (p : ℕ)
    (y : ℝ) (hy0 : 0 ≤ y) (hyT : y < T) :
    HasDerivWithinAt (sampledProp H T p)
      (((-Complex.I) • H (grid (2 ^ p) T (sampleIndex p T y))) * sampledProp H T p y)
      (Set.Ioi y) y := by
  set k : ℕ := (sampleIndex p T y : ℕ) with hk
  have hb := idx_bounds T hT p y hy0 hyT.le
  have hl := idx_lt T hT p y hy0 hyT
  have hkM : k < 2 ^ p := (sampleIndex p T y).2
  have hd := (piece_hasDerivAt H T p k y).hasDerivWithinAt (s := Set.Ioi y)
  have heq : sampledProp H T p y = piece H T p k y :=
    sampledProp_piece H T hT p k hkM y hb.1 hb.2
  rw [heq]
  refine hd.congr_of_eventuallyEq ?_ heq
  have hmem : Set.Ioo y (grid (2 ^ p) T (k + 1)) ∈ nhdsWithin y (Set.Ioi y) :=
    Ioo_mem_nhdsGT hl
  filter_upwards [hmem] with z hz
  exact sampledProp_piece H T hT p k hkM z (le_trans hb.1 hz.1.le) hz.2.le

/-- `e^{-iτK}` is unitary for Hermitian `K`. -/
lemma expStep_unitary (K : Mat (Bits n)) (hK : K.IsHermitian) (τ : ℝ) :
    expStep K τ ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [expStep_eq]
  set X : Mat (Bits n) := τ • ((-Complex.I) • K) with hX
  have hXs : Xᴴ = -X := by
    rw [hX, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hK.eq]
    ext i j
    simp [Matrix.smul_apply]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hXs,
    ← Matrix.exp_add_of_commute X (-X) (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    NormedSpace.exp_zero]

lemma grid_mem (T : ℝ) (hT : 0 < T) (p j : ℕ) (hj : j ≤ 2 ^ p) :
    grid (2 ^ p) T j ∈ Set.Icc 0 T := by
  unfold grid
  have hM := Mpos p
  constructor
  · positivity
  · rw [div_le_iff₀ hM]
    have : (j : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hj
    nlinarith

lemma prefix_unitary (H : ℝ → Mat (Bits n)) (T : ℝ) (p : ℕ)
    (hH : ∀ j, j < 2 ^ p → (H (grid (2 ^ p) T j)).IsHermitian) :
    ∀ k, k ≤ 2 ^ p → sampledPrefix H T p k ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  intro k
  induction k with
  | zero => intro _; simp [sampledPrefix]
  | succ k ih =>
    intro hk
    rw [prefix_succ]
    exact Submonoid.mul_mem _ (expStep_unitary _ (hH k (by omega)) _) (ih (by omega))

lemma sampledProp_unitary (H : ℝ → Mat (Bits n)) (T : ℝ) (p : ℕ)
    (hH : ∀ j, j < 2 ^ p → (H (grid (2 ^ p) T j)).IsHermitian) (y : ℝ) :
    sampledProp H T p y ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [sampledProp_eq]
  have hk := (sampleIndex p T y).2
  exact Submonoid.mul_mem _ (expStep_unitary _ (hH _ hk) _)
    (prefix_unitary H T p hH _ hk.le)

lemma sampledProp_zero (H : ℝ → Mat (Bits n)) (T : ℝ) (p : ℕ) :
    sampledProp H T p 0 = 1 := by
  have h0 : (sampleIndex p T 0 : ℕ) = 0 := by rw [idx_val]; simp
  rw [sampledProp_eq]
  unfold piece
  rw [h0]
  simp [grid, sampledPrefix, expStep_zero]


/-! ### Vectors -/

section Vec

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma act_add (M₁ M₂ : Matrix ι κ ℂ) (v : Ket κ) : act (M₁ + M₂) v = act M₁ v + act M₂ v := by
  unfold act; rw [Matrix.add_mulVec]; try rfl

lemma act_smul (c : ℂ) (M : Matrix ι κ ℂ) (v : Ket κ) : act (c • M) v = c • act M v := by
  unfold act; rw [Matrix.smul_mulVec]; try rfl

lemma act_one (v : Ket ι) : act (1 : Matrix ι ι ℂ) v = v := by
  unfold act; rw [Matrix.one_mulVec]; try rfl

lemma act_mul {μ : Type} [Fintype μ] (M : Matrix ι κ ℂ) (N : Matrix κ μ ℂ) (v : Ket μ) :
    act (M * N) v = act M (act N v) := by
  unfold act; rw [← Matrix.mulVec_mulVec]; try rfl

lemma act_vadd (M : Matrix ι κ ℂ) (v w : Ket κ) : act M (v + w) = act M v + act M w := by
  unfold act; rw [WithLp.ofLp_add, Matrix.mulVec_add]; try rfl

lemma act_vsmul (M : Matrix ι κ ℂ) (c : ℂ) (v : Ket κ) : act M (c • v) = c • act M v := by
  unfold act; rw [WithLp.ofLp_smul, Matrix.mulVec_smul]; try rfl

lemma act_vsub (M : Matrix ι κ ℂ) (v w : Ket κ) : act M (v - w) = act M v - act M w := by
  unfold act; rw [WithLp.ofLp_sub, Matrix.mulVec_sub]; try rfl

lemma act_vrsmul (M : Matrix ι κ ℂ) (c : ℝ) (v : Ket κ) : act M (c • v) = c • act M v := by
  rw [← Complex.coe_smul, act_vsmul, Complex.coe_smul]

lemma norm_act_le (M : Matrix ι κ ℂ) (v : Ket κ) : ‖act M v‖ ≤ ‖M‖ * ‖v‖ :=
  Matrix.l2_opNorm_mulVec M v

lemma act_continuous (M : Matrix ι κ ℂ) : Continuous (act M) := by
  unfold act
  exact (PiLp.continuous_toLp 2 _).comp ((continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _)))

lemma inner_act (A : Matrix ι κ ℂ) (x : Ket ι) (y : Ket κ) :
    inner ℂ x (act A y) = inner ℂ (act Aᴴ x) y := by
  unfold act
  obtain ⟨x', rfl⟩ : ∃ x' : ι → ℂ, x = WithLp.toLp 2 x' := ⟨x.ofLp, rfl⟩
  obtain ⟨y', rfl⟩ : ∃ y' : κ → ℂ, y = WithLp.toLp 2 y' := ⟨y.ofLp, rfl⟩
  simp only [EuclideanSpace.inner_toLp_toLp]
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_comm,
    Matrix.dotProduct_mulVec, dotProduct_comm]

lemma inner_act_act (A : Matrix ι κ ℂ) (hA : Aᴴ * A = 1) (x y : Ket κ) :
    inner ℂ (act A x) (act A y) = inner ℂ x y := by
  rw [inner_act, ← act_mul, hA, act_one]

end Vec

/-- The sampled propagator applied to a vector. -/
noncomputable def vψ (H : ℝ → Mat (Bits n)) (T : ℝ) (p : ℕ) (ψ : Ket (Bits n)) (s : ℝ) :
    Ket (Bits n) := act (sampledProp H T p s) ψ

/-- The sampled Hamiltonian `H_M(s)`. -/
noncomputable def Hm (H : ℝ → Mat (Bits n)) (T : ℝ) (p : ℕ) (s : ℝ) : Mat (Bits n) :=
  H (grid (2 ^ p) T (sampleIndex p T s))

/-- Evaluation at a vector as a real continuous linear map. -/
noncomputable def evalL (ψ : Ket (Bits n)) : Mat (Bits n) →L[ℝ] Ket (Bits n) :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := fun M => act M ψ
       map_add' := fun M₁ M₂ => act_add M₁ M₂ ψ
       map_smul' := fun c M => act_smul c M ψ } : Mat (Bits n) →ₗ[ℂ] Ket (Bits n))).restrictScalars ℝ

lemma evalL_apply (ψ : Ket (Bits n)) (M : Mat (Bits n)) : evalL ψ M = act M ψ := rfl

lemma vψ_continuousOn (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T) (p : ℕ) (ψ : Ket (Bits n)) :
    ContinuousOn (vψ H T p ψ) (Set.Icc 0 T) :=
  (evalL ψ).continuous.comp_continuousOn (sampledProp_continuousOn H T hT p)

lemma vψ_hasDerivWithinAt (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T) (p : ℕ)
    (ψ : Ket (Bits n)) (y : ℝ) (hy0 : 0 ≤ y) (hyT : y < T) :
    HasDerivWithinAt (vψ H T p ψ) (act ((-Complex.I) • Hm H T p y) (vψ H T p ψ y))
      (Set.Ioi y) y := by
  have h := (evalL ψ).hasFDerivAt.comp_hasDerivWithinAt y
    (sampledProp_hasDerivWithinAt H T hT p y hy0 hyT)
  have e : evalL ψ (((-Complex.I) • H (grid (2 ^ p) T (sampleIndex p T y))) * sampledProp H T p y)
      = act ((-Complex.I) • Hm H T p y) (vψ H T p ψ y) := by
    rw [evalL_apply, act_mul]; rfl
  rw [e] at h
  exact h

lemma vψ_zero (H : ℝ → Mat (Bits n)) (T : ℝ) (p : ℕ) (ψ : Ket (Bits n)) :
    vψ H T p ψ 0 = ψ := by
  unfold vψ; rw [sampledProp_zero, act_one]


/-! ### Measurability -/

lemma idx_measurable (p : ℕ) (T : ℝ) : Measurable (sampleIndex p T) := by
  have hnat : Measurable fun t : ℝ => min ⌊t * ((2 ^ p : ℕ) : ℝ) / T⌋₊ (2 ^ p - 1) :=
    (measurable_from_nat (f := fun j : ℕ => min j (2 ^ p - 1))).comp
      ((measurable_id.mul_const _).div_const _).nat_floor
  refine measurable_to_countable' fun k => ?_
  have : sampleIndex p T ⁻¹' {k} =
      (fun t : ℝ => min ⌊t * ((2 ^ p : ℕ) : ℝ) / T⌋₊ (2 ^ p - 1)) ⁻¹' {(k : ℕ)} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rfl
  rw [this]
  exact hnat (measurableSet_singleton _)

lemma aesm_act_idx {μ : Measure ℝ} (p : ℕ) (T : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Fin (2 ^ p) → Matrix ι κ ℂ) (u : ℝ → Ket κ)
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun s => act (A (sampleIndex p T s)) (u s)) μ := by
  have heq : (fun s => act (A (sampleIndex p T s)) (u s)) = fun s => ∑ k : Fin (2 ^ p),
      Set.indicator (sampleIndex p T ⁻¹' {k}) (fun s => act (A k) (u s)) s := by
    funext s
    rw [Finset.sum_eq_single (sampleIndex p T s)]
    · rw [Set.indicator_of_mem (by simp)]
    · intro k _ hk
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact fun h => hk h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
  exact ((act_continuous (A k)).comp_aestronglyMeasurable hu).indicator
    ((idx_measurable p T) (measurableSet_singleton k))

lemma intervalIntegrable_of_bound {E : Type} [NormedAddCommGroup E] (f : ℝ → E) (a b : ℝ)
    (hab : a ≤ b) (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc a b))) (C : ℝ)
    (hC : ∀ s ∈ Set.Icc a b, ‖f s‖ ≤ C) : IntervalIntegrable f volume a b := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hm : MemLp f 1 (volume.restrict (Set.Icc a b)) :=
    MemLp.of_bound hf C (ae_restrict_of_forall_mem measurableSet_Icc hC)
  have hI : IntegrableOn f (Set.Icc a b) := memLp_one_iff_integrable.mp hm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hI.mono_set Set.Ioc_subset_Icc_self

/-- The FTC for the sampled evolution. -/
lemma ftc (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T) (p : ℕ) (ψ : Ket (Bits n)) (α : ℝ)
    (hα : 0 ≤ α) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(α * (t - s))) •
        act ((α : ℂ) • 1 + (-Complex.I) • Hm H T p s) (vψ H T p ψ s) =
      vψ H T p ψ t - Real.exp (-(α * t)) • ψ := by
  set v := vψ H T p ψ with hv
  set c : ℝ → ℝ := fun s => Real.exp (-(α * (t - s))) with hc
  set f : ℝ → Ket (Bits n) := fun s => c s • v s with hf
  have hvc : ContinuousOn v (Set.Icc 0 t) :=
    (vψ_continuousOn H T hT p ψ).mono (Set.Icc_subset_Icc le_rfl htT)
  have hcc : Continuous c := by
    simp only [hc]; fun_prop
  have hcont : ContinuousOn f (Set.Icc 0 t) := hcc.continuousOn.smul hvc
  have hderiv : ∀ x ∈ Set.Ioo 0 t, HasDerivWithinAt f
      (Real.exp (-(α * (t - x))) • act ((α : ℂ) • 1 + (-Complex.I) • Hm H T p x) (v x))
      (Set.Ioi x) x := by
    intro x hx
    have hcd : HasDerivAt c (Real.exp (-(α * (t - x))) * α) x := by
      have h1 : HasDerivAt (fun s : ℝ => -(α * (t - s))) α x := by
        have := (((hasDerivAt_id x).const_sub t).const_mul α).fun_neg
        refine this.congr_deriv ?_
        ring
      exact h1.exp
    have hvd := vψ_hasDerivWithinAt H T hT p ψ x hx.1.le (lt_of_lt_of_le hx.2 htT)
    have h := hcd.hasDerivWithinAt.smul hvd
    refine h.congr_deriv ?_
    show c x • act ((-Complex.I) • Hm H T p x) (v x) + (Real.exp (-(α * (t - x))) * α) • v x =
      c x • act ((α : ℂ) • 1 + (-Complex.I) • Hm H T p x) (v x)
    rw [act_add, act_smul (α : ℂ) 1, act_one, smul_add, mul_smul, Complex.coe_smul]
    abel
  set Am : Fin (2 ^ p) → Mat (Bits n) := fun k =>
    (α : ℂ) • 1 + (-Complex.I) • H (grid (2 ^ p) T k) with hAmdef
  have hint : IntervalIntegrable (fun x => (Real.exp (-(α * (t - x))) •
      act ((α : ℂ) • 1 + (-Complex.I) • Hm H T p x) (v x) : Ket (Bits n))) volume 0 t := by
    obtain ⟨Cv, hCv⟩ : ∃ C, ∀ x ∈ Set.Icc (0:ℝ) t, ‖v x‖ ≤ C :=
      isCompact_Icc.exists_bound_of_continuousOn hvc
    refine intervalIntegrable_of_bound _ 0 t ht0 ?_ ((∑ k, ‖Am k‖) * Cv) ?_
    · have hva : AEStronglyMeasurable v (volume.restrict (Set.Icc 0 t)) :=
        hvc.aestronglyMeasurable measurableSet_Icc
      exact hcc.aestronglyMeasurable.smul (aesm_act_idx p T Am v hva)
    · intro x hx
      have hcx : ‖c x‖ ≤ 1 := by
        simp only [hc, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [Real.exp_le_one_iff]
        have : 0 ≤ t - x := by linarith [hx.2]
        nlinarith
      have hA : ‖Am (sampleIndex p T x)‖ ≤ ∑ k, ‖Am k‖ :=
        Finset.single_le_sum (fun k _ => norm_nonneg (Am k)) (Finset.mem_univ _)
      calc ‖Real.exp (-(α * (t - x))) • act ((α : ℂ) • 1 + (-Complex.I) • Hm H T p x) (v x)‖
          = ‖c x‖ * ‖act (Am (sampleIndex p T x)) (v x)‖ := by rw [norm_smul]; rfl
        _ ≤ 1 * (‖Am (sampleIndex p T x)‖ * ‖v x‖) := by
            apply mul_le_mul hcx (norm_act_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * ((∑ k, ‖Am k‖) * Cv) := by
            apply mul_le_mul_of_nonneg_left _ zero_le_one
            exact mul_le_mul hA (hCv x hx) (norm_nonneg _)
              (Finset.sum_nonneg fun k _ => norm_nonneg _)
        _ = (∑ k, ‖Am k‖) * Cv := one_mul _
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0 hcont hderiv hint
  rw [key]
  simp only [hf, hc, sub_self, mul_zero, neg_zero, Real.exp_zero, one_smul, sub_zero, hv,
    vψ_zero]


/-! ### Algebra of the oracle blocks -/

section Oracle

variable {a : ℕ}

lemma iota_isometry : (iota a n)ᴴ * iota a n = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, iota, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single ((fun _ => false), x)]
    · simp
    · intro z _ hz
      have : ¬ (z.1 = (fun _ => false) ∧ z.2 = x) := by
        intro h; apply hz; exact Prod.ext h.1 h.2
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : z.1 = (fun _ => false) ∧ z.2 = x
    · have : ¬ (z.1 = (fun _ => false) ∧ z.2 = y) := by
        intro h2; exact hxy (h1.2.symm.trans h2.2)
      rw [if_neg this]; simp
    · rw [if_neg h1]; simp

lemma ancProj_iota : ancProj a n * iota a n = iota a n := by
  unfold ancProj
  rw [Matrix.mul_assoc, iota_isometry, Matrix.mul_one]

lemma block_eq {p : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ) (O : Fin (2 ^ p) → Mat (Bits a × Bits n))
    (hO : IsHAMT H α T O) (k : Fin (2 ^ p)) :
    (iota a n)ᴴ * O k * iota a n = (α : ℂ)⁻¹ • H (grid (2 ^ p) T k) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, iota, Matrix.smul_apply, smul_eq_mul]
  rw [← (hO k).2.2 x y]
  rw [Finset.sum_eq_single ((fun _ => false), y)]
  · rw [Finset.sum_eq_single ((fun _ => false), x)]
    · simp
    · intro z _ hz
      have : ¬ (z.1 = (fun _ => false) ∧ z.2 = x) := by
        intro h; apply hz; exact Prod.ext h.1 h.2
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    have : ¬ (z.1 = (fun _ => false) ∧ z.2 = y) := by
      intro h; apply hz; exact Prod.ext h.1 h.2
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma oracle_sq {p : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ) (O : Fin (2 ^ p) → Mat (Bits a × Bits n))
    (hO : IsHAMT H α T O) (k : Fin (2 ^ p)) : O k * O k = 1 := by
  have h1 := (hO k).2.1.1
  rw [(hO k).1.eq] at h1
  exact h1

end Oracle


/-! ### The explicit representatives -/

section Reps

variable {a : ℕ}

noncomputable def phi0 (p : ℕ) (H : ℝ → Mat (Bits n)) (α T : ℝ) (ψ : Ket (Bits n)) (t : ℝ) :
    Ket (Bits a × Bits n) :=
  ((Real.sqrt α : ℝ) : ℂ) • act (iota a n) (vψ H T p ψ t)

noncomputable def gam0 {p : ℕ} (H : ℝ → Mat (Bits n)) (O : Fin (2 ^ p) → Mat (Bits a × Bits n))
    (α T : ℝ) (ψ : Ket (Bits n)) (t : ℝ) : Ket (Bits a × Bits n) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (phi0 p H α T ψ t + Complex.I • act (oracleAt T O t) (phi0 p H α T ψ t))

noncomputable def om0 {p : ℕ} (H : ℝ → Mat (Bits n)) (O : Fin (2 ^ p) → Mat (Bits a × Bits n))
    (α T : ℝ) (ψ : Ket (Bits n)) (t : ℝ) : Ket (Bits a × Bits n) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (act (oracleAt T O t) (phi0 p H α T ψ t) + Complex.I • phi0 p H α T ψ t)

noncomputable def wv (p : ℕ) (H : ℝ → Mat (Bits n)) (α T : ℝ) (ψ : Ket (Bits n)) (t : ℝ) :
    Ket (Bits n) :=
  act ((α : ℂ)⁻¹ • Hm H T p t + Complex.I • 1) (vψ H T p ψ t)

noncomputable def kap0 (p : ℕ) (H : ℝ → Mat (Bits n)) (α T : ℝ) (ψ : Ket (Bits n)) (t : ℝ) :
    Ket (Bits a × Bits n) :=
  ((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ) • ((Complex.I / α) •
    act (iota a n) (vψ H T p ψ t - ((Real.exp (-(α * t)) : ℝ) : ℂ) • ψ))

variable {p : ℕ} {H : ℝ → Mat (Bits n)} {O : Fin (2 ^ p) → Mat (Bits a × Bits n)} {α T : ℝ}
  (ψ : Ket (Bits n))

lemma act_oracle_gam0 (hO : IsHAMT H α T O) (t : ℝ) :
    act (oracleAt T O t) (gam0 H O α T ψ t) = om0 H O α T ψ t := by
  unfold gam0 om0
  rw [act_vsmul, act_vadd, act_vsmul, ← act_mul, oracleAt, oracle_sq H α T O hO, act_one,
    add_comm]

lemma iotaH_om0 (hα : α ≠ 0) (hO : IsHAMT H α T O) (t : ℝ) :
    act (iota a n)ᴴ (om0 H O α T ψ t) =
      ((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ) • wv p H α T ψ t := by
  unfold om0 phi0 wv
  set v := vψ H T p ψ t with hv
  have h1 : act (iota a n)ᴴ (act (oracleAt T O t) (((Real.sqrt α : ℝ) : ℂ) • act (iota a n) v)) =
      ((Real.sqrt α : ℝ) : ℂ) • ((α : ℂ)⁻¹ • act (Hm H T p t) v) := by
    rw [act_vsmul, act_vsmul, ← act_mul, ← act_mul, oracleAt,
      block_eq H α T O hO, act_smul]
    rfl
  have h2 : act (iota a n)ᴴ (Complex.I • (((Real.sqrt α : ℝ) : ℂ) • act (iota a n) v)) =
      Complex.I • (((Real.sqrt α : ℝ) : ℂ) • v) := by
    rw [act_vsmul, act_vsmul, ← act_mul, iota_isometry, act_one]
  rw [act_vsmul, act_vadd, h1, h2, act_add, act_smul, act_smul, act_one]
  simp only [smul_add, smul_smul]
  congr 1 <;> congr 1 <;> push_cast <;> ring

lemma ancProj_om0 (hα : α ≠ 0) (hO : IsHAMT H α T O) (t : ℝ) :
    act (ancProj a n) (om0 H O α T ψ t) =
      ((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ) • act (iota a n) (wv p H α T ψ t) := by
  unfold ancProj
  rw [act_mul, iotaH_om0 ψ hα hO t, act_vsmul]

lemma ancProj_kap0 (t : ℝ) :
    act (ancProj a n) (kap0 p H α T ψ t : Ket (Bits a × Bits n)) = kap0 p H α T ψ t := by
  unfold kap0
  rw [act_vsmul, act_vsmul, ← act_mul, ancProj_iota]

end Reps


section Integrals

variable {p : ℕ} {H : ℝ → Mat (Bits n)} {α T : ℝ} (ψ : Ket (Bits n))

lemma mat_ident (hα : α ≠ 0) (K : Mat (Bits n)) :
    (α : ℂ)⁻¹ • K + Complex.I • 1 = (Complex.I / α) • ((α : ℂ) • 1 + (-Complex.I) • K) := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  rw [smul_add, smul_smul, smul_smul, add_comm]
  congr 1
  · congr 1; field_simp
  · congr 1
    field_simp
    rw [Complex.I_sq]
    ring

lemma int_wv (hα : 0 < α) (hT : 0 < T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in (0:ℝ)..t, ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) • wv p H α T ψ s =
      (Complex.I / α) • (vψ H T p ψ t - ((Real.exp (-(α * t)) : ℝ) : ℂ) • ψ) := by
  have hpt : ∀ s, ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) • wv p H α T ψ s =
      (Complex.I / α) • (Real.exp (-(α * (t - s))) •
        act ((α : ℂ) • 1 + (-Complex.I) • Hm H T p s) (vψ H T p ψ s)) := by
    intro s
    unfold wv
    rw [mat_ident hα.ne', act_smul, smul_comm, Complex.coe_smul]
  simp_rw [hpt]
  rw [intervalIntegral.integral_smul, ftc H T hT p ψ α hα.le t ht0 htT, Complex.coe_smul]

end Integrals


/-! ### `L²` bookkeeping -/

section L2

variable {a : ℕ}

lemma memLp_of_bound' {E : Type} [NormedAddCommGroup E] (T : ℝ) (f : ℝ → E)
    (hf : AEStronglyMeasurable f (μT T)) (C : ℝ) (hC : ∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ C) :
    MemLp f 2 (μT T) := by
  have : IsFiniteMeasure (μT T) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  exact MemLp.of_bound hf C (ae_restrict_of_forall_mem measurableSet_Icc hC)

lemma ofFun_ae {T : ℝ} (g : ℝ → Ket (Bits a × Bits n)) (hg : MemLp g 2 (μT T)) :
    ((ofFun g : L2 a n T) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T] g := by
  unfold ofFun; rw [dif_pos hg]; exact hg.coeFn_toLp

lemma ofFun_ae' {T : ℝ} (g g₀ : ℝ → Ket (Bits a × Bits n)) (h : g =ᵐ[μT T] g₀)
    (hg₀ : MemLp g₀ 2 (μT T)) :
    ((ofFun g : L2 a n T) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T] g₀ :=
  (ofFun_ae g (hg₀.ae_eq h.symm)).trans h

lemma int_congr {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : ℝ} (f g : ℝ → E) (h : f =ᵐ[μT T] g) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) (c : ℝ → ℂ)
    (L : E → F) :
    ∫ s in (0:ℝ)..t, c s • L (f s) = ∫ s in (0:ℝ)..t, c s • L (g s) := by
  apply intervalIntegral.integral_congr_ae
  have h' := (ae_restrict_iff' measurableSet_Icc).mp h
  filter_upwards [h'] with x hx hmem
  rw [Set.uIoc_of_le ht0] at hmem
  rw [hx ⟨hmem.1.le, le_trans hmem.2 htT⟩]

/-- `act M` as a continuous linear map. -/
noncomputable def actCLM {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℂ) : Ket κ →L[ℂ] Ket ι :=
  LinearMap.toContinuousLinearMap
    ({ toFun := act M
       map_add' := act_vadd M
       map_smul' := fun c v => act_vsmul M c v } : Ket κ →ₗ[ℂ] Ket ι)

lemma actCLM_apply {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (v : Ket κ) : actCLM M v = act M v := rfl

end L2


section Main

variable {a : ℕ}

lemma memLp_of_contOn {E : Type} [NormedAddCommGroup E] (T : ℝ) (f : ℝ → E)
    (hf : ContinuousOn f (Set.Icc 0 T)) : MemLp f 2 (μT T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact memLp_of_bound' T f (hf.aestronglyMeasurable measurableSet_Icc) C hC

lemma bound_act_any {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {m : ℕ} (A : Fin m → Matrix ι κ ℂ) (k : Fin m) (u : Ket κ) (C : ℝ) (h : ‖u‖ ≤ C) :
    ‖act (A k) u‖ ≤ (∑ k, ‖A k‖) * C := by
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) h
  calc ‖act (A k) u‖ ≤ ‖A k‖ * ‖u‖ := norm_act_le _ _
    _ ≤ (∑ k, ‖A k‖) * C :=
        mul_le_mul (Finset.single_le_sum (fun k _ => norm_nonneg (A k)) (Finset.mem_univ _))
          h (norm_nonneg _) (Finset.sum_nonneg fun k _ => norm_nonneg _)

lemma bound_act_idx {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : ℕ) (T : ℝ) (A : Fin (2 ^ p) → Matrix ι κ ℂ) (u : ℝ → Ket κ) (C : ℝ)
    (hC : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ C) :
    ∀ t ∈ Set.Icc 0 T, ‖act (A (sampleIndex p T t)) (u t)‖ ≤ (∑ k, ‖A k‖) * C := by
  intro t ht
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC t ht)
  calc ‖act (A (sampleIndex p T t)) (u t)‖ ≤ ‖A (sampleIndex p T t)‖ * ‖u t‖ := norm_act_le _ _
    _ ≤ (∑ k, ‖A k‖) * C :=
        mul_le_mul (Finset.single_le_sum (fun k _ => norm_nonneg (A k)) (Finset.mem_univ _))
          (hC t ht) (norm_nonneg _) (Finset.sum_nonneg fun k _ => norm_nonneg _)

lemma memLp_act_idx {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : ℕ) (T : ℝ) (A : Fin (2 ^ p) → Matrix ι κ ℂ) (u : ℝ → Ket κ)
    (hu : AEStronglyMeasurable u (μT T)) (C : ℝ) (hC : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ C) :
    MemLp (fun t => act (A (sampleIndex p T t)) (u t)) 2 (μT T) :=
  memLp_of_bound' T _ (aesm_act_idx p T A u hu) _ (bound_act_idx p T A u C hC)

variable (p : ℕ) (H : ℝ → Mat (Bits n)) (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) (α T : ℝ)

/-- The matrices of `wv`. -/
noncomputable def Aw (k : Fin (2 ^ p)) : Mat (Bits n) :=
  (α : ℂ)⁻¹ • H (grid (2 ^ p) T k) + Complex.I • 1

lemma wv_eq (ψ : Ket (Bits n)) (t : ℝ) :
    wv p H α T ψ t = act (Aw p H α T (sampleIndex p T t)) (vψ H T p ψ t) := rfl

variable {p H O α T}

lemma wv_intervalIntegrable (hT : 0 < T) (ψ : Ket (Bits n)) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : 0 ≤ α) :
    IntervalIntegrable (fun s => ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) • wv p H α T ψ s)
      volume 0 t := by
  have hvc : ContinuousOn (vψ H T p ψ) (Set.Icc 0 t) :=
    (vψ_continuousOn H T hT p ψ).mono (Set.Icc_subset_Icc le_rfl htT)
  obtain ⟨Cv, hCv⟩ : ∃ C, ∀ x ∈ Set.Icc (0:ℝ) t, ‖vψ H T p ψ x‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hvc
  refine intervalIntegrable_of_bound _ 0 t ht0 ?_ ((∑ k, ‖Aw p H α T k‖) * Cv) ?_
  · have hc : Continuous fun s : ℝ => ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) := by fun_prop
    exact hc.aestronglyMeasurable.smul
      (aesm_act_idx p T (Aw p H α T) _ (hvc.aestronglyMeasurable measurableSet_Icc))
  · intro x hx
    have hcx : ‖((Real.exp (-(α * (t - x))) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ t - x := by linarith [hx.2]
      nlinarith
    rw [norm_smul]
    have hb' : ‖wv p H α T ψ x‖ ≤ (∑ k, ‖Aw p H α T k‖) * Cv := by
      rw [wv_eq]; exact bound_act_any _ _ _ _ (hCv x hx)
    calc ‖((Real.exp (-(α * (t - x))) : ℝ) : ℂ)‖ * ‖wv p H α T ψ x‖ ≤ 1 * ((∑ k, ‖Aw p H α T k‖) * Cv) :=
          mul_le_mul hcx hb' (norm_nonneg _) zero_le_one
      _ = _ := one_mul _


lemma int_scaled (hα : 0 < α) (hT : 0 < T) (ψ : Ket (Bits n)) (t : ℝ) (ht0 : 0 ≤ t)
    (htT : t ≤ T) (c : ℂ) :
    ∫ s in (0:ℝ)..t, ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) •
        (c • act (iota a n) (wv p H α T ψ s)) =
      c • act (iota a n) ((Complex.I / α) •
        (vψ H T p ψ t - ((Real.exp (-(α * t)) : ℝ) : ℂ) • ψ)) := by
  have hpt : ∀ s, ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) • (c • act (iota a n) (wv p H α T ψ s)) =
      c • actCLM (iota a n) (((Real.exp (-(α * (t - s))) : ℝ) : ℂ) • wv p H α T ψ s) := by
    intro s; rw [actCLM_apply, act_vsmul, smul_comm]
  simp_rw [hpt]
  rw [intervalIntegral.integral_smul,
    (actCLM (iota a n)).intervalIntegral_comp_comm
      (wv_intervalIntegrable hT ψ t ht0 htT hα.le),
    int_wv ψ hα hT t ht0 htT]
  rfl

lemma int_scaled' (hα : 0 < α) (hT : 0 < T) (ψ : Ket (Bits n)) (t : ℝ) (ht0 : 0 ≤ t)
    (htT : t ≤ T) (c : ℂ) :
    ∫ s in (0:ℝ)..t, ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) • (c • wv p H α T ψ s) =
      c • ((Complex.I / α) • (vψ H T p ψ t - ((Real.exp (-(α * t)) : ℝ) : ℂ) • ψ)) := by
  have hpt : ∀ s, ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) • (c • wv p H α T ψ s) =
      c • (((Real.exp (-(α * (t - s))) : ℝ) : ℂ) • wv p H α T ψ s) := fun s => smul_comm _ _ _
  simp_rw [hpt]
  rw [intervalIntegral.integral_smul, int_wv ψ hα hT t ht0 htT]

end Main


section Final

lemma alg_second {V : Type} [AddCommGroup V] [Module ℂ V] (x y z : V) (α e : ℝ) (hα : 0 < α) :
    ((Real.sqrt (2 * α) * e : ℝ) : ℂ) • y +
      (Complex.I • (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (((Real.sqrt α : ℝ) : ℂ) • z +
        Complex.I • (((Real.sqrt α : ℝ) : ℂ) • x))) -
      (2 * Complex.I * (α : ℂ)) • (((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ) •
        ((Complex.I / α) • (x - (e : ℂ) • y)))) =
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (((Real.sqrt α : ℝ) : ℂ) • x +
      Complex.I • (((Real.sqrt α : ℝ) : ℂ) • z)) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hs : ((Real.sqrt (2 * α) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt α : ℝ) : ℂ) := by
    rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
  have h22 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  push_cast
  rw [hs]
  match_scalars
  · field_simp
    linear_combination (((Real.sqrt α:ℝ):ℂ) * e) * h22 + (2 * ((Real.sqrt α:ℝ):ℂ) * e) * Complex.I_sq
  · field_simp
  · field_simp
    linear_combination (-((Real.sqrt α:ℝ):ℂ)) * Complex.I_sq

lemma alg_first {V : Type} [AddCommGroup V] [Module ℂ V] (u w : V) (α e : ℝ) (hα : 0 < α) :
    (e : ℂ) • w + (-(Complex.I * ((Real.sqrt (2 * α) : ℝ) : ℂ))) •
      (((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ) • ((Complex.I / α) • (u - (e : ℂ) • w))) = u := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hs : ((Real.sqrt (2 * α) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt α : ℝ) : ℂ) := by
    rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
  have haa : ((Real.sqrt α : ℝ) : ℂ) * ((Real.sqrt α : ℝ) : ℂ) = α := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα.le]
  push_cast
  rw [hs]
  match_scalars
  · field_simp
    linear_combination ((e : ℂ) * Complex.I ^ 2) * haa + ((e : ℂ) * α) * Complex.I_sq
  · field_simp
    linear_combination (-(Complex.I ^ 2)) * haa + (-(α : ℂ)) * Complex.I_sq

end Final


section Part1

variable {a p : ℕ} {H : ℝ → Mat (Bits n)} {O : Fin (2 ^ p) → Mat (Bits a × Bits n)} {α T : ℝ}

lemma int_congr' {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : ℝ} (f g : ℝ → E) (h : f =ᵐ[μT T] g) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) (c : ℝ → ℂ) :
    ∫ s in (0:ℝ)..t, c s • f s = ∫ s in (0:ℝ)..t, c s • g s :=
  int_congr f g h t ht0 htT c (fun x => x)

lemma part1 (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (ψ : Ket (Bits n)) :
    contS α T O (ψ, contGamma H α T O ψ) = (act (UM H T p) ψ, contGamma H α T O ψ) := by
  have hα0 : α ≠ 0 := hα.ne'
  set v := vψ H T p ψ with hv
  have hvc : ContinuousOn v (Set.Icc 0 T) := vψ_continuousOn H T hT p ψ
  have hvm : AEStronglyMeasurable v (μT T) := hvc.aestronglyMeasurable measurableSet_Icc
  obtain ⟨Cv, hCv⟩ : ∃ C, ∀ t ∈ Set.Icc (0:ℝ) T, ‖v t‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hvc
  -- `Φ`
  have hphic : ContinuousOn (phi0 p H α T ψ : ℝ → Ket (Bits a × Bits n)) (Set.Icc 0 T) := by
    have := ((act_continuous (iota a n)).comp_continuousOn hvc).const_smul
      (((Real.sqrt α : ℝ) : ℂ))
    exact this
  have hphiM : MemLp (phi0 p H α T ψ : ℝ → Ket (Bits a × Bits n)) 2 (μT T) :=
    memLp_of_contOn T _ hphic
  have hphim : AEStronglyMeasurable (phi0 p H α T ψ : ℝ → Ket (Bits a × Bits n)) (μT T) :=
    hphic.aestronglyMeasurable measurableSet_Icc
  obtain ⟨Cp, hCp⟩ : ∃ C, ∀ t ∈ Set.Icc (0:ℝ) T,
      ‖(phi0 p H α T ψ t : Ket (Bits a × Bits n))‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hphic
  have hOphiM : MemLp (fun t => act (O (sampleIndex p T t)) (phi0 p H α T ψ t)) 2 (μT T) :=
    memLp_act_idx p T O _ hphim Cp hCp
  have homM : MemLp (om0 H O α T ψ) 2 (μT T) := by
    have := (hOphiM.add (hphiM.const_smul Complex.I)).const_smul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
    exact this
  -- `Γ`
  have hPhi : (contPhi H α T p ψ : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T] phi0 p H α T ψ :=
    ofFun_ae _ hphiM
  have hOPhi : (oracleMul T O (contPhi H α T p ψ) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      fun t => act (O (sampleIndex p T t)) (phi0 p H α T ψ t) := by
    refine ofFun_ae' _ _ ?_ hOphiM
    filter_upwards [hPhi] with t ht
    simp only [oracleAt, ht]
  have hGam : (contGamma H α T O ψ : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T] gam0 H O α T ψ := by
    unfold contGamma
    filter_upwards [Lp.coeFn_smul ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        (contPhi H α T p ψ + Complex.I • oracleMul T O (contPhi H α T p ψ)),
      Lp.coeFn_add (contPhi H α T p ψ) (Complex.I • oracleMul T O (contPhi H α T p ψ)),
      Lp.coeFn_smul Complex.I (oracleMul T O (contPhi H α T p ψ)), hPhi, hOPhi]
      with t h1 h2 h3 h4 h5
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
    rfl
  -- `X = O Γ`
  have hX : (oracleMul T O (contGamma H α T O ψ) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      om0 H O α T ψ := by
    refine ofFun_ae' _ _ ?_ homM
    filter_upwards [hGam] with t ht
    rw [ht]
    exact act_oracle_gam0 ψ hO t
  -- `Π̂₀ X`
  have hwM : MemLp (wv p H α T ψ) 2 (μT T) := memLp_act_idx p T (Aw p H α T) v hvm Cv hCv
  have hpiM : MemLp (fun t => ((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ) •
      act (iota a n) (wv p H α T ψ t)) 2 (μT T) := by
    have := ((actCLM (iota a n)).comp_memLp' hwM).const_smul
      (((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ))
    exact this
  have hY : (projZero (oracleMul T O (contGamma H α T O ψ)) : ℝ → Ket (Bits a × Bits n))
      =ᵐ[μT T] fun t => ((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ) • act (iota a n) (wv p H α T ψ t) := by
    refine ofFun_ae' _ _ ?_ hpiM
    filter_upwards [hX] with t ht
    rw [ht]; exact ancProj_om0 ψ hα0 hO t
  -- `κ`
  have hkc : ContinuousOn (kap0 p H α T ψ : ℝ → Ket (Bits a × Bits n)) (Set.Icc 0 T) := by
    have hsub : ContinuousOn (fun t => v t - ((Real.exp (-(α * t)) : ℝ) : ℂ) • ψ)
        (Set.Icc 0 T) := hvc.sub (Continuous.continuousOn (by fun_prop))
    have := (((act_continuous (iota a n)).comp_continuousOn hsub).const_smul
      (Complex.I / (α : ℂ))).const_smul (((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ))
    exact this
  have hkM := memLp_of_contOn T _ hkc
  have hZ : (volterra α T (projZero (oracleMul T O (contGamma H α T O ψ))) :
      ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T] kap0 p H α T ψ := by
    refine ofFun_ae' _ _ ?_ hkM
    refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_
    show ∫ s in (0:ℝ)..t, ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) •
        (projZero (oracleMul T O (contGamma H α T O ψ)) : ℝ → Ket (Bits a × Bits n)) s =
      kap0 p H α T ψ t
    rw [int_congr' _ _ hY t ht.1 ht.2, int_scaled hα hT ψ t ht.1 ht.2]
    unfold kap0
    rw [act_vsmul]
  have hW : (projZero (volterra α T (projZero (oracleMul T O (contGamma H α T O ψ)))) :
      ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T] kap0 p H α T ψ := by
    refine ofFun_ae' _ _ ?_ hkM
    filter_upwards [hZ] with t ht
    rw [ht]; exact ancProj_kap0 ψ t
  -- `B ψ`
  have hBc : Continuous (fun t : ℝ => (((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ)) : ℂ) •
      act (iota a n) ψ) := by fun_prop
  have hBM := memLp_of_contOn T _ hBc.continuousOn
  have hB : (blockB α T ψ : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      fun t : ℝ => (((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ)) : ℂ) • act (iota a n) ψ :=
    ofFun_ae _ hBM
  -- the private component
  have hsecond : blockB α T ψ + blockA0 α T (oracleMul T O (contGamma H α T O ψ)) =
      contGamma H α T O ψ := by
    apply Lp.ext
    unfold blockA0
    filter_upwards [Lp.coeFn_add (blockB α T ψ) (Complex.I • oracleMul T O (contGamma H α T O ψ) -
        (2 * Complex.I * (α : ℂ)) • projZero (volterra α T
          (projZero (oracleMul T O (contGamma H α T O ψ))))),
      Lp.coeFn_sub (Complex.I • oracleMul T O (contGamma H α T O ψ))
        ((2 * Complex.I * (α : ℂ)) • projZero (volterra α T
          (projZero (oracleMul T O (contGamma H α T O ψ))))),
      Lp.coeFn_smul Complex.I (oracleMul T O (contGamma H α T O ψ)),
      Lp.coeFn_smul (2 * Complex.I * (α : ℂ)) (projZero (volterra α T
          (projZero (oracleMul T O (contGamma H α T O ψ))))),
      hB, hX, hW, hGam] with t h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6, h7, h8]
    unfold om0 gam0 kap0 phi0
    rw [act_vsub, act_vsmul, act_vsmul]
    exact alg_second (act (iota a n) (v t)) (act (iota a n) ψ)
      (act (oracleAt T O t) (act (iota a n) (v t))) α (Real.exp (-(α * t))) hα
  -- the public component
  have hfirst : blockD n α T ψ + blockC0 α T (oracleMul T O (contGamma H α T O ψ)) =
      act (UM H T p) ψ := by
    unfold blockD blockC0
    have hint : ∫ s in (0:ℝ)..T, ((Real.exp (-(α * (T - s))) : ℝ) : ℂ) •
        act (iota a n).conjTranspose
          ((oracleMul T O (contGamma H α T O ψ) : ℝ → Ket (Bits a × Bits n)) s) =
        ((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ) • ((Complex.I / α) •
          (v T - ((Real.exp (-(α * T)) : ℝ) : ℂ) • ψ)) := by
      rw [int_congr _ _ hX T hT.le le_rfl _ (act (iota a n).conjTranspose)]
      have hpt : ∀ s, ((Real.exp (-(α * (T - s))) : ℝ) : ℂ) •
          act (iota a n).conjTranspose (om0 H O α T ψ s) =
          ((Real.exp (-(α * (T - s))) : ℝ) : ℂ) •
            (((Real.sqrt α / Real.sqrt 2 : ℝ) : ℂ) • wv p H α T ψ s) := by
        intro s; rw [iotaH_om0 ψ hα0 hO s]
      simp_rw [hpt]
      exact int_scaled' hα hT ψ T hT.le le_rfl _
    rw [hint]
    exact alg_first (v T) ψ α (Real.exp (-(α * T))) hα
  show (blockD n α T ψ + blockC0 α T (oracleMul T O (contGamma H α T O ψ)),
      blockB α T ψ + blockA0 α T (oracleMul T O (contGamma H α T O ψ))) = _
  rw [hfirst, hsecond]


lemma gam_ae (hT : 0 < T) (ψ : Ket (Bits n)) :
    (contGamma H α T O ψ : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T] gam0 H O α T ψ := by
  set v := vψ H T p ψ with hv
  have hvc : ContinuousOn v (Set.Icc 0 T) := vψ_continuousOn H T hT p ψ
  have hphic : ContinuousOn (phi0 p H α T ψ : ℝ → Ket (Bits a × Bits n)) (Set.Icc 0 T) := by
    have := ((act_continuous (iota a n)).comp_continuousOn hvc).const_smul
      (((Real.sqrt α : ℝ) : ℂ))
    exact this
  have hphiM : MemLp (phi0 p H α T ψ : ℝ → Ket (Bits a × Bits n)) 2 (μT T) :=
    memLp_of_contOn T _ hphic
  have hphim : AEStronglyMeasurable (phi0 p H α T ψ : ℝ → Ket (Bits a × Bits n)) (μT T) :=
    hphic.aestronglyMeasurable measurableSet_Icc
  obtain ⟨Cp, hCp⟩ : ∃ C, ∀ t ∈ Set.Icc (0:ℝ) T,
      ‖(phi0 p H α T ψ t : Ket (Bits a × Bits n))‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hphic
  have hOphiM : MemLp (fun t => act (O (sampleIndex p T t)) (phi0 p H α T ψ t)) 2 (μT T) :=
    memLp_act_idx p T O _ hphim Cp hCp
  have hPhi : (contPhi H α T p ψ : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T] phi0 p H α T ψ :=
    ofFun_ae _ hphiM
  have hOPhi : (oracleMul T O (contPhi H α T p ψ) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      fun t => act (O (sampleIndex p T t)) (phi0 p H α T ψ t) := by
    refine ofFun_ae' _ _ ?_ hOphiM
    filter_upwards [hPhi] with t ht
    simp only [oracleAt, ht]
  unfold contGamma
  filter_upwards [Lp.coeFn_smul ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      (contPhi H α T p ψ + Complex.I • oracleMul T O (contPhi H α T p ψ)),
    Lp.coeFn_add (contPhi H α T p ψ) (Complex.I • oracleMul T O (contPhi H α T p ψ)),
    Lp.coeFn_smul Complex.I (oracleMul T O (contPhi H α T p ψ)), hPhi, hOPhi]
    with t h1 h2 h3 h4 h5
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
  rfl

lemma gam0_inner (hα : 0 < α) (hHerm : ∀ j, j < 2 ^ p → (H (grid (2 ^ p) T j)).IsHermitian)
    (hO : IsHAMT H α T O) (ψ φ : Ket (Bits n)) (t : ℝ) :
    inner ℂ (gam0 H O α T ψ t) (gam0 H O α T φ t) = (α : ℂ) * inner ℂ ψ φ := by
  set P : Ket (Bits a × Bits n) := phi0 p H α T ψ t with hP
  set P' : Ket (Bits a × Bits n) := phi0 p H α T φ t with hP'
  set Ot := oracleAt T O t with hOt
  have hOu : Otᴴ * Ot = 1 := (hO _).2.1.1
  have hOh : Otᴴ = Ot := (hO _).1.eq
  have hQQ : inner ℂ (act Ot P) (act Ot P') = inner ℂ P P' := inner_act_act Ot hOu P P'
  have hPQ : inner ℂ P (act Ot P') = inner ℂ (act Ot P) P' := by
    rw [inner_act, hOh]
  have hU := sampledProp_unitary H T p hHerm t
  have hUu : (sampledProp H T p t)ᴴ * sampledProp H T p t = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hPP : inner ℂ P P' = (α : ℂ) * inner ℂ ψ φ := by
    rw [hP, hP']
    unfold phi0 vψ
    rw [inner_smul_left, inner_smul_right, inner_act_act _ iota_isometry,
      inner_act_act _ hUu, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hα.le]
  unfold gam0
  rw [← hP, ← hP', ← hOt]
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hQQ, hPQ, hPP]
  have h22 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  rw [map_inv₀, Complex.conj_ofReal, Complex.conj_I]
  field_simp
  linear_combination (-((α : ℂ) * inner ℂ ψ φ)) * h22 + (-((α : ℂ) * inner ℂ ψ φ)) * Complex.I_sq

lemma part2 (hα : 0 < α) (hT : 0 < T)
    (hHerm : ∀ j, j < 2 ^ p → (H (grid (2 ^ p) T j)).IsHermitian)
    (hO : IsHAMT H α T O) (ψ φ : Ket (Bits n)) :
    inner ℂ (contGamma H α T O ψ) (contGamma H α T O φ) = ((α * T : ℝ) : ℂ) * inner ℂ ψ φ := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun t => inner ℂ ((contGamma H α T O ψ : ℝ → Ket (Bits a × Bits n)) t)
      ((contGamma H α T O φ : ℝ → Ket (Bits a × Bits n)) t)) =ᵐ[μT T]
      fun _ => (α : ℂ) * inner ℂ ψ φ := by
    filter_upwards [gam_ae hT ψ, gam_ae hT φ] with t h1 h2
    rw [h1, h2]
    exact gam0_inner hα hHerm hO ψ φ t
  rw [integral_congr_ae hcongr, integral_const]
  have hmeas : (μT T).real Set.univ = T := by
    simp [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, hT.le]
  rw [hmeas, Complex.real_smul]
  push_cast
  ring

end Part1

end P11Aux

open TDHamSim.OptimalQuery TDHamSim.QueryOptimal TDHamSim.OptimalQuery.Continuous P11Aux in
theorem solution {a n : ℕ} (p : ℕ) (H : ℝ → Mat (Bits n))
    (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hH : IsHamiltonian H α β T)
    (hO : IsHAMT H α T O) :
    (∀ ψ : Ket (Bits n),
      contS α T O (ψ, contGamma H α T O ψ) = (act (UM H T p) ψ, contGamma H α T O ψ)) ∧
    ∀ ψ φ : Ket (Bits n),
      inner ℂ (contGamma H α T O ψ) (contGamma H α T O φ) = ((α * T : ℝ) : ℂ) * inner ℂ ψ φ := by
  have hHerm : ∀ j, j < 2 ^ p → (H (grid (2 ^ p) T j)).IsHermitian := fun j hj =>
    (hH.1 _ (grid_mem T hT p j hj.le)).1
  exact ⟨fun ψ => part1 hα hT hO ψ, fun ψ φ => part2 hα hT hHerm hO ψ φ⟩
