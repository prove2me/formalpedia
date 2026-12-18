-- Prove2me | solution 1 for TDHamSim.OptimalQuery.eq_77
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T03:40:02.277998+00:00
-- url     : https://prove2.me/submissions/2beed429-05f4-4699-8c7c-17c881cbd615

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


section P12

variable {a p : ℕ} {T α : ℝ} (O : Fin (2 ^ p) → Mat (Bits a × Bits n))

lemma integrableOn_L2 (f : L2 a n T) :
    IntegrableOn (f : ℝ → Ket (Bits a × Bits n)) (Set.Icc 0 T) := by
  have : IsFiniteMeasure (μT T) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  exact (Lp.memLp f).integrable one_le_two

lemma intInt_L2 (f : L2 a n T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) (c : ℝ → ℂ)
    (hc : Continuous c) :
    IntervalIntegrable (fun s => c s • (f : ℝ → Ket (Bits a × Bits n)) s) volume 0 t := by
  have h1 : IntegrableOn (fun s => c s • (f : ℝ → Ket (Bits a × Bits n)) s) (Set.Icc 0 T) :=
    (integrableOn_L2 f).continuousOn_smul hc.continuousOn isCompact_Icc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
  exact h1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl htT))

lemma intInt_norm_L2 (f : L2 a n T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s => ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) volume 0 t := by
  have h1 : IntegrableOn (fun s => ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) (Set.Icc 0 T) :=
    (integrableOn_L2 f).norm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
  exact h1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl htT))

lemma memLp_oracle (f : L2 a n T) :
    MemLp (fun t => act (oracleAt T O t) ((f : ℝ → Ket (Bits a × Bits n)) t)) 2 (μT T) := by
  refine MemLp.of_le_mul (c := ∑ k, ‖O k‖) (Lp.memLp f)
    (aesm_act_idx p T O _ (Lp.aestronglyMeasurable f)) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  exact bound_act_any O _ _ _ le_rfl

lemma oracle_ae (f : L2 a n T) :
    ((oracleMul T O f : L2 a n T) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      fun t => act (oracleAt T O t) ((f : ℝ → Ket (Bits a × Bits n)) t) :=
  ofFun_ae _ (memLp_oracle O f)

lemma memLp_proj (f : L2 a n T) :
    MemLp (fun t => act (ancProj a n) ((f : ℝ → Ket (Bits a × Bits n)) t)) 2 (μT T) :=
  (actCLM (ancProj a n)).comp_memLp' (Lp.memLp f)

lemma proj_ae (f : L2 a n T) :
    ((projZero f : L2 a n T) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      fun t => act (ancProj a n) ((f : ℝ → Ket (Bits a × Bits n)) t) :=
  ofFun_ae _ (memLp_proj f)

/-- the Volterra function -/
noncomputable def vfun (α : ℝ) (f : L2 a n T) (t : ℝ) : Ket (Bits a × Bits n) :=
  ∫ s in (0 : ℝ)..t, ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) • (f : ℝ → Ket (Bits a × Bits n)) s

lemma vfun_eq (α : ℝ) (f : L2 a n T) (t : ℝ) :
    vfun α f t = ((Real.exp (-(α * t)) : ℝ) : ℂ) •
      ∫ s in (0 : ℝ)..t, ((Real.exp (α * s) : ℝ) : ℂ) • (f : ℝ → Ket (Bits a × Bits n)) s := by
  unfold vfun
  rw [← intervalIntegral.integral_smul]
  congr 1; funext s
  rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring

lemma vfun_continuousOn (α : ℝ) (f : L2 a n T) (hT : 0 < T) :
    ContinuousOn (vfun α f) (Set.Icc 0 T) := by
  have hfun : vfun α f = fun t => ((Real.exp (-(α * t)) : ℝ) : ℂ) •
      ∫ s in (0 : ℝ)..t, ((Real.exp (α * s) : ℝ) : ℂ) • (f : ℝ → Ket (Bits a × Bits n)) s := by
    funext t; exact vfun_eq α f t
  rw [hfun]
  have hint : IntegrableOn (fun s => ((Real.exp (α * s) : ℝ) : ℂ) •
      (f : ℝ → Ket (Bits a × Bits n)) s) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT.le]
    exact (integrableOn_L2 f).continuousOn_smul (by fun_prop) isCompact_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le hT.le] at hprim
  have hc : Continuous fun t : ℝ => ((Real.exp (-(α * t)) : ℝ) : ℂ) := by fun_prop
  exact ContinuousOn.smul hc.continuousOn hprim

lemma vfun_norm_le (hα : 0 ≤ α) (f : L2 a n T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖vfun α f t‖ ≤ ∫ s in (0 : ℝ)..t, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ := by
  unfold vfun
  refine (intervalIntegral.norm_integral_le_integral_norm ht0).trans ?_
  refine intervalIntegral.integral_mono_on ht0 ?_ (intInt_norm_L2 f t ht0 htT) ?_
  · exact (intInt_L2 f t ht0 htT (fun s => ((Real.exp (-(α * (t - s))) : ℝ) : ℂ))
      (by fun_prop)).norm
  · intro s hs
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-(α * (t - s))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hs.2]
    exact mul_le_of_le_one_left (norm_nonneg _) this

lemma memLp_vfun (hα : 0 ≤ α) (hT : 0 < T) (f : L2 a n T) : MemLp (vfun α f) 2 (μT T) := by
  refine memLp_of_bound' T _ ((vfun_continuousOn α f hT).aestronglyMeasurable measurableSet_Icc)
    (∫ s in (0 : ℝ)..T, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) fun t ht => ?_
  refine (vfun_norm_le hα f t ht.1 ht.2).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall fun s => norm_nonneg _) (intInt_norm_L2 f T hT.le le_rfl)

lemma volt_ae (hα : 0 ≤ α) (hT : 0 < T) (f : L2 a n T) :
    ((volterra α T f : L2 a n T) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T] vfun α f :=
  ofFun_ae _ (memLp_vfun hα hT f)


lemma act_vzero {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℂ) : act M (0 : Ket κ) = 0 := by
  have := act_vsmul M 0 (0 : Ket κ)
  rwa [zero_smul, zero_smul] at this

lemma oracleMul_add (f g : L2 a n T) :
    oracleMul T O (f + g) = oracleMul T O f + oracleMul T O g := by
  apply Lp.ext
  filter_upwards [oracle_ae O (f + g), oracle_ae O f, oracle_ae O g,
    Lp.coeFn_add (oracleMul T O f) (oracleMul T O g), Lp.coeFn_add f g] with t h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, act_vadd]

lemma oracleMul_smul (c : ℂ) (f : L2 a n T) :
    oracleMul T O (c • f) = c • oracleMul T O f := by
  apply Lp.ext
  filter_upwards [oracle_ae O (c • f), oracle_ae O f, Lp.coeFn_smul c (oracleMul T O f),
    Lp.coeFn_smul c f] with t h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, act_vsmul]

lemma projZero_add (f g : L2 a n T) :
    projZero (f + g) = projZero f + projZero g := by
  apply Lp.ext
  filter_upwards [proj_ae (f + g), proj_ae f, proj_ae g,
    Lp.coeFn_add (projZero f) (projZero g), Lp.coeFn_add f g] with t h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, act_vadd]

lemma projZero_smul (c : ℂ) (f : L2 a n T) :
    projZero (c • f) = c • projZero f := by
  apply Lp.ext
  filter_upwards [proj_ae (c • f), proj_ae f, Lp.coeFn_smul c (projZero f),
    Lp.coeFn_smul c f] with t h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, act_vsmul]

lemma volterra_add (hα : 0 ≤ α) (hT : 0 < T) (f g : L2 a n T) :
    volterra α T (f + g) = volterra α T f + volterra α T g := by
  apply Lp.ext
  filter_upwards [volt_ae hα hT (f + g), volt_ae hα hT f, volt_ae hα hT g,
    Lp.coeFn_add (volterra α T f) (volterra α T g), ae_restrict_mem measurableSet_Icc]
    with t h1 h2 h3 h4 ht
  rw [h1, h4, Pi.add_apply, h2, h3]
  unfold vfun
  rw [← intervalIntegral.integral_add
    (intInt_L2 f t ht.1 ht.2 (fun s => ((Real.exp (-(α * (t - s))) : ℝ) : ℂ)) (by fun_prop))
    (intInt_L2 g t ht.1 ht.2 (fun s => ((Real.exp (-(α * (t - s))) : ℝ) : ℂ)) (by fun_prop))]
  rw [int_congr' _ _ (Lp.coeFn_add f g) t ht.1 ht.2]
  congr 1; funext s; rw [Pi.add_apply, smul_add]

lemma volterra_smul (hα : 0 ≤ α) (hT : 0 < T) (c : ℂ) (f : L2 a n T) :
    volterra α T (c • f) = c • volterra α T f := by
  apply Lp.ext
  filter_upwards [volt_ae hα hT (c • f), volt_ae hα hT f,
    Lp.coeFn_smul c (volterra α T f), ae_restrict_mem measurableSet_Icc]
    with t h1 h2 h3 ht
  rw [h1, h3, Pi.smul_apply, h2]
  unfold vfun
  rw [← intervalIntegral.integral_smul]
  rw [int_congr' _ _ (Lp.coeFn_smul c f) t ht.1 ht.2]
  congr 1; funext s; rw [Pi.smul_apply, smul_comm]

lemma oracleMul_sub (f g : L2 a n T) :
    oracleMul T O (f - g) = oracleMul T O f - oracleMul T O g := by
  rw [sub_eq_add_neg, oracleMul_add, ← neg_one_smul ℂ g, oracleMul_smul, neg_one_smul,
    ← sub_eq_add_neg]

lemma projZero_sub (f g : L2 a n T) :
    projZero (f - g) = projZero f - projZero g := by
  rw [sub_eq_add_neg, projZero_add, ← neg_one_smul ℂ g, projZero_smul, neg_one_smul,
    ← sub_eq_add_neg]

lemma volterra_sub (hα : 0 ≤ α) (hT : 0 < T) (f g : L2 a n T) :
    volterra α T (f - g) = volterra α T f - volterra α T g := by
  rw [sub_eq_add_neg, volterra_add hα hT, ← neg_one_smul ℂ g, volterra_smul hα hT,
    neg_one_smul, ← sub_eq_add_neg]

variable {H : ℝ → Mat (Bits n)}

lemma oracle_oracle (hO : IsHAMT H α T O) (f : L2 a n T) :
    oracleMul T O (oracleMul T O f) = f := by
  apply Lp.ext
  filter_upwards [oracle_ae O (oracleMul T O f), oracle_ae O f] with t h1 h2
  rw [h1, h2, ← act_mul]
  unfold oracleAt
  rw [oracle_sq H α T O hO, act_one]

lemma blockB_zero : (blockB α T (0 : Ket (Bits n)) : L2 a n T) = 0 := by
  apply Lp.ext
  have hfun : (fun t : ℝ => ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) •
      act (iota a n) (0 : Ket (Bits n))) = fun _ => 0 := by
    funext t; rw [act_vzero, smul_zero]
  have hm : MemLp (fun _ : ℝ => (0 : Ket (Bits a × Bits n))) 2 (μT T) := MemLp.zero
  have h1 := ofFun_ae (a := a) (T := T) _ hm
  unfold blockB
  rw [hfun]
  filter_upwards [h1, Lp.coeFn_zero (Ket (Bits a × Bits n)) 2 (μT T)] with t ht ht'
  rw [ht, ht']; rfl

lemma contA_eq (f : L2 a n T) :
    contA α T O f = Complex.I • oracleMul T O f -
      (2 * Complex.I * (α : ℂ)) • projZero (volterra α T (projZero (oracleMul T O f))) := by
  unfold contA contS contR
  simp only
  rw [blockB_zero, zero_add]
  rfl

lemma contQ_eq (hα : 0 ≤ α) (hT : 0 < T) (hO : IsHAMT H α T O) (f : L2 a n T) :
    contQ α T O f =
      (α : ℂ) • oracleMul T O (projZero (volterra α T (projZero (oracleMul T O f)))) +
      (α : ℂ) • projZero (volterra α T (projZero f)) -
      (2 * (α : ℂ) ^ 2) • projZero (volterra α T (projZero (oracleMul T O
        (projZero (volterra α T (projZero (oracleMul T O f))))))) := by
  unfold contQ
  rw [contA_eq, contA_eq]
  simp only [oracleMul_sub, oracleMul_smul, projZero_sub, projZero_smul, volterra_sub hα hT,
    volterra_smul hα hT, oracle_oracle O hO]
  match_scalars
  · linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  · linear_combination (-(α : ℂ)) * Complex.I_mul_I
  · linear_combination (-(α : ℂ)) * Complex.I_mul_I
  · linear_combination (2 * (α : ℂ) ^ 2) * Complex.I_mul_I

lemma norm_oracleAt (hO : IsHAMT H α T O) (t : ℝ) (x : Ket (Bits a × Bits n)) :
    ‖act (oracleAt T O t) x‖ = ‖x‖ := by
  have h := inner_act_act (oracleAt T O t) (hO (sampleIndex p T t)).2.1.1 x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖act (oracleAt T O t) x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

lemma norm_iota (y : Ket (Bits n)) : ‖act (iota a n) y‖ = ‖y‖ := by
  have h := inner_act_act (iota a n) iota_isometry y y
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖act (iota a n) y‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

lemma norm_iotaH_le (x : Ket (Bits a × Bits n)) : ‖act (iota a n)ᴴ x‖ ≤ ‖x‖ := by
  set y := act (iota a n)ᴴ x with hy
  have h1 : inner ℂ x (act (iota a n) y) = inner ℂ y y := by
    rw [inner_act, ← hy]
  have h3 : ‖inner ℂ y y‖ = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h2 := norm_inner_le_norm (𝕜 := ℂ) x (act (iota a n) y)
  rw [h1, norm_iota, h3] at h2
  by_cases h0 : ‖y‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hy' : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

lemma norm_proj_le (x : Ket (Bits a × Bits n)) : ‖act (ancProj a n) x‖ ≤ ‖x‖ := by
  unfold ancProj; rw [act_mul, norm_iota]; exact norm_iotaH_le x

lemma dom_oracle (hO : IsHAMT H α T O) (f : L2 a n T) :
    ∀ᵐ t ∂(μT T), ‖(oracleMul T O f : ℝ → Ket (Bits a × Bits n)) t‖ =
      ‖(f : ℝ → Ket (Bits a × Bits n)) t‖ := by
  filter_upwards [oracle_ae O f] with t ht
  rw [ht, norm_oracleAt O hO]

lemma dom_proj (f : L2 a n T) :
    ∀ᵐ t ∂(μT T), ‖(projZero f : ℝ → Ket (Bits a × Bits n)) t‖ ≤
      ‖(f : ℝ → Ket (Bits a × Bits n)) t‖ := by
  filter_upwards [proj_ae f] with t ht
  rw [ht]; exact norm_proj_le _

lemma dom_volt (hα : 0 ≤ α) (hT : 0 < T) (f : L2 a n T) :
    ∀ᵐ t ∂(μT T), ‖(volterra α T f : ℝ → Ket (Bits a × Bits n)) t‖ ≤
      ∫ s in (0:ℝ)..t, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ := by
  filter_upwards [volt_ae hα hT f, ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht]; exact vfun_norm_le hα f t hmem.1 hmem.2

lemma J_mono {u w : ℝ → ℝ} (h : ∀ᵐ s ∂(μT T), u s ≤ w s) (hu : IntegrableOn u (Set.Icc 0 T))
    (hw : IntegrableOn w (Set.Icc 0 T)) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in (0:ℝ)..t, u s ≤ ∫ s in (0:ℝ)..t, w s := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl htT
  refine intervalIntegral.integral_mono_ae_restrict ht0 ?_ ?_ ?_
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact hu.mono_set (Set.Ioc_subset_Icc_self.trans hsub)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact hw.mono_set (Set.Ioc_subset_Icc_self.trans hsub)
  · exact ae_restrict_of_ae_restrict_of_subset hsub h

lemma prim_continuousOn (hT : 0 < T) {u : ℝ → ℝ} (hu : IntegrableOn u (Set.Icc 0 T)) :
    ContinuousOn (fun t => ∫ s in (0:ℝ)..t, u s) (Set.Icc 0 T) := by
  have hu' : IntegrableOn u (Set.uIcc 0 T) := by rwa [Set.uIcc_of_le hT.le]
  have := intervalIntegral.continuousOn_primitive_interval hu'
  rwa [Set.uIcc_of_le hT.le] at this

lemma prim_integrableOn (hT : 0 < T) {u : ℝ → ℝ} (hu : IntegrableOn u (Set.Icc 0 T)) :
    IntegrableOn (fun t => ∫ s in (0:ℝ)..t, u s) (Set.Icc 0 T) :=
  (prim_continuousOn hT hu).integrableOn_compact isCompact_Icc

lemma dom_Q (hα : 0 ≤ α) (hT : 0 < T) (hO : IsHAMT H α T O) (f : L2 a n T) :
    ∀ᵐ t ∂(μT T), ‖(contQ α T O f : ℝ → Ket (Bits a × Bits n)) t‖ ≤
      2 * α * (∫ s in (0:ℝ)..t, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) +
      2 * α ^ 2 * (∫ u in (0:ℝ)..t, ∫ s in (0:ℝ)..u, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) := by
  rw [contQ_eq O hα hT hO f]
  set X := projZero (volterra α T (projZero (oracleMul T O f))) with hXd
  set Y := projZero (volterra α T (projZero f)) with hYd
  set Z := projZero (volterra α T (projZero (oracleMul T O X))) with hZd
  have hfI : IntegrableOn (fun s => ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) (Set.Icc 0 T) :=
    (integrableOn_L2 f).norm
  have hX : ∀ᵐ t ∂(μT T), ‖(X : ℝ → Ket (Bits a × Bits n)) t‖ ≤
      ∫ s in (0:ℝ)..t, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ := by
    filter_upwards [dom_proj (volterra α T (projZero (oracleMul T O f))),
      dom_volt hα hT (projZero (oracleMul T O f)), ae_restrict_mem measurableSet_Icc]
      with t h1 h2 hmem
    refine h1.trans (h2.trans ?_)
    refine J_mono ?_ (integrableOn_L2 _).norm hfI t hmem.1 hmem.2
    filter_upwards [dom_proj (oracleMul T O f), dom_oracle O hO f] with s h1 h2
    rw [← h2]; exact h1
  have hOX : ∀ᵐ t ∂(μT T), ‖(oracleMul T O X : ℝ → Ket (Bits a × Bits n)) t‖ ≤
      ∫ s in (0:ℝ)..t, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ := by
    filter_upwards [dom_oracle O hO X, hX] with t h1 h2
    rw [h1]; exact h2
  have hY : ∀ᵐ t ∂(μT T), ‖(Y : ℝ → Ket (Bits a × Bits n)) t‖ ≤
      ∫ s in (0:ℝ)..t, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ := by
    filter_upwards [dom_proj (volterra α T (projZero f)),
      dom_volt hα hT (projZero f), ae_restrict_mem measurableSet_Icc]
      with t h1 h2 hmem
    refine h1.trans (h2.trans ?_)
    exact J_mono (dom_proj f) (integrableOn_L2 _).norm hfI t hmem.1 hmem.2
  have hZ : ∀ᵐ t ∂(μT T), ‖(Z : ℝ → Ket (Bits a × Bits n)) t‖ ≤
      ∫ u in (0:ℝ)..t, ∫ s in (0:ℝ)..u, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ := by
    filter_upwards [dom_proj (volterra α T (projZero (oracleMul T O X))),
      dom_volt hα hT (projZero (oracleMul T O X)), ae_restrict_mem measurableSet_Icc]
      with t h1 h2 hmem
    refine h1.trans (h2.trans ?_)
    refine J_mono ?_ (integrableOn_L2 _).norm (prim_integrableOn hT hfI) t hmem.1 hmem.2
    filter_upwards [dom_proj (oracleMul T O X), hOX] with s h1 h2
    exact h1.trans h2
  filter_upwards [Lp.coeFn_sub ((α : ℂ) • oracleMul T O X + (α : ℂ) • Y) ((2 * (α : ℂ) ^ 2) • Z),
    Lp.coeFn_add ((α : ℂ) • oracleMul T O X) ((α : ℂ) • Y),
    Lp.coeFn_smul (α : ℂ) (oracleMul T O X), Lp.coeFn_smul (α : ℂ) Y,
    Lp.coeFn_smul (2 * (α : ℂ) ^ 2) Z, hOX, hY, hZ] with t h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply]
  have hnα : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
  have hn2 : ‖(2 * (α : ℂ) ^ 2)‖ = 2 * α ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]; norm_num
  calc _ ≤ ‖(α : ℂ) • (oracleMul T O X : ℝ → Ket (Bits a × Bits n)) t +
        (α : ℂ) • (Y : ℝ → Ket (Bits a × Bits n)) t‖ +
        ‖(2 * (α : ℂ) ^ 2) • (Z : ℝ → Ket (Bits a × Bits n)) t‖ := norm_sub_le _ _
    _ ≤ ‖(α : ℂ) • (oracleMul T O X : ℝ → Ket (Bits a × Bits n)) t‖ +
        ‖(α : ℂ) • (Y : ℝ → Ket (Bits a × Bits n)) t‖ +
        ‖(2 * (α : ℂ) ^ 2) • (Z : ℝ → Ket (Bits a × Bits n)) t‖ := by
          gcongr; exact norm_add_le _ _
    _ = α * ‖(oracleMul T O X : ℝ → Ket (Bits a × Bits n)) t‖ +
        α * ‖(Y : ℝ → Ket (Bits a × Bits n)) t‖ +
        2 * α ^ 2 * ‖(Z : ℝ → Ket (Bits a × Bits n)) t‖ := by
          rw [norm_smul, norm_smul, norm_smul, hnα, hn2]
    _ ≤ _ := by
          have hα2 : 0 ≤ 2 * α ^ 2 := by positivity
          have e1 := mul_le_mul_of_nonneg_left h6 hα
          have e2 := mul_le_mul_of_nonneg_left h7 hα
          have e3 := mul_le_mul_of_nonneg_left h8 hα2
          refine (add_le_add (add_le_add e1 e2) e3).trans (le_of_eq ?_)
          ring

/-- `e m t = t^m/m!` -/
noncomputable def ee (m : ℕ) (t : ℝ) : ℝ := t ^ m / (m.factorial : ℝ)

lemma ee_continuous (m : ℕ) : Continuous (ee m) := by unfold ee; fun_prop

lemma int_ee (m : ℕ) (t : ℝ) : ∫ s in (0:ℝ)..t, ee m s = ee (m + 1) t := by
  unfold ee
  rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [zero_pow (Nat.succ_ne_zero m), sub_zero]
  push_cast
  field_simp

noncomputable def Bk (α : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * 2 ^ k * α ^ (k + j)) * ee (k + j - 1) t

lemma Bk_continuous (α : ℝ) (k : ℕ) : Continuous (Bk α k) := by
  unfold Bk
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (ee_continuous _)

lemma int_Bk (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    ∫ s in (0:ℝ)..t, Bk α k s =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * 2 ^ k * α ^ (k + j)) * ee (k + j) t := by
  unfold Bk
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, int_ee, Nat.sub_add_cancel (by omega)]
  · intro j _
    exact (continuous_const.mul (ee_continuous _)).intervalIntegrable _ _

lemma int_int_Bk (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    ∫ u in (0:ℝ)..t, ∫ s in (0:ℝ)..u, Bk α k s =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * 2 ^ k * α ^ (k + j)) * ee (k + j + 1) t := by
  simp_rw [int_Bk k hk]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, int_ee]
  · intro j _
    exact (continuous_const.mul (ee_continuous _)).intervalIntegrable _ _

lemma pascal_sum (k : ℕ) (x : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 2), (((k + 1).choose j : ℕ) : ℝ) * x j =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℕ) : ℝ) * x j +
        ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℕ) : ℝ) * x (j + 1) := by
  rw [Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun j => ((k.choose j : ℕ) : ℝ) * x j) k,
    Finset.sum_range_succ (fun j => ((k.choose (j + 1) : ℕ) : ℝ) * x (j + 1)) k]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right]
  ring

lemma Bk_step (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    2 * α * (∫ s in (0:ℝ)..t, Bk α k s) + 2 * α ^ 2 * (∫ u in (0:ℝ)..t, ∫ s in (0:ℝ)..u, Bk α k s)
      = Bk α (k + 1) t := by
  rw [int_Bk k hk, int_int_Bk k hk]
  unfold Bk
  have hR : ∑ j ∈ Finset.range (k + 1 + 1), (((k + 1).choose j : ℝ) * 2 ^ (k + 1) *
      α ^ (k + 1 + j)) * ee (k + 1 + j - 1) t =
      ∑ j ∈ Finset.range (k + 2), (((k + 1).choose j : ℕ) : ℝ) *
        (2 ^ (k + 1) * α ^ (k + 1 + j) * ee (k + j) t) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k + 1 + j - 1 = k + j by omega]; ring
  rw [hR, pascal_sum k (fun j => 2 ^ (k + 1) * α ^ (k + 1 + j) * ee (k + j) t),
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k + (j + 1) = k + j + 1 by omega]; ring

lemma iter_bound (hα : 0 ≤ α) (hT : 0 < T) (hO : IsHAMT H α T O) (f : L2 a n T) (k : ℕ)
    (hk : 1 ≤ k) :
    ∀ᵐ t ∂(μT T), ‖(((contQ α T O)^[k] f : L2 a n T) : ℝ → Ket (Bits a × Bits n)) t‖ ≤
      (∫ s in (0:ℝ)..T, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) * Bk α k t := by
  have hfI : IntegrableOn (fun s => ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) (Set.Icc 0 T) :=
    (integrableOn_L2 f).norm
  have hL0 : 0 ≤ ∫ s in (0:ℝ)..T, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ :=
    intervalIntegral.integral_nonneg hT.le fun s _ => norm_nonneg _
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Function.iterate_one]
    filter_upwards [dom_Q O hα hT hO f, ae_restrict_mem measurableSet_Icc] with t h hmem
    refine h.trans ?_
    set L := ∫ s in (0:ℝ)..T, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ with hL
    have hle : ∀ u ∈ Set.Icc (0:ℝ) T,
        ∫ s in (0:ℝ)..u, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ ≤ L := fun u hu =>
      intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
        (Filter.Eventually.of_forall fun s => norm_nonneg _) (intInt_norm_L2 f T hT.le le_rfl)
    have h1 := hle t hmem
    have h2 : ∫ u in (0:ℝ)..t, ∫ s in (0:ℝ)..u, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ ≤ t * L := by
      have hc := prim_continuousOn hT hfI
      have hi : IntervalIntegrable (fun u => ∫ s in (0:ℝ)..u,
          ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) volume 0 t :=
        (hc.mono (Set.Icc_subset_Icc le_rfl hmem.2)).intervalIntegrable_of_Icc hmem.1
      have := intervalIntegral.integral_mono_on hmem.1 hi intervalIntegrable_const
        (fun u hu => hle u ⟨hu.1, hu.2.trans hmem.2⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
      exact this
    have hB : Bk α 1 t = 2 * α + 2 * α ^ 2 * t := by
      unfold Bk ee; simp [Finset.sum_range_succ]
    rw [hB]
    have hα2 : 0 ≤ 2 * α ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 2 * α),
      mul_le_mul_of_nonneg_left h2 hα2]
  | succ k hk ih =>
    rw [Function.iterate_succ_apply']
    set g := (contQ α T O)^[k] f with hg
    set L := ∫ s in (0:ℝ)..T, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ with hL
    have hgI : IntegrableOn (fun s => ‖(g : ℝ → Ket (Bits a × Bits n)) s‖) (Set.Icc 0 T) :=
      (integrableOn_L2 g).norm
    have hBc : Continuous fun s => L * Bk α k s := continuous_const.mul (Bk_continuous α k)
    have hBI : IntegrableOn (fun s => L * Bk α k s) (Set.Icc 0 T) :=
      hBc.continuousOn.integrableOn_compact isCompact_Icc
    filter_upwards [dom_Q O hα hT hO g, ae_restrict_mem measurableSet_Icc] with t h hmem
    refine h.trans ?_
    have hJ : ∀ u ∈ Set.Icc (0:ℝ) T, ∫ s in (0:ℝ)..u, ‖(g : ℝ → Ket (Bits a × Bits n)) s‖ ≤
        L * ∫ s in (0:ℝ)..u, Bk α k s := by
      intro u hu
      rw [← intervalIntegral.integral_const_mul]
      exact J_mono ih hgI hBI u hu.1 hu.2
    have h1 := hJ t hmem
    have h2 : ∫ u in (0:ℝ)..t, ∫ s in (0:ℝ)..u, ‖(g : ℝ → Ket (Bits a × Bits n)) s‖ ≤
        L * ∫ u in (0:ℝ)..t, ∫ s in (0:ℝ)..u, Bk α k s := by
      rw [← intervalIntegral.integral_const_mul]
      have hc := prim_continuousOn hT hgI
      have hi : IntervalIntegrable (fun u => ∫ s in (0:ℝ)..u,
          ‖(g : ℝ → Ket (Bits a × Bits n)) s‖) volume 0 t :=
        (hc.mono (Set.Icc_subset_Icc le_rfl hmem.2)).intervalIntegrable_of_Icc hmem.1
      have hc2 : Continuous fun u => L * ∫ s in (0:ℝ)..u, Bk α k s :=
        continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b => (Bk_continuous α k).intervalIntegrable a b) 0)
      exact intervalIntegral.integral_mono_on hmem.1 hi (hc2.intervalIntegrable _ _)
        (fun u hu => hJ u ⟨hu.1, hu.2.trans hmem.2⟩)
    rw [← Bk_step k hk t]
    have hα2 : 0 ≤ 2 * α ^ 2 := by positivity
    have e1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 2 * α)
    have e2 := mul_le_mul_of_nonneg_left h2 hα2
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    ring

lemma norm_sq_L2 (g : L2 a n T) :
    ‖g‖ ^ 2 = ∫ t, ‖(g : ℝ → Ket (Bits a × Bits n)) t‖ ^ 2 ∂(μT T) := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) g g
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : (fun t => inner ℂ ((g : ℝ → Ket (Bits a × Bits n)) t)
      ((g : ℝ → Ket (Bits a × Bits n)) t)) =
      fun t => (((‖(g : ℝ → Ket (Bits a × Bits n)) t‖ ^ 2 : ℝ)) : ℂ) := by
    funext t; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h2, integral_complex_ofReal] at h
  have h3 := congrArg Complex.re h
  have e : ((‖g‖ : ℂ) ^ 2).re = ‖g‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  first
    | (rw [← e]; simpa using h3)
    | (simp only [← RCLike.ofReal_pow, RCLike.ofReal_re] at h3; simpa using h3)

lemma L1_le (hT : 0 < T) (f : L2 a n T) :
    (∫ s in (0:ℝ)..T, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) ^ 2 ≤ T * ‖f‖ ^ 2 := by
  rw [norm_sq_L2 f]
  have : IsFiniteMeasure (μT T) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  set L := ∫ s in (0:ℝ)..T, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ with hL
  have hL' : L = ∫ s, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ ∂(μT T) := by
    rw [hL, intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
  have hI1 : Integrable (fun s => ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) (μT T) :=
    (integrableOn_L2 f).norm
  have hI2 : Integrable (fun s => ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ ^ 2) (μT T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hmeas : (μT T).real Set.univ = T := by
    simp [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, hT.le]
  have h0 : 0 ≤ ∫ s, (‖(f : ℝ → Ket (Bits a × Bits n)) s‖ - L / T) ^ 2 ∂(μT T) :=
    integral_nonneg fun s => sq_nonneg _
  have hexp : (fun s => (‖(f : ℝ → Ket (Bits a × Bits n)) s‖ - L / T) ^ 2) =
      fun s => (‖(f : ℝ → Ket (Bits a × Bits n)) s‖ ^ 2 -
        (2 * (L / T)) * ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) + (L / T) ^ 2 := by
    funext s; ring
  have hA : Integrable (fun s => ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ ^ 2 -
      (2 * (L / T)) * ‖(f : ℝ → Ket (Bits a × Bits n)) s‖) (μT T) :=
    hI2.sub (hI1.const_mul (2 * (L / T)))
  have hB : Integrable (fun _ : ℝ => (L / T) ^ 2) (μT T) := integrable_const _
  rw [hexp, integral_add hA hB, integral_sub hI2 (hI1.const_mul (2 * (L / T))),
    integral_const_mul, integral_const, hmeas, ← hL', smul_eq_mul] at h0
  have e : (2 * (L / T)) * L - T * (L / T) ^ 2 = L ^ 2 / T := by field_simp; ring
  have h4 : L ^ 2 / T ≤ ∫ s, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ ^ 2 ∂(μT T) := by linarith
  rw [div_le_iff₀ hT] at h4
  linarith

lemma Bk_le (hα : 0 ≤ α) (q : ℕ) (hq : 1 ≤ q) (hαT : α * T ≤ q) (t : ℝ)
    (ht : t ∈ Set.Icc 0 T) : Bk α q t ≤ 4 ^ q * α ^ q * ee (q - 1) t := by
  unfold Bk
  have ht0 : 0 ≤ t := ht.1
  have hterm : ∀ j ∈ Finset.range (q + 1),
      ((q.choose j : ℝ) * 2 ^ q * α ^ (q + j)) * ee (q + j - 1) t ≤
        (q.choose j : ℝ) * (2 ^ q * α ^ q * ee (q - 1) t) := by
    intro j _
    have key : α ^ (q + j) * ee (q + j - 1) t ≤ α ^ q * ee (q - 1) t := by
      unfold ee
      have hf : ((q - 1).factorial : ℝ) * (q : ℝ) ^ j ≤ ((q + j - 1).factorial : ℝ) := by
        have := Nat.factorial_mul_pow_le_factorial (m := q - 1) (n := j)
        rw [show q - 1 + 1 = q by omega, show q - 1 + j = q + j - 1 by omega] at this
        exact_mod_cast this
      have hat0 : 0 ≤ α * t := mul_nonneg hα ht0
      have hat : (α * t) ^ j ≤ (q : ℝ) ^ j :=
        pow_le_pow_left₀ hat0 (le_trans (mul_le_mul_of_nonneg_left ht.2 hα) hαT) j
      have e1 : α ^ (q + j) * t ^ (q + j - 1) = (α ^ q * t ^ (q - 1)) * (α * t) ^ j := by
        rw [show q + j - 1 = (q - 1) + j by omega, mul_pow, pow_add, pow_add]; ring
      have hA : 0 ≤ α ^ q * t ^ (q - 1) := mul_nonneg (pow_nonneg hα _) (pow_nonneg ht0 _)
      have hF1 : (0:ℝ) < ((q - 1).factorial : ℝ) := by positivity
      have hF2 : (0:ℝ) < ((q + j - 1).factorial : ℝ) := by positivity
      rw [mul_div_assoc', mul_div_assoc', e1, div_le_div_iff₀ hF2 hF1]
      calc α ^ q * t ^ (q - 1) * (α * t) ^ j * ((q - 1).factorial : ℝ)
          ≤ α ^ q * t ^ (q - 1) * (q : ℝ) ^ j * ((q - 1).factorial : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hat hA) hF1.le
        _ = α ^ q * t ^ (q - 1) * (((q - 1).factorial : ℝ) * (q : ℝ) ^ j) := by ring
        _ ≤ α ^ q * t ^ (q - 1) * ((q + j - 1).factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hf hA
    have hc : 0 ≤ (q.choose j : ℝ) * 2 ^ q := by positivity
    calc ((q.choose j : ℝ) * 2 ^ q * α ^ (q + j)) * ee (q + j - 1) t =
        ((q.choose j : ℝ) * 2 ^ q) * (α ^ (q + j) * ee (q + j - 1) t) := by ring
      _ ≤ ((q.choose j : ℝ) * 2 ^ q) * (α ^ q * ee (q - 1) t) :=
          mul_le_mul_of_nonneg_left key hc
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have hs : ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) = 2 ^ q := by
    exact_mod_cast Nat.sum_range_choose q
  rw [hs, show (4:ℝ) ^ q = 2 ^ q * 2 ^ q by rw [← mul_pow]; norm_num]
  ring

lemma int_ee_sq (q : ℕ) (hq : 1 ≤ q) (T : ℝ) :
    ∫ t in (0:ℝ)..T, (ee (q - 1) t) ^ 2 =
      T ^ (2 * q - 1) / ((2 * q - 1 : ℝ) * ((q - 1).factorial : ℝ) ^ 2) := by
  unfold ee
  have hfun : (fun t : ℝ => (t ^ (q - 1) / ((q - 1).factorial : ℝ)) ^ 2) =
      fun t => t ^ (2 * q - 2) / ((q - 1).factorial : ℝ) ^ 2 := by
    funext t; rw [div_pow, ← pow_mul]; congr 2; omega
  rw [hfun, intervalIntegral.integral_div, integral_pow, zero_pow (by omega), sub_zero,
    show 2 * q - 2 + 1 = 2 * q - 1 by omega]
  have hc : ((2 * q - 2 : ℕ) : ℝ) + 1 = (2 * q - 1 : ℝ) := by
    rw [show (2 * q - 2 : ℕ) = 2 * (q - 1) by omega]
    push_cast [Nat.cast_sub hq]; ring
  rw [hc]
  have h1 : (2 * q - 1 : ℝ) ≠ 0 := by
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h2 : ((q - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma stirling_aux (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) ^ (2 * q) ≤
      Real.exp 1 ^ (2 * q) * ((2 * q - 1 : ℝ) * ((q - 1).factorial : ℝ) ^ 2) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hst := Stirling.sqrt_pi_le_stirlingSeq (n := q) (by omega)
  unfold Stirling.stirlingSeq at hst
  have hpos : 0 < Real.sqrt (2 * q) * ((q : ℝ) / Real.exp 1) ^ q := by
    have : (0:ℝ) < q := by linarith
    positivity
  rw [le_div_iff₀ hpos] at hst
  have hfac : (q.factorial : ℝ) = q * ((q - 1).factorial : ℝ) := by
    rw [← Nat.mul_factorial_pred (by omega : q ≠ 0)]; push_cast; ring
  have h2 : (Real.sqrt Real.pi * (Real.sqrt (2 * q) * ((q : ℝ) / Real.exp 1) ^ q)) ^ 2 ≤
      (q.factorial : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hst 2
  have e1 : (Real.sqrt Real.pi * (Real.sqrt (2 * q) * ((q : ℝ) / Real.exp 1) ^ q)) ^ 2 =
      Real.pi * (2 * q) * ((q : ℝ) ^ (2 * q) / Real.exp 1 ^ (2 * q)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity), ← pow_mul,
      div_pow, mul_comm q 2]
    ring
  rw [e1, hfac] at h2
  have he : 0 < Real.exp 1 ^ (2 * q) := by positivity
  set A := (q : ℝ) ^ (2 * q)
  set E := Real.exp 1 ^ (2 * q)
  set F := ((q - 1).factorial : ℝ) ^ 2
  have hF : 0 ≤ F := by positivity
  have hA : 0 ≤ A := by positivity
  have h3 : Real.pi * (2 * q) * A ≤ (q : ℝ) ^ 2 * F * E := by
    have := h2
    rw [mul_div_assoc', div_le_iff₀ he] at this
    have e2 : ((q : ℝ) * ((q - 1).factorial : ℝ)) ^ 2 * E = (q : ℝ) ^ 2 * F * E := by
      simp only [F]; ring
    linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h4 : (q : ℝ) ≤ 2 * Real.pi * (2 * q - 1) := by nlinarith
  have hqFE : 0 ≤ (q : ℝ) * F * E := by positivity
  have h5 : (q : ℝ) ^ 2 * F * E ≤ 2 * Real.pi * q * ((2 * q - 1) * F * E) := by
    have := mul_le_mul_of_nonneg_left h4 hqFE
    nlinarith
  have h6 : 2 * Real.pi * q * A ≤ 2 * Real.pi * q * (E * ((2 * q - 1) * F)) := by
    nlinarith
  have hpq : 0 < 2 * Real.pi * q := by positivity
  exact le_of_mul_le_mul_left h6 hpq

lemma prop12_main (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (q : ℕ) (hq : 1 ≤ q)
    (hαT : α * T ≤ q) (f : L2 a n T) :
    ‖(contQ α T O)^[q] f‖ ≤ (4 * Real.exp 1 * α * T / q) ^ q * ‖f‖ := by
  set g := (contQ α T O)^[q] f with hg
  set L := ∫ s in (0:ℝ)..T, ‖(f : ℝ → Ket (Bits a × Bits n)) s‖ with hL
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg hT.le fun s _ => norm_nonneg _
  have hb := iter_bound O hα.le hT hO f q hq
  set M : ℝ → ℝ := fun t => L * (4 ^ q * α ^ q * ee (q - 1) t) with hM
  have hMc : Continuous M :=
    continuous_const.mul (continuous_const.mul (ee_continuous _))
  have hsq : ∀ᵐ t ∂(μT T), ‖(g : ℝ → Ket (Bits a × Bits n)) t‖ ^ 2 ≤ M t ^ 2 := by
    filter_upwards [hb, ae_restrict_mem measurableSet_Icc] with t h hmem
    have h' : ‖(g : ℝ → Ket (Bits a × Bits n)) t‖ ≤ M t :=
      h.trans (mul_le_mul_of_nonneg_left (Bk_le hα.le q hq hαT t hmem) hL0)
    exact pow_le_pow_left₀ (norm_nonneg _) h' 2
  have hI2 : Integrable (fun t => ‖(g : ℝ → Ket (Bits a × Bits n)) t‖ ^ 2) (μT T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hIM : Integrable (fun t => M t ^ 2) (μT T) :=
    ((hMc.pow 2).continuousOn).integrableOn_compact isCompact_Icc
  have h1 : ‖g‖ ^ 2 ≤ ∫ t, M t ^ 2 ∂(μT T) := by
    rw [norm_sq_L2 g]; exact integral_mono_ae hI2 hIM hsq
  have h2 : ∫ t, M t ^ 2 ∂(μT T) = L ^ 2 * (4 ^ q * α ^ q) ^ 2 *
      (T ^ (2 * q - 1) / ((2 * q - 1 : ℝ) * ((q - 1).factorial : ℝ) ^ 2)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    have : (fun t => M t ^ 2) = fun t => (L ^ 2 * (4 ^ q * α ^ q) ^ 2) * (ee (q - 1) t) ^ 2 := by
      funext t; simp only [hM]; ring
    rw [this, intervalIntegral.integral_const_mul, int_ee_sq q hq T]
  have h3 := L1_le hT f
  have hst := stirling_aux q hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hD : 0 < (2 * q - 1 : ℝ) * ((q - 1).factorial : ℝ) ^ 2 := by
    have : (0:ℝ) < 2 * q - 1 := by linarith
    positivity
  have hfin : ‖g‖ ^ 2 ≤ ((4 * Real.exp 1 * α * T / q) ^ q * ‖f‖) ^ 2 := by
    rw [h2] at h1
    refine h1.trans ?_
    set D := (2 * q - 1 : ℝ) * ((q - 1).factorial : ℝ) ^ 2 with hDd
    have hK : 0 ≤ (4 ^ q * α ^ q : ℝ) ^ 2 := sq_nonneg _
    have hTD : 0 ≤ T ^ (2 * q - 1) / D := div_nonneg (pow_nonneg hT.le _) hD.le
    have hTT : T * T ^ (2 * q - 1) = T ^ (2 * q) := by
      rw [← pow_succ']; congr 1; omega
    calc L ^ 2 * (4 ^ q * α ^ q) ^ 2 * (T ^ (2 * q - 1) / D)
        ≤ (T * ‖f‖ ^ 2) * (4 ^ q * α ^ q) ^ 2 * (T ^ (2 * q - 1) / D) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hK) hTD
      _ = ‖f‖ ^ 2 * ((4 * α * T) ^ (2 * q) / D) := by
          have e : (4 * α * T) ^ (2 * q) = (4 ^ q * α ^ q) ^ 2 * T ^ (2 * q) := by ring
          rw [e, ← hTT]
          ring
      _ ≤ ‖f‖ ^ 2 * ((4 * α * T) ^ (2 * q) * Real.exp 1 ^ (2 * q) / (q : ℝ) ^ (2 * q)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have hP : 0 ≤ (4 * α * T) ^ (2 * q) := by positivity
          have hqq : (0:ℝ) < (q : ℝ) ^ (2 * q) := by positivity
          rw [div_le_div_iff₀ hD hqq]
          calc (4 * α * T) ^ (2 * q) * (q : ℝ) ^ (2 * q)
              ≤ (4 * α * T) ^ (2 * q) * (Real.exp 1 ^ (2 * q) * D) :=
                mul_le_mul_of_nonneg_left hst hP
            _ = _ := by ring
      _ = ((4 * Real.exp 1 * α * T / q) ^ q * ‖f‖) ^ 2 := by
          ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hfin
end P12

end P11Aux


namespace L10Aux
open MeasureTheory

lemma prodFTC_R (w : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hw : IntervalIntegrable w volume 0 t) (l : ℝ) :
    ∫ s in (0:ℝ)..t, (l * Real.exp (l * s) * (∫ u in (0:ℝ)..s, w u) + Real.exp (l * s) * w s) =
      Real.exp (l * t) * ∫ u in (0:ℝ)..t, w u := by
  have h0 : (0:ℝ) ∈ Set.uIcc 0 t := by rw [Set.uIcc_of_le ht]; exact ⟨le_rfl, ht⟩
  have hPac : AbsolutelyContinuousOnInterval (fun s => ∫ u in (0:ℝ)..s, w u) 0 t :=
    hw.absolutelyContinuousOnInterval_intervalIntegral h0
  have hEac : AbsolutelyContinuousOnInterval (fun s => Real.exp (l * s)) 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hφ := hEac.fun_mul hPac
  have hFTC := hφ.integral_deriv_eq_sub
  have hder := hw.ae_hasDerivAt_integral
  have hcongr : ∫ s in (0:ℝ)..t, (l * Real.exp (l * s) * (∫ u in (0:ℝ)..s, w u) +
      Real.exp (l * s) * w s) =
      ∫ s in (0:ℝ)..t, deriv (fun s => Real.exp (l * s) * ∫ u in (0:ℝ)..s, w u) s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with s hs hsmem
    have hs' := hs (Set.uIoc_subset_uIcc hsmem) 0 h0
    have he : HasDerivAt (fun s => Real.exp (l * s)) (Real.exp (l * s) * l) s := by
      have := (hasDerivAt_id s).const_mul l
      simpa using this.exp
    have hd : HasDerivAt (fun s => Real.exp (l * s) * ∫ u in (0:ℝ)..s, w u)
        (Real.exp (l * s) * l * (∫ u in (0:ℝ)..s, w u) + Real.exp (l * s) * w s) s := he.mul hs'
    rw [hd.deriv]; ring
  rw [hcongr, hFTC]
  simp

lemma prodFTC2_R (w : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hw : IntervalIntegrable w volume 0 t) (l : ℝ) :
    ∫ s in (0:ℝ)..t, (l * Real.exp (l * s) * (∫ u in (0:ℝ)..s, w u) ^ 2 +
      2 * Real.exp (l * s) * (∫ u in (0:ℝ)..s, w u) * w s) =
      Real.exp (l * t) * (∫ u in (0:ℝ)..t, w u) ^ 2 := by
  have h0 : (0:ℝ) ∈ Set.uIcc 0 t := by rw [Set.uIcc_of_le ht]; exact ⟨le_rfl, ht⟩
  have hPac : AbsolutelyContinuousOnInterval (fun s => ∫ u in (0:ℝ)..s, w u) 0 t :=
    hw.absolutelyContinuousOnInterval_intervalIntegral h0
  have hEac : AbsolutelyContinuousOnInterval (fun s => Real.exp (l * s)) 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hφ := (hEac.fun_mul hPac).fun_mul hPac
  have hFTC := hφ.integral_deriv_eq_sub
  have hder := hw.ae_hasDerivAt_integral
  have hcongr : ∫ s in (0:ℝ)..t, (l * Real.exp (l * s) * (∫ u in (0:ℝ)..s, w u) ^ 2 +
      2 * Real.exp (l * s) * (∫ u in (0:ℝ)..s, w u) * w s) =
      ∫ s in (0:ℝ)..t, deriv (fun s => Real.exp (l * s) * (∫ u in (0:ℝ)..s, w u) *
        ∫ u in (0:ℝ)..s, w u) s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with s hs hsmem
    have hs' := hs (Set.uIoc_subset_uIcc hsmem) 0 h0
    have he : HasDerivAt (fun s => Real.exp (l * s)) (Real.exp (l * s) * l) s := by
      have := (hasDerivAt_id s).const_mul l
      simpa using this.exp
    have hd : HasDerivAt (fun s => Real.exp (l * s) * (∫ u in (0:ℝ)..s, w u) *
        ∫ u in (0:ℝ)..s, w u)
        ((Real.exp (l * s) * l * (∫ u in (0:ℝ)..s, w u) + Real.exp (l * s) * w s) *
          (∫ u in (0:ℝ)..s, w u) + Real.exp (l * s) * (∫ u in (0:ℝ)..s, w u) * w s) s :=
      (he.mul hs').mul hs'
    rw [hd.deriv]; ring
  rw [hcongr, hFTC]
  simp; ring


section Vec
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def reC (i : ι) : EuclideanSpace ℂ ι →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)
noncomputable def imC (i : ι) : EuclideanSpace ℂ ι →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)

lemma reC_apply (i : ι) (x : EuclideanSpace ℂ ι) : reC i x = (x i).re := rfl
lemma imC_apply (i : ι) (x : EuclideanSpace ℂ ι) : imC i x = (x i).im := rfl

lemma ext_reim {x y : EuclideanSpace ℂ ι} (h1 : ∀ i, reC i x = reC i y)
    (h2 : ∀ i, imC i x = imC i y) : x = y := by
  ext i
  apply Complex.ext
  · exact h1 i
  · exact h2 i

lemma clm_int (L : EuclideanSpace ℂ ι →L[ℝ] ℝ) (F : ℝ → EuclideanSpace ℂ ι) (a b : ℝ)
    (hF : IntervalIntegrable F volume a b) :
    L (∫ s in a..b, F s) = ∫ s in a..b, L (F s) := (L.intervalIntegral_comp_comm hF).symm

lemma prim_cont (w : ℝ → EuclideanSpace ℂ ι) (t : ℝ) (ht : 0 ≤ t)
    (hw : IntervalIntegrable w volume 0 t) :
    ContinuousOn (fun s => ∫ u in (0:ℝ)..s, w u) (Set.uIcc 0 t) := by
  have h : IntegrableOn w (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hw
  exact intervalIntegral.continuousOn_primitive_interval h

lemma V1 (w : ℝ → EuclideanSpace ℂ ι) (t : ℝ) (ht : 0 ≤ t)
    (hw : IntervalIntegrable w volume 0 t) (l : ℝ) :
    ∫ s in (0:ℝ)..t, ((l * Real.exp (l * s)) • (∫ u in (0:ℝ)..s, w u) + Real.exp (l * s) • w s) =
      Real.exp (l * t) • ∫ u in (0:ℝ)..t, w u := by
  have hPc := prim_cont w t ht hw
  have hint : IntervalIntegrable (fun s => (l * Real.exp (l * s)) • (∫ u in (0:ℝ)..s, w u) +
      Real.exp (l * s) • w s) volume 0 t := by
    refine IntervalIntegrable.add ?_ ?_
    · exact ContinuousOn.intervalIntegrable
        ((Continuous.continuousOn (f := fun s : ℝ => l * Real.exp (l * s)) (by fun_prop)).smul hPc)
    · exact hw.continuousOn_smul
        (Continuous.continuousOn (f := fun s : ℝ => Real.exp (l * s)) (by fun_prop))
  have key : ∀ L : EuclideanSpace ℂ ι →L[ℝ] ℝ,
      L (∫ s in (0:ℝ)..t, ((l * Real.exp (l * s)) • (∫ u in (0:ℝ)..s, w u) +
        Real.exp (l * s) • w s)) = L (Real.exp (l * t) • ∫ u in (0:ℝ)..t, w u) := by
    intro L
    have hLw : IntervalIntegrable (fun u => L (w u)) volume 0 t := ⟨L.integrable_comp hw.1, L.integrable_comp hw.2⟩
    rw [clm_int L _ 0 t hint, map_smul, clm_int L w 0 t hw, smul_eq_mul]
    rw [← prodFTC_R (fun u => L (w u)) t ht hLw l]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp only [map_add, map_smul, smul_eq_mul]
    rw [clm_int L w 0 s (hw.mono_set (by
      rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le ht]; exact Set.Icc_subset_Icc le_rfl hs.2))]
  exact ext_reim (fun i => key (reC i)) (fun i => key (imC i))

lemma norm_sq_coord (x : EuclideanSpace ℂ ι) :
    ‖x‖ ^ 2 = ∑ i, ((reC i x) ^ 2 + (imC i x) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reC_apply, imC_apply, ← Complex.normSq_add_mul_I, Complex.re_add_im,
    Complex.sq_norm]

lemma re_inner_coord (x y : EuclideanSpace ℂ ι) :
    (inner ℂ x y).re = ∑ i, (reC i x * reC i y + imC i x * imC i y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [reC_apply, imC_apply, Complex.mul_re]
  ring

lemma V2 (w : ℝ → EuclideanSpace ℂ ι) (t : ℝ) (ht : 0 ≤ t)
    (hw : IntervalIntegrable w volume 0 t) (l : ℝ) :
    ∫ s in (0:ℝ)..t, (l * Real.exp (l * s) * ‖∫ u in (0:ℝ)..s, w u‖ ^ 2 +
      2 * Real.exp (l * s) * (inner ℂ (∫ u in (0:ℝ)..s, w u) (w s)).re) =
      Real.exp (l * t) * ‖∫ u in (0:ℝ)..t, w u‖ ^ 2 := by
  have hPc := prim_cont w t ht hw
  have hsub : ∀ s ∈ Set.uIcc (0:ℝ) t, ∀ L : EuclideanSpace ℂ ι →L[ℝ] ℝ,
      L (∫ u in (0:ℝ)..s, w u) = ∫ u in (0:ℝ)..s, L (w u) := by
    intro s hs L
    rw [Set.uIcc_of_le ht] at hs
    exact clm_int L w 0 s (hw.mono_set (by
      rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le ht]; exact Set.Icc_subset_Icc le_rfl hs.2))
  -- termwise integrability
  have hterm : ∀ L : EuclideanSpace ℂ ι →L[ℝ] ℝ,
      IntervalIntegrable (fun s => l * Real.exp (l * s) * (∫ u in (0:ℝ)..s, L (w u)) ^ 2 +
        2 * Real.exp (l * s) * (∫ u in (0:ℝ)..s, L (w u)) * L (w s)) volume 0 t := by
    intro L
    have hLw : IntervalIntegrable (fun u => L (w u)) volume 0 t := ⟨L.integrable_comp hw.1, L.integrable_comp hw.2⟩
    have hc : ContinuousOn (fun s => ∫ u in (0:ℝ)..s, L (w u)) (Set.uIcc 0 t) := by
      have h : IntegrableOn (fun u => L (w u)) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hLw
      exact intervalIntegral.continuousOn_primitive_interval h
    refine IntervalIntegrable.add ?_ ?_
    · exact ContinuousOn.intervalIntegrable
        ((Continuous.continuousOn (f := fun s : ℝ => l * Real.exp (l * s)) (by fun_prop)).mul
          (hc.pow 2))
    · exact hLw.continuousOn_mul
        ((Continuous.continuousOn (f := fun s : ℝ => 2 * Real.exp (l * s)) (by fun_prop)).mul hc)
  have hrw : ∀ s ∈ Set.uIcc (0:ℝ) t,
      l * Real.exp (l * s) * ‖∫ u in (0:ℝ)..s, w u‖ ^ 2 +
        2 * Real.exp (l * s) * (inner ℂ (∫ u in (0:ℝ)..s, w u) (w s)).re =
      ∑ i, ((l * Real.exp (l * s) * (∫ u in (0:ℝ)..s, reC i (w u)) ^ 2 +
          2 * Real.exp (l * s) * (∫ u in (0:ℝ)..s, reC i (w u)) * reC i (w s)) +
        (l * Real.exp (l * s) * (∫ u in (0:ℝ)..s, imC i (w u)) ^ 2 +
          2 * Real.exp (l * s) * (∫ u in (0:ℝ)..s, imC i (w u)) * imC i (w s))) := by
    intro s hs
    rw [norm_sq_coord, re_inner_coord, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsub s hs (reC i), hsub s hs (imC i)]
    ring
  rw [intervalIntegral.integral_congr hrw, intervalIntegral.integral_finsetSum
    (fun i _ => (hterm (reC i)).add (hterm (imC i)))]
  rw [norm_sq_coord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_add (hterm (reC i)) (hterm (imC i)),
    prodFTC2_R _ t ht ⟨(reC i).integrable_comp hw.1, (reC i).integrable_comp hw.2⟩ l,
    prodFTC2_R _ t ht ⟨(imC i).integrable_comp hw.1, (imC i).integrable_comp hw.2⟩ l,
    hsub t (by rw [Set.uIcc_of_le ht]; exact ⟨ht, le_rfl⟩) (reC i),
    hsub t (by rw [Set.uIcc_of_le ht]; exact ⟨ht, le_rfl⟩) (imC i)]
  ring

end Vec
end L10Aux


namespace L10Aux
open TDHamSim.QueryOptimal TDHamSim.OptimalQuery.Continuous MeasureTheory P11Aux
open scoped Matrix

section Main
variable {a n : ℕ} {α T : ℝ}

lemma ancProj_sq' : ancProj a n * ancProj a n = ancProj a n := by
  unfold ancProj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (iota a n)ᴴ, iota_isometry, Matrix.one_mul]

lemma iotaH_proj : (iota a n)ᴴ * ancProj a n = (iota a n)ᴴ := by
  unfold ancProj; rw [← Matrix.mul_assoc, iota_isometry, Matrix.one_mul]

lemma ancProj_herm' : (ancProj a n)ᴴ = ancProj a n := by
  unfold ancProj; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma proj_vfun (f : L2 a n T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    act (ancProj a n) (vfun α (projZero f) t) = vfun α (projZero f) t := by
  unfold vfun
  rw [← actCLM_apply, ← (actCLM (ancProj a n)).intervalIntegral_comp_comm
    (intInt_L2 (projZero f) t ht0 htT (fun s => ((Real.exp (-(α * (t - s))) : ℝ) : ℂ))
      (by fun_prop))]
  apply intervalIntegral.integral_congr_ae
  have h' := (ae_restrict_iff' measurableSet_Icc).mp (proj_ae f)
  filter_upwards [h'] with s hs hmem
  rw [Set.uIoc_of_le ht0] at hmem
  have hs' := hs ⟨hmem.1.le, hmem.2.trans htT⟩
  rw [ContinuousLinearMap.map_smul, actCLM_apply, hs', ← act_mul, ancProj_sq']

lemma C0_eq (hT : 0 < T) (f : L2 a n T) :
    ∫ s in (0:ℝ)..T, ((Real.exp (-(α * (T - s))) : ℝ) : ℂ) •
        act (iota a n)ᴴ ((f : ℝ → Ket (Bits a × Bits n)) s) =
      act (iota a n)ᴴ (vfun α (projZero f) T) := by
  unfold vfun
  rw [← actCLM_apply, ← (actCLM (iota a n)ᴴ).intervalIntegral_comp_comm
    (intInt_L2 (projZero f) T hT.le le_rfl (fun s => ((Real.exp (-(α * (T - s))) : ℝ) : ℂ))
      (by fun_prop))]
  apply intervalIntegral.integral_congr_ae
  have h' := (ae_restrict_iff' measurableSet_Icc).mp (proj_ae f)
  filter_upwards [h'] with s hs hmem
  rw [Set.uIoc_of_le hT.le] at hmem
  have hs' := hs ⟨hmem.1.le, hmem.2⟩
  rw [ContinuousLinearMap.map_smul, actCLM_apply, hs', ← act_mul, iotaH_proj]


lemma exp_sq' (x : ℝ) : Real.exp (-(x)) * Real.exp (-(x)) = Real.exp (-2 * x) := by
  rw [← Real.exp_add]; congr 1; ring

lemma I2 (hT : 0 < T) (f : L2 a n T) :
    ∫ t in (0:ℝ)..T, ((Real.exp (-(α * t)) : ℝ) : ℂ) •
        ((projZero f : ℝ → Ket (Bits a × Bits n)) t -
          ((2 * α : ℝ) : ℂ) • vfun α (projZero f) t) =
      ((Real.exp (-(α * T)) : ℝ) : ℂ) • vfun α (projZero f) T := by
  set v := projZero f with hvdef
  set w : ℝ → Ket (Bits a × Bits n) := fun s => ((Real.exp (α * s) : ℝ) : ℂ) •
    (v : ℝ → Ket (Bits a × Bits n)) s with hw
  have hwi : IntervalIntegrable w volume 0 T :=
    intInt_L2 v T hT.le le_rfl (fun s => ((Real.exp (α * s) : ℝ) : ℂ)) (by fun_prop)
  have h := V1 w T hT.le hwi (-2 * α)
  have hR : ((Real.exp (-(α * T)) : ℝ) : ℂ) • vfun α v T =
      Real.exp (-2 * α * T) • ∫ s in (0:ℝ)..T, w s := by
    rw [vfun_eq, smul_smul, ← Complex.ofReal_mul, exp_sq', Complex.coe_smul]
    congr 2; ring
  rw [hR, ← h]
  apply intervalIntegral.integral_congr
  intro t _
  simp only []
  rw [vfun_eq, ← Complex.coe_smul, ← Complex.coe_smul]
  simp only [hw, smul_sub, smul_smul, ← Complex.ofReal_mul]
  have e1 : Real.exp (-(α * t)) * (2 * α * Real.exp (-(α * t))) =
      -((-2 * α) * Real.exp (-2 * α * t)) := by
    rw [mul_left_comm, exp_sq']; ring_nf
  have e2 : Real.exp (-2 * α * t) * Real.exp (α * t) = Real.exp (-(α * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, Complex.ofReal_neg, neg_smul, sub_neg_eq_add, add_comm]

lemma I1 (hT : 0 < T) (f : L2 a n T) :
    ∫ t in (0:ℝ)..T, (-(2 * α) * ‖vfun α (projZero f) t‖ ^ 2 +
        2 * (inner ℂ (vfun α (projZero f) t) ((projZero f : ℝ → Ket (Bits a × Bits n)) t)).re) =
      ‖vfun α (projZero f) T‖ ^ 2 := by
  set v := projZero f with hvdef
  set w : ℝ → Ket (Bits a × Bits n) := fun s => ((Real.exp (α * s) : ℝ) : ℂ) •
    (v : ℝ → Ket (Bits a × Bits n)) s with hw
  have hwi : IntervalIntegrable w volume 0 T :=
    intInt_L2 v T hT.le le_rfl (fun s => ((Real.exp (α * s) : ℝ) : ℂ)) (by fun_prop)
  have h := V2 w T hT.le hwi (-2 * α)
  have hn : ∀ t, ‖vfun α v t‖ ^ 2 = Real.exp (-2 * α * t) * ‖∫ s in (0:ℝ)..t, w s‖ ^ 2 := by
    intro t
    rw [vfun_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_pow, sq, exp_sq']
    congr 2; ring
  rw [hn T, ← h]
  apply intervalIntegral.integral_congr
  intro t _
  simp only []
  rw [hn t, vfun_eq, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have hin : (inner ℂ (∫ s in (0:ℝ)..t, w s) (w t)).re =
      Real.exp (α * t) * (inner ℂ (∫ s in (0:ℝ)..t, w s) ((v : ℝ → Ket (Bits a × Bits n)) t)).re := by
    simp only [hw]
    rw [inner_smul_right, Complex.re_ofReal_mul]
  rw [hin]
  have e2 : Real.exp (-2 * α * t) * Real.exp (α * t) = Real.exp (-(α * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : -2 * α * Real.exp (-2 * α * t) = -(2 * α) * Real.exp (-2 * α * t) := by ring
  rw [e3, ← e2]
  ring

lemma expand3 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (b F G : V) (α : ℝ) :
    ‖b + Complex.I • F - (2 * Complex.I * (α : ℂ)) • G‖ ^ 2 =
      ‖b‖ ^ 2 + ‖F‖ ^ 2 + 4 * α ^ 2 * ‖G‖ ^ 2 - 2 * (inner ℂ b F).im +
        4 * α * (inner ℂ b G).im - 4 * α * (inner ℂ F G).re := by
  have e1 : ∀ x : V, ‖x‖ ^ 2 = (inner ℂ x x).re := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [e1, e1 b, e1 F, e1 G]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right]
  rw [← inner_conj_symm F b, ← inner_conj_symm G b, ← inner_conj_symm G F]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.sub_im]
  norm_num
  ring

lemma Y_ae (hα : 0 < α) (hT : 0 < T) (ψ : Ket (Bits n)) (f : L2 a n T) :
    ((blockB α T ψ + blockA0 α T f : L2 a n T) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      fun t => ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • act (iota a n) ψ +
        Complex.I • (f : ℝ → Ket (Bits a × Bits n)) t -
          (2 * Complex.I * (α : ℂ)) • vfun α (projZero f) t := by
  have hBc : Continuous (fun t : ℝ => ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) •
      act (iota a n) ψ) := by fun_prop
  have hB : (blockB α T ψ : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      fun t : ℝ => ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • act (iota a n) ψ :=
    ofFun_ae _ (memLp_of_contOn T _ hBc.continuousOn)
  unfold blockA0
  filter_upwards [Lp.coeFn_add (blockB α T ψ) (Complex.I • f - (2 * Complex.I * (α:ℂ)) •
      projZero (volterra α T (projZero f))),
    Lp.coeFn_sub (Complex.I • f) ((2 * Complex.I * (α:ℂ)) • projZero (volterra α T (projZero f))),
    Lp.coeFn_smul Complex.I f,
    Lp.coeFn_smul (2 * Complex.I * (α:ℂ)) (projZero (volterra α T (projZero f))),
    proj_ae (volterra α T (projZero f)), volt_ae hα.le hT (projZero f), hB,
    ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 h4 h5 h6 h7 hmem
  rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6,
    proj_vfun f t hmem.1 hmem.2, h7, add_sub_assoc]

lemma act_proj_iota (ψ : Ket (Bits n)) :
    act (ancProj a n) (act (iota a n) ψ) = act (iota a n) ψ := by
  rw [← act_mul, ancProj_iota]

lemma inner_proj_left (x y : Ket (Bits a × Bits n)) (hx : act (ancProj a n) x = x) :
    inner ℂ x (act (ancProj a n) y) = inner ℂ x y := by
  rw [inner_act, ancProj_herm', hx]

lemma inner_proj_right (x y : Ket (Bits a × Bits n)) (hy : act (ancProj a n) y = y) :
    inner ℂ x y = inner ℂ (act (ancProj a n) x) y := by
  conv_lhs => rw [← hy]
  rw [inner_act, ancProj_herm']

lemma X_eq (hT : 0 < T) (ψ : Ket (Bits n)) (f : L2 a n T) :
    blockD n α T ψ + blockC0 α T f = ((Real.exp (-(α * T)) : ℝ) : ℂ) • ψ +
      (-(Complex.I * (Real.sqrt (2 * α) : ℂ))) • act (iota a n)ᴴ (vfun α (projZero f) T) := by
  unfold blockD blockC0; rw [C0_eq hT f]

lemma X_norm (hα : 0 < α) (hT : 0 < T) (ψ : Ket (Bits n)) (f : L2 a n T) :
    ‖blockD n α T ψ + blockC0 α T f‖ ^ 2 = Real.exp (-2 * α * T) * ‖ψ‖ ^ 2 +
      2 * α * ‖vfun α (projZero f) T‖ ^ 2 + 2 * Real.sqrt (2 * α) * Real.exp (-(α * T)) *
        (inner ℂ (act (iota a n) ψ) (vfun α (projZero f) T)).im := by
  rw [X_eq hT ψ f, @norm_add_sq ℂ, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
  set gT := vfun α (projZero f) T with hgT
  have hP : act (ancProj a n) gT = gT := proj_vfun f T hT.le le_rfl
  have hnorm : ‖act (iota a n)ᴴ gT‖ = ‖gT‖ := by
    conv_rhs => rw [← hP]
    unfold ancProj; rw [act_mul, norm_iota]
  have hin : inner ℂ ψ (act (iota a n)ᴴ gT) = inner ℂ (act (iota a n) ψ) gT := by
    rw [inner_act, Matrix.conjTranspose_conjTranspose]
  rw [hnorm, hin, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hn2 : ‖-(Complex.I * (Real.sqrt (2 * α) : ℂ))‖ = Real.sqrt (2 * α) := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hn2]
  have hs : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
  have he : Real.exp (-(α * T)) ^ 2 = Real.exp (-2 * α * T) := by
    rw [sq, exp_sq']; congr 1; ring
  rw [mul_pow, mul_pow, hs, he]
  simp only [RCLike.re_to_complex, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma int_exp_neg (hα : 0 < α) (T : ℝ) :
    ∫ t in (0:ℝ)..T, 2 * α * Real.exp (-2 * α * t) = 1 - Real.exp (-2 * α * T) := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) T, HasDerivAt (fun t => -Real.exp (-2 * α * t))
      (2 * α * Real.exp (-2 * α * x)) x := by
    intro x _
    have h1 := ((hasDerivAt_id' x).const_mul (-2 * α)).exp
    have h2 : HasDerivAt (fun t => -Real.exp (-2 * α * t))
        (-(Real.exp (-2 * α * x) * (-2 * α * 1))) x := h1.neg
    rw [show 2 * α * Real.exp (-2 * α * x) = -(Real.exp (-2 * α * x) * (-2 * α * 1)) by ring]
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

lemma Y_norm (hα : 0 < α) (hT : 0 < T) (ψ : Ket (Bits n)) (f : L2 a n T) :
    ‖(blockB α T ψ + blockA0 α T f : L2 a n T)‖ ^ 2 =
      (1 - Real.exp (-2 * α * T)) * ‖ψ‖ ^ 2 + ‖f‖ ^ 2 - 2 * α * ‖vfun α (projZero f) T‖ ^ 2 -
        2 * Real.sqrt (2 * α) * Real.exp (-(α * T)) *
          (inner ℂ (act (iota a n) ψ) (vfun α (projZero f) T)).im := by
  set v := projZero f with hvdef
  set u := act (iota a n) ψ with hu
  have hv := proj_ae f
  have hgP : ∀ t ∈ Set.Icc 0 T, act (ancProj a n) (vfun α v t) = vfun α v t :=
    fun t ht => proj_vfun f t ht.1 ht.2
  have huP : act (ancProj a n) u = u := act_proj_iota ψ
  have hpt : ∀ᵐ t ∂(μT T),
      ‖((blockB α T ψ + blockA0 α T f : L2 a n T) : ℝ → Ket (Bits a × Bits n)) t‖ ^ 2 =
      2 * α * Real.exp (-2 * α * t) * ‖ψ‖ ^ 2 + ‖(f : ℝ → Ket (Bits a × Bits n)) t‖ ^ 2 +
        (-(2 * Real.sqrt (2 * α))) * (inner ℂ u (((Real.exp (-(α * t)) : ℝ) : ℂ) •
          ((v : ℝ → Ket (Bits a × Bits n)) t - ((2 * α : ℝ) : ℂ) • vfun α v t))).im +
        (-(2 * α)) * (-(2 * α) * ‖vfun α v t‖ ^ 2 +
          2 * (inner ℂ (vfun α v t) ((v : ℝ → Ket (Bits a × Bits n)) t)).re) := by
    filter_upwards [Y_ae hα hT ψ f, hv, ae_restrict_mem measurableSet_Icc] with t h1 h2 hmem
    rw [h1, expand3]
    have e0 : ‖(((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • u)‖ ^ 2 =
        2 * α * Real.exp (-2 * α * t) * ‖ψ‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hu,
        norm_iota, mul_pow, mul_pow, Real.sq_sqrt (by linarith), sq (Real.exp _), exp_sq']
      congr 2; ring
    have e1 : inner ℂ (((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • u)
        ((f : ℝ → Ket (Bits a × Bits n)) t) =
        ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) *
          inner ℂ u ((v : ℝ → Ket (Bits a × Bits n)) t) := by
      rw [inner_smul_left, Complex.conj_ofReal, h2, inner_proj_left _ _ huP]
    have e2 : inner ℂ (((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • u) (vfun α v t) =
        ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) * inner ℂ u (vfun α v t) := by
      rw [inner_smul_left, Complex.conj_ofReal]
    have e3 : (inner ℂ ((f : ℝ → Ket (Bits a × Bits n)) t) (vfun α v t)).re =
        (inner ℂ (vfun α v t) ((v : ℝ → Ket (Bits a × Bits n)) t)).re := by
      rw [inner_proj_right _ _ (hgP t hmem), ← h2, ← inner_conj_symm, Complex.conj_re]
    have e4 : inner ℂ u (((Real.exp (-(α * t)) : ℝ) : ℂ) •
        ((v : ℝ → Ket (Bits a × Bits n)) t - ((2 * α : ℝ) : ℂ) • vfun α v t)) =
        ((Real.exp (-(α * t)) : ℝ) : ℂ) * (inner ℂ u ((v : ℝ → Ket (Bits a × Bits n)) t) -
          ((2 * α : ℝ) : ℂ) * inner ℂ u (vfun α v t)) := by
      rw [inner_smul_right, inner_sub_right, inner_smul_right]
    rw [e0, e1, e2, e3, e4]
    simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.mul_re, Complex.sub_re]
    ring
  rw [norm_sq_L2, integral_congr_ae hpt, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT.le]
  -- integrability of the four pieces
  have hgc : ContinuousOn (vfun α v) (Set.Icc 0 T) := vfun_continuousOn α v hT
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hvI : IntervalIntegrable (fun t => (v : ℝ → Ket (Bits a × Bits n)) t) volume 0 T := by
    have := intInt_L2 v T hT.le le_rfl (fun _ => (1 : ℂ)) continuous_const
    simpa using this
  have hI1 : IntervalIntegrable (fun t => 2 * α * Real.exp (-2 * α * t) * ‖ψ‖ ^ 2) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hI2 : IntervalIntegrable (fun t => ‖(f : ℝ → Ket (Bits a × Bits n)) t‖ ^ 2) volume 0 T := by
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    exact h
  set Φ : ℝ → Ket (Bits a × Bits n) := fun t => ((Real.exp (-(α * t)) : ℝ) : ℂ) •
    ((v : ℝ → Ket (Bits a × Bits n)) t - ((2 * α : ℝ) : ℂ) • vfun α v t) with hΦ
  have hΦI : IntervalIntegrable Φ volume 0 T := by
    have h1 := intInt_L2 v T hT.le le_rfl (fun t => ((Real.exp (-(α * t)) : ℝ) : ℂ)) (by fun_prop)
    have h2 : IntervalIntegrable (fun t => ((Real.exp (-(α * t)) : ℝ) : ℂ) •
        (((2 * α : ℝ) : ℂ) • vfun α v t)) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT.le]
      have hc2 : ContinuousOn (fun t => ((2 * α : ℝ) : ℂ) • vfun α v t) (Set.Icc 0 T) :=
        hgc.const_smul (((2 * α : ℝ) : ℂ))
      have hc1 : ContinuousOn (fun t : ℝ => ((Real.exp (-(α * t)) : ℝ) : ℂ)) (Set.Icc 0 T) :=
        Continuous.continuousOn (by fun_prop)
      exact hc1.smul hc2
    have := h1.sub h2
    refine this.congr fun t _ => ?_
    simp only [hΦ, smul_sub]
  set L : Ket (Bits a × Bits n) →L[ℝ] ℝ :=
    Complex.imCLM.comp ((innerSL ℂ u).restrictScalars ℝ) with hL
  have hLap : ∀ x, L x = (inner ℂ u x).im := fun x => rfl
  have hI3 : IntervalIntegrable (fun t => (-(2 * Real.sqrt (2 * α))) * (inner ℂ u (Φ t)).im)
      volume 0 T := by
    have := (⟨L.integrable_comp hΦI.1, L.integrable_comp hΦI.2⟩ :
      IntervalIntegrable (fun t => L (Φ t)) volume 0 T)
    exact IntervalIntegrable.const_mul this _
  have hI4 : IntervalIntegrable (fun t => (-(2 * α)) * (-(2 * α) * ‖vfun α v t‖ ^ 2 +
      2 * (inner ℂ (vfun α v t) ((v : ℝ → Ket (Bits a × Bits n)) t)).re)) volume 0 T := by
    refine IntervalIntegrable.const_mul ?_ _
    refine IntervalIntegrable.add ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT.le]
      exact continuousOn_const.mul (hgc.norm.pow 2)
    · refine IntervalIntegrable.const_mul ?_ _
      refine IntervalIntegrable.mono_fun' (g := fun t => Cg * ‖(v : ℝ → Ket (Bits a × Bits n)) t‖)
        (hvI.norm.const_mul Cg) ?_ ?_
      · have hgm : AEStronglyMeasurable (vfun α v) (volume.restrict (Set.uIoc 0 T)) := by
          rw [Set.uIoc_of_le hT.le]
          exact (hgc.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
        have hvm : AEStronglyMeasurable (fun t => (v : ℝ → Ket (Bits a × Bits n)) t)
            (volume.restrict (Set.uIoc 0 T)) := hvI.def'.aestronglyMeasurable
        exact Complex.continuous_re.comp_aestronglyMeasurable (hgm.inner hvm)
      · rw [Set.uIoc_of_le hT.le]
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
        have hb := hCg t ⟨ht.1.le, ht.2⟩
        calc ‖(inner ℂ (vfun α v t) ((v : ℝ → Ket (Bits a × Bits n)) t)).re‖
            ≤ ‖inner ℂ (vfun α v t) ((v : ℝ → Ket (Bits a × Bits n)) t)‖ := by
              rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
          _ ≤ ‖vfun α v t‖ * ‖(v : ℝ → Ket (Bits a × Bits n)) t‖ := norm_inner_le_norm _ _
          _ ≤ Cg * ‖(v : ℝ → Ket (Bits a × Bits n)) t‖ :=
              mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  rw [intervalIntegral.integral_add ((hI1.add hI2).add hI3) hI4,
    intervalIntegral.integral_add (hI1.add hI2) hI3, intervalIntegral.integral_add hI1 hI2]
  have hI1' := I1 (α := α) hT f
  rw [← hvdef] at hI1'
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI1']
  have h3 : ∫ t in (0:ℝ)..T, (inner ℂ u (Φ t)).im =
      Real.exp (-(α * T)) * (inner ℂ u (vfun α v T)).im := by
    have := (L.intervalIntegral_comp_comm hΦI)
    simp only [hLap] at this
    have hI2' := I2 (α := α) hT f
    rw [← hvdef] at hI2'
    rw [this, hΦ, hI2', inner_smul_right, Complex.im_ofReal_mul]
  rw [h3]
  have h1 : ∫ t in (0:ℝ)..T, 2 * α * Real.exp (-2 * α * t) * ‖ψ‖ ^ 2 =
      (1 - Real.exp (-2 * α * T)) * ‖ψ‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, int_exp_neg hα T]
  rw [h1]
  have h2 : ∫ t in (0:ℝ)..T, ‖(f : ℝ → Ket (Bits a × Bits n)) t‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_L2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
  rw [h2]
  ring

lemma iso (hα : 0 < α) (hT : 0 < T) (ψ : Ket (Bits n)) (f : L2 a n T) :
    ‖blockD n α T ψ + blockC0 α T f‖ ^ 2 + ‖(blockB α T ψ + blockA0 α T f : L2 a n T)‖ ^ 2 =
      ‖ψ‖ ^ 2 + ‖f‖ ^ 2 := by
  rw [X_norm hα hT ψ f, Y_norm hα hT ψ f]; ring

lemma vfun_add (f g : L2 a n T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    vfun α (f + g) t = vfun α f t + vfun α g t := by
  unfold vfun
  rw [← intervalIntegral.integral_add
    (intInt_L2 f t ht0 htT (fun s => ((Real.exp (-(α * (t - s))) : ℝ) : ℂ)) (by fun_prop))
    (intInt_L2 g t ht0 htT (fun s => ((Real.exp (-(α * (t - s))) : ℝ) : ℂ)) (by fun_prop))]
  rw [int_congr' _ _ (Lp.coeFn_add f g) t ht0 htT]
  congr 1; funext s; rw [Pi.add_apply, smul_add]

lemma vfun_smul (c : ℂ) (f : L2 a n T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    vfun α (c • f) t = c • vfun α f t := by
  unfold vfun
  rw [← intervalIntegral.integral_smul, int_congr' _ _ (Lp.coeFn_smul c f) t ht0 htT]
  congr 1; funext s; rw [Pi.smul_apply, smul_comm]

lemma blockB_add (ψ φ : Ket (Bits n)) :
    (blockB α T (ψ + φ) : L2 a n T) = blockB α T ψ + blockB α T φ := by
  have hc : ∀ χ : Ket (Bits n), Continuous (fun t : ℝ =>
      ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • act (iota a n) χ) := fun χ => by
    fun_prop
  have hB : ∀ χ : Ket (Bits n), (blockB α T χ : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      fun t : ℝ => ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • act (iota a n) χ :=
    fun χ => ofFun_ae _ (memLp_of_contOn T _ (hc χ).continuousOn)
  apply Lp.ext
  filter_upwards [hB (ψ + φ), hB ψ, hB φ, Lp.coeFn_add (blockB α T ψ) (blockB α T φ)]
    with t h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, act_vadd, smul_add]

lemma blockB_smul (c : ℂ) (ψ : Ket (Bits n)) :
    (blockB α T (c • ψ) : L2 a n T) = c • blockB α T ψ := by
  have hc : ∀ χ : Ket (Bits n), Continuous (fun t : ℝ =>
      ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • act (iota a n) χ) := fun χ => by
    fun_prop
  have hB : ∀ χ : Ket (Bits n), (blockB α T χ : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      fun t : ℝ => ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • act (iota a n) χ :=
    fun χ => ofFun_ae _ (memLp_of_contOn T _ (hc χ).continuousOn)
  apply Lp.ext
  filter_upwards [hB (c • ψ), hB ψ, Lp.coeFn_smul c (blockB α T ψ)] with t h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, act_vsmul, smul_comm]

lemma blockC0_add (hT : 0 < T) (f g : L2 a n T) :
    blockC0 α T (f + g) = blockC0 α T f + blockC0 α T g := by
  unfold blockC0
  rw [C0_eq hT, C0_eq hT, C0_eq hT, projZero_add, vfun_add _ _ T hT.le le_rfl, act_vadd, smul_add]

lemma blockC0_smul (hT : 0 < T) (c : ℂ) (f : L2 a n T) :
    blockC0 α T (c • f) = c • blockC0 α T f := by
  unfold blockC0
  rw [C0_eq hT, C0_eq hT, projZero_smul, vfun_smul _ _ T hT.le le_rfl, act_vsmul, smul_comm]

lemma blockA0_add (hα : 0 < α) (hT : 0 < T) (f g : L2 a n T) :
    blockA0 α T (f + g) = blockA0 α T f + blockA0 α T g := by
  unfold blockA0
  rw [projZero_add, volterra_add hα.le hT, projZero_add]
  rw [smul_add, smul_add]; abel

lemma blockA0_smul (hα : 0 < α) (hT : 0 < T) (c : ℂ) (f : L2 a n T) :
    blockA0 α T (c • f) = c • blockA0 α T f := by
  unfold blockA0
  rw [projZero_smul, volterra_smul hα.le hT, projZero_smul, smul_sub, smul_comm Complex.I c f,
    smul_comm (2 * Complex.I * (α : ℂ)) c]

noncomputable def Rlin (hα : 0 < α) (hT : 0 < T) :
    WithLp 2 (Ket (Bits n) × L2 a n T) →ₗ[ℂ] WithLp 2 (Ket (Bits n) × L2 a n T) where
  toFun x := WithLp.toLp 2 (contR a n α T (WithLp.ofLp x))
  map_add' x y := by
    simp only [WithLp.ofLp_add]
    rw [← WithLp.toLp_add]
    congr 1
    unfold contR
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    unfold blockD
    rw [blockC0_add hT, blockB_add, blockA0_add hα hT, smul_add]
    congr 1 <;> abel
  map_smul' c x := by
    simp only [WithLp.ofLp_smul, RingHom.id_apply]
    rw [← WithLp.toLp_smul]
    congr 1
    unfold contR
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk]
    unfold blockD
    rw [blockC0_smul hT, blockB_smul, blockA0_smul hα hT, smul_add, smul_add, smul_comm c]

lemma Rlin_norm (hα : 0 < α) (hT : 0 < T) (x : WithLp 2 (Ket (Bits n) × L2 a n T)) :
    ‖Rlin hα hT x‖ = ‖x‖ := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (Rlin hα hT x)
  have h2 := WithLp.prod_norm_sq_eq_of_L2 x
  have h3 := iso hα hT (WithLp.ofLp x).1 (WithLp.ofLp x).2
  have h4 : ‖Rlin hα hT x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [h1, h2]
    exact h3
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h4

lemma vfun_sub (f g : L2 a n T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    vfun α (f - g) t = vfun α f t - vfun α g t := by
  rw [sub_eq_add_neg, vfun_add _ _ t ht0 htT, ← neg_one_smul ℂ g, vfun_smul _ _ t ht0 htT,
    neg_one_smul, ← sub_eq_add_neg]

lemma S1 (hα : 0 < α) (hT : 0 < T) (r : L2 a n T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ((2 * α : ℝ) : ℂ) • vfun α (ofFun (vfun (-α) r) : L2 a n T) t =
      vfun (-α) r t - vfun α r t := by
  have hK : ((ofFun (vfun (-α) r) : L2 a n T) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      vfun (-α) r := ofFun_ae _ (memLp_of_contOn T _ (vfun_continuousOn (-α) r hT))
  set w : ℝ → Ket (Bits a × Bits n) := fun u => ((Real.exp (-α * u) : ℝ) : ℂ) •
    (r : ℝ → Ket (Bits a × Bits n)) u with hw
  have hwi : IntervalIntegrable w volume 0 t :=
    intInt_L2 r t ht0 htT (fun u => ((Real.exp (-α * u) : ℝ) : ℂ)) (by fun_prop)
  have hV := V1 w t ht0 hwi (2 * α)
  set P : ℝ → Ket (Bits a × Bits n) := fun s => ∫ u in (0:ℝ)..s, w u with hP
  have hvm : ∀ s, vfun (-α) r s = ((Real.exp (α * s) : ℝ) : ℂ) • P s := by
    intro s; rw [vfun_eq]; congr 2; ring_nf
  have hPc : ContinuousOn P (Set.uIcc 0 t) := prim_cont w t ht0 hwi
  have hA : IntervalIntegrable (fun s => (2 * α * Real.exp (2 * α * s)) • P s) volume 0 t :=
    ContinuousOn.intervalIntegrable
      ((Continuous.continuousOn (f := fun s : ℝ => 2 * α * Real.exp (2 * α * s))
        (by fun_prop)).smul hPc)
  have hB : IntervalIntegrable (fun s => Real.exp (2 * α * s) • w s) volume 0 t :=
    hwi.continuousOn_smul (Continuous.continuousOn (f := fun s : ℝ => Real.exp (2 * α * s))
      (by fun_prop))
  rw [intervalIntegral.integral_add hA hB] at hV
  have hQ : ∫ s in (0:ℝ)..t, Real.exp (2 * α * s) • w s =
      ∫ s in (0:ℝ)..t, ((Real.exp (α * s) : ℝ) : ℂ) • (r : ℝ → Ket (Bits a × Bits n)) s := by
    congr 1; funext s
    rw [hw, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  rw [hQ] at hV
  -- LHS
  have hL : vfun α (ofFun (vfun (-α) r) : L2 a n T) t =
      ((Real.exp (-(α * t)) : ℝ) : ℂ) • ∫ s in (0:ℝ)..t, Real.exp (2 * α * s) • P s := by
    have e : vfun α (ofFun (vfun (-α) r) : L2 a n T) t = ∫ s in (0:ℝ)..t,
        ((Real.exp (-(α * (t - s))) : ℝ) : ℂ) •
          ((ofFun (vfun (-α) r) : L2 a n T) : ℝ → Ket (Bits a × Bits n)) s := rfl
    rw [e, int_congr' _ _ hK t ht0 htT, ← intervalIntegral.integral_smul]
    congr 1; funext s
    rw [hvm s, smul_smul, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 3; ring
  rw [hL, vfun_eq α r t, hvm t, smul_smul]
  have h2 : ∫ s in (0:ℝ)..t, Real.exp (2 * α * s) • P s =
      (1 / (2 * α)) • ∫ s in (0:ℝ)..t, (2 * α * Real.exp (2 * α * s)) • P s := by
    rw [← intervalIntegral.integral_smul]
    congr 1; funext s
    rw [smul_smul]; congr 1; field_simp
  have h3 : ∫ s in (0:ℝ)..t, (2 * α * Real.exp (2 * α * s)) • P s =
      Real.exp (2 * α * t) • P t - ∫ s in (0:ℝ)..t,
        ((Real.exp (α * s) : ℝ) : ℂ) • (r : ℝ → Ket (Bits a × Bits n)) s := by
    rw [← hV]; abel
  rw [h2, h3]
  have hα2 : α ≠ 0 := hα.ne'
  have r1 : 2 * α * Real.exp (-(α * t)) * (1 / (2 * α)) * Real.exp (2 * α * t) =
      Real.exp (α * t) := by
    have : Real.exp (-(α * t)) * Real.exp (2 * α * t) = Real.exp (α * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2a : 2 * α * (1 / (2 * α)) = 1 := by field_simp
    calc 2 * α * Real.exp (-(α * t)) * (1 / (2 * α)) * Real.exp (2 * α * t)
        = (2 * α * (1 / (2 * α))) * (Real.exp (-(α * t)) * Real.exp (2 * α * t)) := by ring
      _ = Real.exp (α * t) := by rw [h2a, this, one_mul]
  have r2 : 2 * α * Real.exp (-(α * t)) * (1 / (2 * α)) = Real.exp (-(α * t)) := by
    have h2a : 2 * α * (1 / (2 * α)) = 1 := by field_simp
    calc 2 * α * Real.exp (-(α * t)) * (1 / (2 * α))
        = (2 * α * (1 / (2 * α))) * Real.exp (-(α * t)) := by ring
      _ = Real.exp (-(α * t)) := by rw [h2a, one_mul]
  simp only [← Complex.coe_smul, smul_sub, smul_smul]
  match_scalars
  · have := congrArg (fun x : ℝ => (x : ℂ)) r1
    push_cast at this
    linear_combination this
  · have := congrArg (fun x : ℝ => (x : ℂ)) r2
    push_cast at this
    linear_combination -this


lemma blockB_ae (ψ : Ket (Bits n)) :
    (blockB α T ψ : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      fun t : ℝ => ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • act (iota a n) ψ := by
  have hc : Continuous (fun t : ℝ =>
      ((Real.sqrt (2 * α) * Real.exp (-(α * t)) : ℝ) : ℂ) • act (iota a n) ψ) := by fun_prop
  exact ofFun_ae _ (memLp_of_contOn T _ hc.continuousOn)

lemma projZero_idem (f : L2 a n T) : projZero (projZero f) = projZero f := by
  apply Lp.ext
  filter_upwards [proj_ae (projZero f), proj_ae f] with t h1 h2
  rw [h1, h2, ← act_mul, ancProj_sq']

lemma projZero_blockB (ψ : Ket (Bits n)) :
    projZero (blockB α T ψ : L2 a n T) = blockB α T ψ := by
  apply Lp.ext
  filter_upwards [proj_ae (blockB α T ψ : L2 a n T), blockB_ae (a := a) (α := α) (T := T) ψ]
    with t h1 h2
  rw [h1, h2, act_vsmul, act_proj_iota]

lemma projZero_K (hT : 0 < T) (r : L2 a n T) (hr : projZero r = r) :
    projZero (ofFun (vfun (-α) r) : L2 a n T) = ofFun (vfun (-α) r) := by
  apply Lp.ext
  have hK : ((ofFun (vfun (-α) r) : L2 a n T) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      vfun (-α) r := ofFun_ae _ (memLp_of_contOn T _ (vfun_continuousOn (-α) r hT))
  filter_upwards [proj_ae (ofFun (vfun (-α) r) : L2 a n T), hK, ae_restrict_mem measurableSet_Icc]
    with t h1 h2 hmem
  rw [h1, h2]
  have := proj_vfun (α := -α) r t hmem.1 hmem.2
  rw [hr] at this
  exact this

lemma volterra_K (hα : 0 < α) (hT : 0 < T) (r : L2 a n T) :
    ((2 * α : ℝ) : ℂ) • volterra α T (ofFun (vfun (-α) r) : L2 a n T) =
      (ofFun (vfun (-α) r) : L2 a n T) - volterra α T r := by
  apply Lp.ext
  have hK : ((ofFun (vfun (-α) r) : L2 a n T) : ℝ → Ket (Bits a × Bits n)) =ᵐ[μT T]
      vfun (-α) r := ofFun_ae _ (memLp_of_contOn T _ (vfun_continuousOn (-α) r hT))
  filter_upwards [Lp.coeFn_smul (((2 * α : ℝ) : ℂ)) (volterra α T (ofFun (vfun (-α) r) : L2 a n T)),
    volt_ae hα.le hT (ofFun (vfun (-α) r) : L2 a n T),
    Lp.coeFn_sub (ofFun (vfun (-α) r) : L2 a n T) (volterra α T r), hK, volt_ae hα.le hT r,
    ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 h4 h5 hmem
  rw [h1, Pi.smul_apply, h2, h3, Pi.sub_apply, h4, h5]
  exact S1 hα hT r t hmem.1 hmem.2

lemma vfun_blockB (hα : 0 < α) (hT : 0 < T) (ψ : Ket (Bits n)) :
    vfun (-α) (blockB α T ψ : L2 a n T) T =
      ((Real.sqrt (2 * α) * Real.exp (α * T) * ((1 - Real.exp (-2 * α * T)) / (2 * α)) : ℝ) : ℂ) •
        act (iota a n) ψ := by
  have e : vfun (-α) (blockB α T ψ : L2 a n T) T = ∫ s in (0:ℝ)..T,
      ((Real.exp (-(-α * (T - s))) : ℝ) : ℂ) •
        ((blockB α T ψ : L2 a n T) : ℝ → Ket (Bits a × Bits n)) s := rfl
  rw [e, int_congr' _ _ (blockB_ae (a := a) (α := α) (T := T) ψ) T hT.le le_rfl]
  have e2 : ∀ s : ℝ, ((Real.exp (-(-α * (T - s))) : ℝ) : ℂ) •
      (((Real.sqrt (2 * α) * Real.exp (-(α * s)) : ℝ) : ℂ) • act (iota a n) ψ) =
      ((Real.sqrt (2 * α) * Real.exp (α * T) / (2 * α) * (2 * α * Real.exp (-2 * α * s)) : ℝ) : ℂ) •
        act (iota a n) ψ := by
    intro s
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    have hα2 : α ≠ 0 := hα.ne'
    have : Real.exp (-(-α * (T - s))) * Real.exp (-(α * s)) =
        Real.exp (α * T) * Real.exp (-2 * α * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2a : (2 * α) ≠ 0 := by positivity
    calc Real.exp (-(-α * (T - s))) * (Real.sqrt (2 * α) * Real.exp (-(α * s)))
        = Real.sqrt (2 * α) * (Real.exp (-(-α * (T - s))) * Real.exp (-(α * s))) := by ring
      _ = Real.sqrt (2 * α) * (Real.exp (α * T) * Real.exp (-2 * α * s)) := by rw [this]
      _ = Real.sqrt (2 * α) * Real.exp (α * T) / (2 * α) * (2 * α * Real.exp (-2 * α * s)) := by
          field_simp
  simp_rw [e2]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, int_exp_neg hα T]
  congr 2
  ring

lemma contR_surj (hα : 0 < α) (hT : 0 < T) (d : Ket (Bits n)) (h : L2 a n T) :
    ∃ p : Ket (Bits n) × L2 a n T, contR a n α T p = (d, h) := by
  set h₀ := projZero h with hh₀
  set kT := vfun (-α) h₀ T with hkT
  set ψ : Ket (Bits n) := ((Real.exp (-(α * T)) : ℝ) : ℂ) •
    (d + ((Real.sqrt (2 * α) : ℝ) : ℂ) • act (iota a n)ᴴ kT) with hψ
  set r : L2 a n T := (-Complex.I) • (h₀ - blockB α T ψ) with hr
  set K : L2 a n T := ofFun (vfun (-α) r) with hK
  set f : L2 a n T := r + ((2 * α : ℝ) : ℂ) • K + (-Complex.I) • (h - h₀) with hf
  refine ⟨(ψ, f), ?_⟩
  clear_value f K r ψ kT h₀
  have hPr : projZero r = r := by
    rw [hr, projZero_smul, projZero_sub, hh₀, projZero_idem, projZero_blockB]
  have hPK : projZero K = K := by rw [hK]; exact projZero_K hT r hPr
  have hP1 : projZero (h - h₀) = 0 := by rw [projZero_sub, hh₀, projZero_idem, sub_self]
  have hPf : projZero f = r + ((2 * α : ℝ) : ℂ) • K := by
    rw [hf, projZero_add, projZero_add, projZero_smul, projZero_smul, hPr, hPK, hP1, smul_zero,
      add_zero]
  have hVf : volterra α T (projZero f) = K := by
    rw [hPf, volterra_add hα.le hT, volterra_smul hα.le hT, hK, volterra_K hα hT r]; abel
  have hvT : vfun α (projZero f) T = vfun (-α) r T := by
    rw [hPf, vfun_add _ _ T hT.le le_rfl, vfun_smul _ _ T hT.le le_rfl, hK,
      S1 hα hT r T hT.le le_rfl]
    abel
  set c : ℝ := Real.sqrt (2 * α) * Real.exp (α * T) * ((1 - Real.exp (-2 * α * T)) / (2 * α))
    with hc
  have hrT : vfun (-α) r T = (-Complex.I) • (kT - (c : ℂ) • act (iota a n) ψ) := by
    rw [hr, vfun_smul _ _ T hT.le le_rfl, vfun_sub _ _ T hT.le le_rfl, vfun_blockB hα hT ψ,
      hkT, hc]
  unfold contR
  refine Prod.ext ?_ ?_
  · simp only []
    rw [X_eq hT ψ f, hvT, hrT, act_vsmul, act_vsub, act_vsmul, ← act_mul, iota_isometry, act_one]
    have hs : Real.sqrt (2 * α) * Real.sqrt (2 * α) = 2 * α := Real.mul_self_sqrt (by linarith)
    have hsc : Real.sqrt (2 * α) * c = Real.exp (α * T) - Real.exp (-(α * T)) := by
      rw [hc]
      have he : Real.exp (α * T) * Real.exp (-2 * α * T) = Real.exp (-(α * T)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2a : (2 * α) ≠ 0 := by positivity
      calc Real.sqrt (2 * α) * (Real.sqrt (2 * α) * Real.exp (α * T) *
            ((1 - Real.exp (-2 * α * T)) / (2 * α)))
          = (Real.sqrt (2 * α) * Real.sqrt (2 * α)) / (2 * α) *
              (Real.exp (α * T) - Real.exp (α * T) * Real.exp (-2 * α * T)) := by ring
        _ = _ := by rw [hs, he, div_self h2a, one_mul]
    have hee : Real.exp (α * T) * Real.exp (-(α * T)) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : ((Real.sqrt (2 * α) : ℝ) : ℂ) * (c : ℂ) =
        Complex.exp (↑α * ↑T) - Complex.exp (-(↑α * ↑T)) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hsc
      push_cast at this; exact this
    have h2 : Complex.exp (↑α * ↑T) * Complex.exp (-(↑α * ↑T)) = 1 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hee
      push_cast at this; exact this
    rw [hψ]
    match_scalars
    · push_cast
      linear_combination (-(((Real.sqrt (2 * α) : ℝ) : ℂ) * (c : ℂ) *
        Complex.exp (-(↑α * ↑T)))) * Complex.I_sq + Complex.exp (-(↑α * ↑T)) * h1 + h2
    · push_cast
      linear_combination ((((Real.sqrt (2 * α) : ℝ) : ℂ)) - (((Real.sqrt (2 * α) : ℝ) : ℂ)) *
        (((Real.sqrt (2 * α) : ℝ) : ℂ) * (c : ℂ)) * Complex.exp (-(↑α * ↑T))) * Complex.I_sq +
        ((((Real.sqrt (2 * α) : ℝ) : ℂ)) * Complex.exp (-(↑α * ↑T))) * h1 +
        (((Real.sqrt (2 * α) : ℝ) : ℂ)) * h2
  · simp only []
    unfold blockA0
    rw [hVf, hPK, hf, hr]
    match_scalars
    · linear_combination Complex.I_sq
    · ring
    · ring
    · linear_combination (-1 : ℂ) * Complex.I_sq

end Main

end L10Aux


namespace E77Aux
open TDHamSim.OptimalQuery

section Reuse
variable {E P : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup P] [Module ℂ P]

lemma foldl_key {X : Type} (L : List (X → X)) (acc : X → X) :
    L.foldl (fun acc T => T ∘ acc) acc = (L.foldl (fun acc T => T ∘ acc) id) ∘ acc := by
  induction L generalizing acc with
  | nil => rfl
  | cons T L ihL =>
    simp only [List.foldl_cons]
    rw [ihL (T ∘ acc), ihL (T ∘ id)]
    rfl

lemma foldl_comp {X : Type} : ∀ {N : ℕ} (g : Fin N → X → X) (σ : ℕ → X),
    (∀ m (hm : m < N), g ⟨m, hm⟩ (σ m) = σ (m + 1)) →
    (List.ofFn g).foldl (fun acc T => T ∘ acc) id (σ 0) = σ N := by
  intro N
  induction N with
  | zero => intro g σ _; simp
  | succ N ih =>
    intro g σ h
    rw [List.ofFn_succ, List.foldl_cons, foldl_key]
    simp only [Function.comp_apply, id]
    have h0 := h 0 (Nat.succ_pos _)
    rw [show (0 : Fin (N + 1)) = ⟨0, Nat.succ_pos _⟩ from rfl, h0]
    exact ih (fun i => g i.succ) (fun m => σ (m + 1)) (fun m hm => h (m + 1) (by omega))

/-- the sequences of the reuse recursion -/
noncomputable def xs (Sc : E × P → E × P) (O : P → P) (c : ℂ) (ψ : E) : ℕ → P
  | 0 => 0
  | m + 1 => (Sc (c • ψ, O (xs Sc O c ψ m))).2

noncomputable def ys (Sc : E × P → E × P) (O : P → P) (c : ℂ) (ψ : E) (m : ℕ) : E :=
  (Sc (c • ψ, O (xs Sc O c ψ m))).1

noncomputable def σst (N : ℕ) (Sc : E × P → E × P) (O : P → P) (c : ℂ) (ψ : E) (m : ℕ) :
    ReuseState N E P :=
  fun k => (if k.val < m then ys Sc O c ψ k.val else c • ψ,
    if k.val = m % N then xs Sc O c ψ m else 0)

lemma step (N : ℕ) [NeZero N] (Sc : E × P → E × P) (O : P → P) (hO : O 0 = 0) (c : ℂ) (ψ : E)
    (m : ℕ) (hm : m < N) :
    reuseCall Sc O ⟨m, hm⟩ (σst N Sc O c ψ m) = σst N Sc O c ψ (m + 1) := by
  funext k
  simp only [reuseCall, Function.comp_apply, shiftTilde, updateAt, queryAll, σst]
  refine Prod.ext ?_ ?_
  · simp only []
    by_cases hk : k = ⟨m, hm⟩
    · subst hk
      simp [Nat.mod_eq_of_lt hm, ys]
    · rw [if_neg hk]
      dsimp only
      have : k.val ≠ m := fun h => hk (Fin.ext h)
      by_cases hlt : k.val < m
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  · simp only []
    set j := (finRotate N).symm k with hj
    have hjv : (j.val + 1) % N = k.val := by
      have : finRotate N j = k := by rw [hj]; simp
      rw [← this]
      rcases N with _ | N
      · exact absurd rfl (NeZero.ne 0)
      · rw [coe_finRotate]
        split_ifs with h
        · rw [h, Fin.val_last, Nat.mod_self]
        · have := j.isLt
          have hne : j.val ≠ N := fun h' => h (Fin.ext h')
          rw [Nat.mod_eq_of_lt (by omega)]
    by_cases hjm : j = ⟨m, hm⟩
    · rw [if_pos hjm]
      have hjv' : j.val = m := by rw [hjm]
      rw [if_neg (by omega), if_pos (by rw [Nat.mod_eq_of_lt hm]; exact hjv'),
        if_pos (by rw [← hjv, hjv'])]
      rfl
    · rw [if_neg hjm]
      have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
      dsimp only
      rw [Nat.mod_eq_of_lt hm, if_neg hne, hO]
      rw [if_neg]
      intro h
      apply hne
      have h1 : (m + 1) % N = (j.val + 1) % N := by rw [hjv, h]
      have hj2 := j.isLt
      rcases Nat.lt_or_ge (m + 1) N with h3 | h3
      · rw [Nat.mod_eq_of_lt h3] at h1
        rcases Nat.lt_or_ge (j.val + 1) N with h4 | h4
        · rw [Nat.mod_eq_of_lt h4] at h1; omega
        · have : j.val + 1 = N := by omega
          rw [this, Nat.mod_self] at h1; omega
      · have : m + 1 = N := by omega
        rw [this, Nat.mod_self] at h1
        rcases Nat.lt_or_ge (j.val + 1) N with h4 | h4
        · rw [Nat.mod_eq_of_lt h4] at h1; omega
        · omega


lemma reuseP_eq (N : ℕ) [NeZero N] (Sc : E × P → E × P) (O : P → P) (hO : O 0 = 0)
    (F : Matrix (Fin N) (Fin N) ℂ) (hF : ∀ k : Fin N, F k 0 = ((Real.sqrt N : ℝ) : ℂ)⁻¹)
    (ψ : E) :
    reuseP Sc O F ψ = ((Real.sqrt N : ℝ) : ℂ)⁻¹ •
      ∑ k : Fin N, ys Sc O (((Real.sqrt N : ℝ) : ℂ)⁻¹) ψ k.val := by
  set c : ℂ := ((Real.sqrt N : ℝ) : ℂ)⁻¹ with hc
  have hinit : prepTilde F (fun k : Fin N => if k = 0 then ((ψ, 0) : E × P) else 0) =
      σst N Sc O c ψ 0 := by
    funext k
    simp only [prepTilde, σst]
    refine Prod.ext ?_ ?_
    · simp only [apply_ite Prod.fst, Prod.fst_zero, smul_ite, smul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Nat.not_lt_zero, if_false, hF k]
    · simp only [apply_ite Prod.snd, Prod.snd_zero, ite_self, xs]
  unfold reuseP reuseV
  simp only [Function.comp_apply]
  rw [hinit, foldl_comp (fun ℓ => reuseCall Sc O ℓ) (σst N Sc O c ψ) (fun m hm => step N Sc O hO c ψ m hm)]
  simp only [prepTilde, σst, Fin.is_lt, if_true]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.conjTranspose_apply, hF l, hc, star_inv₀, Complex.star_def, Complex.conj_ofReal]
end Reuse

section Poly
open TDHamSim.QueryOptimal
variable {R : Type} [Ring R] [Algebra ℂ R]

lemma telescope (e : ℕ → ℂ) (A : R) (M : ℕ) :
    ∑ r ∈ Finset.range M, (e r - e (r + 1)) • ∑ k ∈ Finset.range (r + 1), A ^ k =
      ∑ k ∈ Finset.range M, (e k - e M) • A ^ k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => (e k - e (M + 1)) • A ^ k),
      Finset.smul_sum, Finset.sum_range_succ (fun k => (e M - e (M + 1)) • A ^ k)]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul]; congr 1; ring

lemma eCoeff_top (q : ℕ) : eCoeff q (4 * q) = 0 := by
  unfold eCoeff
  rw [Finset.sum_eq_zero, mul_zero]
  intro j hj
  rw [Finset.mem_range] at hj
  rw [if_neg]
  omega

lemma lhs_eq (q : ℕ) (A : R) :
    ∑ r ∈ Finset.range (4 * q), ((lambda q (r + 1) : ℝ) : ℂ) •
      ((((r + 1 : ℕ) : ℂ))⁻¹ • ∑ k ∈ Finset.range (r + 1), A ^ k) =
      ∑ k ∈ Finset.range (4 * q), ((eCoeff q k : ℝ) : ℂ) • A ^ k := by
  have h := telescope (fun k => ((eCoeff q k : ℝ) : ℂ)) A (4 * q)
  simp only [eCoeff_top, Complex.ofReal_zero, sub_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul]
  congr 1
  unfold lambda
  push_cast
  field_simp

lemma inner_reindex (q j : ℕ) (hj : j ≤ q) (A : R) :
    ∑ k ∈ Finset.range (4 * q), (if 2 * j ≤ k ∧ k - 2 * j < 2 * q then A ^ k else 0) =
      ∑ i ∈ Finset.range (2 * q), A ^ (2 * j + i) := by
  rw [← Finset.sum_filter]
  have hset : (Finset.range (4 * q)).filter (fun k => 2 * j ≤ k ∧ k - 2 * j < 2 * q) =
      Finset.Ico (2 * j) (2 * j + 2 * q) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_Ico_eq_sum_range, show 2 * j + 2 * q - 2 * j = 2 * q by omega]

lemma double_eq (q : ℕ) (A : R) :
    ∑ k ∈ Finset.range (4 * q), ((eCoeff q k : ℝ) : ℂ) • A ^ k =
      ∑ j ∈ Finset.range (q + 1), ((((2 * q : ℝ))⁻¹ * bCoeff q j : ℝ) : ℂ) •
        ∑ i ∈ Finset.range (2 * q), A ^ (2 * j + i) := by
  have he : ∀ k, ((eCoeff q k : ℝ) : ℂ) • A ^ k = ∑ j ∈ Finset.range (q + 1),
      ((((2 * q : ℝ))⁻¹ * bCoeff q j : ℝ) : ℂ) •
        (if 2 * j ≤ k ∧ k - 2 * j < 2 * q then A ^ k else 0) := by
    intro k
    unfold eCoeff
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← Finset.smul_sum, inner_reindex q j (by omega) A]

lemma rhs_eq (q : ℕ) (A : R) :
    ((1 / 2 : ℂ) • (1 + A ^ 2)) ^ q * ((((2 * q : ℕ) : ℂ))⁻¹ • ∑ i ∈ Finset.range (2 * q), A ^ i) =
      ∑ k ∈ Finset.range (4 * q), ((eCoeff q k : ℝ) : ℂ) • A ^ k := by
  rw [double_eq, smul_pow, add_comm, (Commute.one_right (A ^ 2)).add_pow]
  simp only [one_pow, mul_one]
  have hc : ∀ m : ℕ, (A ^ 2) ^ m * ((q.choose m : ℕ) : R) = ((q.choose m : ℕ) : ℂ) • A ^ (2 * m) := by
    intro m
    rw [← Nat.cast_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, ← pow_mul]
  simp_rw [hc]
  rw [Finset.smul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_mul_smul_comm, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_add]
  congr 1
  unfold bCoeff
  push_cast
  rw [zpow_neg, zpow_natCast]
  have h2 : ((1:ℂ) / 2) ^ q * 2 ^ q = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination ((q.choose j : ℂ) / (q : ℂ)) * h2
end Poly
end E77Aux

namespace E77Aux
open TDHamSim.QueryOptimal TDHamSim.OptimalQuery TDHamSim.OptimalQuery.Continuous MeasureTheory
open P11Aux L10Aux
open scoped Matrix

section Final
variable {a n p : ℕ} {H : ℝ → Mat (Bits n)} {O : Fin (2 ^ p) → Mat (Bits a × Bits n)} {α T : ℝ}

lemma contA_add (hα : 0 < α) (hT : 0 < T) (f g : L2 a n T) :
    contA α T O (f + g) = contA α T O f + contA α T O g := by
  rw [contA_eq, contA_eq, contA_eq, oracleMul_add, projZero_add, volterra_add hα.le hT,
    projZero_add, smul_add, smul_add]; abel

lemma contA_smul (hα : 0 < α) (hT : 0 < T) (c : ℂ) (f : L2 a n T) :
    contA α T O (c • f) = c • contA α T O f := by
  rw [contA_eq, contA_eq, oracleMul_smul, projZero_smul, volterra_smul hα.le hT, projZero_smul,
    smul_sub, smul_comm Complex.I c, smul_comm (2 * Complex.I * (α : ℂ)) c]

noncomputable def Alin (hα : 0 < α) (hT : 0 < T) (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) :
    L2 a n T →ₗ[ℂ] L2 a n T where
  toFun := contA α T O
  map_add' := contA_add hα hT
  map_smul' := contA_smul hα hT

lemma Alin_apply (hα : 0 < α) (hT : 0 < T) (f : L2 a n T) :
    Alin hα hT O f = contA α T O f := rfl

lemma Alin_pow_apply (hα : 0 < α) (hT : 0 < T) (k : ℕ) (f : L2 a n T) :
    (Alin hα hT O ^ k) f = (contA α T O)^[k] f := by
  rw [Module.End.pow_apply]; rfl

noncomputable def Qlin (hα : 0 < α) (hT : 0 < T) (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) :
    Module.End ℂ (L2 a n T) :=
  (1 / 2 : ℂ) • ((1 : Module.End ℂ (L2 a n T)) + Alin hα hT O ^ 2)

lemma contQ_iter (hα : 0 < α) (hT : 0 < T) (q : ℕ) (f : L2 a n T) :
    (Qlin hα hT O ^ q) f = (contQ α T O)^[q] f := by
  rw [Module.End.pow_apply]
  congr 1

/-- `C = C₀ O` -/
lemma Cmap_add (hT : 0 < T) (f g : L2 a n T) :
    blockC0 α T (oracleMul T O (f + g)) =
      blockC0 α T (oracleMul T O f) + blockC0 α T (oracleMul T O g) := by
  rw [oracleMul_add, blockC0_add hT]

lemma Cmap_smul (hT : 0 < T) (c : ℂ) (f : L2 a n T) :
    blockC0 α T (oracleMul T O (c • f)) = c • blockC0 α T (oracleMul T O f) := by
  rw [oracleMul_smul, blockC0_smul hT]

noncomputable def Clin (hT : 0 < T) (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) :
    L2 a n T →ₗ[ℂ] Ket (Bits n) where
  toFun f := blockC0 α T (oracleMul T O f)
  map_add' := Cmap_add hT
  map_smul' := Cmap_smul hT

lemma oracleMul_zero' : oracleMul T O (0 : L2 a n T) = 0 := by
  have := oracleMul_smul O (0 : ℂ) (0 : L2 a n T)
  rwa [zero_smul, zero_smul] at this

lemma blockD_zero' : blockD n α T (0 : Ket (Bits n)) = 0 := by
  unfold blockD; rw [smul_zero]

lemma norm_oracleMul (hO : IsHAMT H α T O) (f : L2 a n T) : ‖oracleMul T O f‖ = ‖f‖ := by
  have h : ‖oracleMul T O f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_L2, norm_sq_L2]
    apply integral_congr_ae
    filter_upwards [dom_oracle O hO f] with t ht
    rw [ht]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma CA_bound (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (f : L2 a n T) :
    ‖blockC0 α T (oracleMul T O f)‖ ^ 2 + ‖contA α T O f‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := iso (a := a) (n := n) hα hT 0 (oracleMul T O f)
  rw [blockD_zero', zero_add, norm_zero, norm_oracleMul hO] at h
  rw [contA]
  unfold contS contR
  simp only []
  rw [blockB_zero, zero_add] at h ⊢
  linarith

lemma A_le (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (f : L2 a n T) :
    ‖contA α T O f‖ ≤ ‖f‖ := by
  have h := CA_bound hα hT hO f
  nlinarith [sq_nonneg ‖blockC0 α T (oracleMul T O f)‖, norm_nonneg (contA α T O f),
    norm_nonneg f]

lemma C_le (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (f : L2 a n T) :
    ‖blockC0 α T (oracleMul T O f)‖ ≤ ‖f‖ := by
  have h := CA_bound hα hT hO f
  nlinarith [sq_nonneg ‖contA α T O f‖, norm_nonneg (blockC0 α T (oracleMul T O f)),
    norm_nonneg f]

lemma Aiter_le (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (k : ℕ) (f : L2 a n T) :
    ‖(contA α T O)^[k] f‖ ≤ ‖f‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact (A_le hα hT hO _).trans ih


lemma contA_eq' (f : L2 a n T) : contA α T O f = blockA0 α T (oracleMul T O f) := by
  unfold contA contS contR; simp only []; rw [blockB_zero, zero_add]

lemma transD (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (ψ : Ket (Bits n)) :
    blockD n α T ψ + blockC0 α T (oracleMul T O (contGamma H α T O ψ)) =
      act (UM H T p) ψ := by
  have h := part1 (p := p) (a := a) hα hT hO ψ
  have h1 := congrArg Prod.fst h
  exact h1

lemma transB (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (ψ : Ket (Bits n)) :
    blockB α T ψ + contA α T O (contGamma H α T O ψ) = contGamma H α T O ψ := by
  have h := part1 (p := p) (a := a) hα hT hO ψ
  have h2 := congrArg Prod.snd h
  rw [contA_eq']
  exact h2

lemma Clin_apply (hT : 0 < T) (f : L2 a n T) :
    Clin (α := α) hT O f = blockC0 α T (oracleMul T O f) := rfl

lemma xs_eq (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (c : ℂ) (ψ : Ket (Bits n))
    (m : ℕ) : xs (contR a n α T) (oracleMul T O) c ψ m =
      c • (contGamma H α T O ψ - (contA α T O)^[m] (contGamma H α T O ψ)) := by
  induction m with
  | zero => simp [xs]
  | succ m ih =>
    rw [show xs (contR a n α T) (oracleMul T O) c ψ (m + 1) =
      (contR a n α T (c • ψ, oracleMul T O (xs (contR a n α T) (oracleMul T O) c ψ m))).2
      from rfl, ih]
    show blockB α T (c • ψ) + blockA0 α T (oracleMul T O (c • (contGamma H α T O ψ -
      (contA α T O)^[m] (contGamma H α T O ψ)))) = _
    rw [← contA_eq', contA_smul hα hT, blockB_smul, Function.iterate_succ_apply']
    have hB := transB hα hT hO ψ
    have hlin : contA α T O (contGamma H α T O ψ - (contA α T O)^[m] (contGamma H α T O ψ)) =
        contA α T O (contGamma H α T O ψ) - contA α T O ((contA α T O)^[m] (contGamma H α T O ψ)) :=
      map_sub (Alin hα hT O) _ _
    rw [hlin]
    have hB' : blockB α T ψ = contGamma H α T O ψ - contA α T O (contGamma H α T O ψ) :=
      eq_sub_of_add_eq hB
    rw [hB', smul_sub, smul_sub, smul_sub]
    abel

lemma ys_eq (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (c : ℂ) (ψ : Ket (Bits n))
    (m : ℕ) : ys (contR a n α T) (oracleMul T O) c ψ m =
      c • (act (UM H T p) ψ -
        blockC0 α T (oracleMul T O ((contA α T O)^[m] (contGamma H α T O ψ)))) := by
  show (contR a n α T (c • ψ, oracleMul T O (xs (contR a n α T) (oracleMul T O) c ψ m))).1 = _
  rw [xs_eq hα hT hO c ψ m]
  show blockD n α T (c • ψ) + blockC0 α T (oracleMul T O (c • (contGamma H α T O ψ -
      (contA α T O)^[m] (contGamma H α T O ψ)))) = _
  rw [← Clin_apply hT, ← Clin_apply hT, map_smul, map_sub, ← transD hα hT hO ψ,
    ← Clin_apply hT]
  unfold blockD
  rw [smul_comm, smul_sub, smul_sub, smul_add]
  abel


lemma reuseP_cont (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (N : ℕ) [NeZero N]
    (F : Matrix (Fin N) (Fin N) ℂ) (hF : IsUniformPrep F) (ψ : Ket (Bits n)) :
    reuseP (contR a n α T) (oracleMul T O) F ψ = act (UM H T p) ψ -
      ((N : ℂ))⁻¹ • ∑ k : Fin N, Clin (α := α) hT O ((contA α T O)^[k.val] (contGamma H α T O ψ)) := by
  rw [reuseP_eq N _ _ oracleMul_zero' F hF.2 ψ]
  simp_rw [ys_eq hα hT hO, ← Clin_apply hT]
  rw [← Finset.smul_sum, smul_smul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hc : ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)⁻¹ = ((N : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  rw [hc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN, one_smul]

lemma contPhi_add (hT : 0 < T) (ψ φ : Ket (Bits n)) :
    (contPhi H α T p (ψ + φ) : L2 a n T) = contPhi H α T p ψ + contPhi H α T p φ := by
  have hm : ∀ χ : Ket (Bits n), MemLp (fun t => ((Real.sqrt α : ℝ) : ℂ) •
      act (iota a n) (act (sampledProp H T p t) χ)) 2 (μT T) := by
    intro χ
    apply memLp_of_contOn
    have := ((act_continuous (iota a n)).comp_continuousOn (vψ_continuousOn H T hT p χ)).const_smul
      (((Real.sqrt α : ℝ) : ℂ))
    exact this
  apply Lp.ext
  filter_upwards [ofFun_ae _ (hm (ψ + φ)), ofFun_ae _ (hm ψ), ofFun_ae _ (hm φ),
    Lp.coeFn_add (contPhi H α T p ψ : L2 a n T) (contPhi H α T p φ)] with t h1 h2 h3 h4
  unfold contPhi at h4 ⊢
  rw [h1, h4, Pi.add_apply, h2, h3, act_vadd, act_vadd, smul_add]

lemma contPhi_smul (hT : 0 < T) (c : ℂ) (ψ : Ket (Bits n)) :
    (contPhi H α T p (c • ψ) : L2 a n T) = c • contPhi H α T p ψ := by
  have hm : ∀ χ : Ket (Bits n), MemLp (fun t => ((Real.sqrt α : ℝ) : ℂ) •
      act (iota a n) (act (sampledProp H T p t) χ)) 2 (μT T) := by
    intro χ
    apply memLp_of_contOn
    have := ((act_continuous (iota a n)).comp_continuousOn (vψ_continuousOn H T hT p χ)).const_smul
      (((Real.sqrt α : ℝ) : ℂ))
    exact this
  apply Lp.ext
  filter_upwards [ofFun_ae _ (hm (c • ψ)), ofFun_ae _ (hm ψ),
    Lp.coeFn_smul c (contPhi H α T p ψ : L2 a n T)] with t h1 h2 h3
  unfold contPhi at h3 ⊢
  rw [h1, h3, Pi.smul_apply, h2, act_vsmul, act_vsmul, smul_comm]

lemma contGamma_add (hT : 0 < T) (ψ φ : Ket (Bits n)) :
    (contGamma H α T O (ψ + φ) : L2 a n T) = contGamma H α T O ψ + contGamma H α T O φ := by
  unfold contGamma
  rw [contPhi_add hT, oracleMul_add]; simp only [smul_add]; abel

lemma contGamma_smul (hT : 0 < T) (c : ℂ) (ψ : Ket (Bits n)) :
    (contGamma H α T O (c • ψ) : L2 a n T) = c • contGamma H α T O ψ := by
  unfold contGamma
  rw [contPhi_smul hT, oracleMul_smul, smul_comm Complex.I c, ← smul_add, smul_comm]

noncomputable def Γlin (hT : 0 < T) (H : ℝ → Mat (Bits n)) (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) :
    Ket (Bits n) →ₗ[ℂ] L2 a n T where
  toFun ψ := contGamma H α T O ψ
  map_add' := contGamma_add hT
  map_smul' := contGamma_smul hT

noncomputable def Llin (hα : 0 < α) (hT : 0 < T) (H : ℝ → Mat (Bits n))
    (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) (N : ℕ) : Ket (Bits n) →ₗ[ℂ] Ket (Bits n) :=
  Matrix.toEuclideanLin (UM H T p) - ((N : ℂ))⁻¹ • ∑ k : Fin N,
    (Clin (α := α) hT O).comp ((Alin hα hT O ^ k.val).comp (Γlin (α := α) hT H O))

lemma Llin_apply (hα : 0 < α) (hT : 0 < T) (N : ℕ) (ψ : Ket (Bits n)) :
    Llin hα hT H O N ψ = act (UM H T p) ψ -
      ((N : ℂ))⁻¹ • ∑ k : Fin N, Clin (α := α) hT O ((contA α T O)^[k.val] (contGamma H α T O ψ)) := by
  unfold Llin
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  have h1 : Matrix.toEuclideanLin (UM H T p) ψ = act (UM H T p) ψ := by
    rw [Matrix.toEuclideanLin_apply]; rfl
  have h2 : ∀ k : Fin N, ((Clin (α := α) hT O).comp ((Alin hα hT O ^ k.val).comp
      (Γlin (α := α) hT H O))) ψ =
      Clin (α := α) hT O ((contA α T O)^[k.val] (contGamma H α T O ψ)) := by
    intro k
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Alin_pow_apply]
    rfl
  rw [h1, Finset.sum_congr rfl fun k _ => h2 k]

lemma act_reuse (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (N : ℕ) [NeZero N]
    (F : Matrix (Fin N) (Fin N) ℂ) (hF : IsUniformPrep F) (ψ : Ket (Bits n)) :
    act (contReuseP N α T O F) ψ = Llin hα hT H O N ψ := by
  have key : Matrix.toEuclideanLin (contReuseP N α T O F) = Llin hα hT H O N := by
    apply (EuclideanSpace.basisFun (Bits n) ℂ).toBasis.ext
    intro y
    rw [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply, Llin_apply,
      ← reuseP_cont hα hT hO N F hF]
    ext x
    rw [Matrix.toEuclideanLin_apply]
    simp only [WithLp.ofLp_toLp]
    rw [show (WithLp.ofLp (EuclideanSpace.single y (1:ℂ)) : Bits n → ℂ) = Pi.single y 1 from by
      ext z; simp [EuclideanSpace.single_apply, Pi.single_apply]]
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← key]
  rfl

lemma lambda_sum (q : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range (4 * q), ((lambda q (r + 1) : ℝ) : ℂ) = 1 := by
  have h1 := lhs_eq (R := ℂ) q 1
  have h2 := rhs_eq (R := ℂ) q 1
  rw [← h2] at h1
  simp only [one_pow, Finset.sum_const, Finset.card_range, smul_eq_mul, nsmul_eq_mul,
    mul_one] at h1
  have hq' : ((2 * q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * q ≠ 0)
  rw [inv_mul_cancel₀ hq'] at h1
  have e : ∀ r ∈ Finset.range (4 * q), ((lambda q (r + 1) : ℝ) : ℂ) * ((((r + 1 : ℕ) : ℂ))⁻¹ *
      ((r + 1 : ℕ) : ℂ)) = ((lambda q (r + 1) : ℝ) : ℂ) := by
    intro r _
    have : ((r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero r)
    rw [inv_mul_cancel₀ this, mul_one]
  rw [Finset.sum_congr rfl e] at h1
  rw [h1]; norm_num

lemma G_le (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (q : ℕ) (hq : 1 ≤ q) (f : L2 a n T) :
    ‖((((2 * q : ℕ) : ℂ))⁻¹ • ∑ i ∈ Finset.range (2 * q), Alin hα hT O ^ i) f‖ ≤ ‖f‖ := by
  rw [LinearMap.smul_apply, LinearMap.sum_apply, norm_smul]
  have hb : ‖∑ i ∈ Finset.range (2 * q), (Alin hα hT O ^ i) f‖ ≤ (2 * q : ℕ) * ‖f‖ := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.range (2 * q), ‖(Alin hα hT O ^ i) f‖ ≤ ‖f‖ := fun i _ => by
      rw [Alin_pow_apply]; exact Aiter_le hα hT hO i f
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (2 * q : ℕ) := by exact_mod_cast (by omega : 0 < 2 * q)
  rw [norm_inv, Complex.norm_natCast]
  calc ((2 * q : ℕ) : ℝ)⁻¹ * ‖∑ i ∈ Finset.range (2 * q), (Alin hα hT O ^ i) f‖
      ≤ ((2 * q : ℕ) : ℝ)⁻¹ * ((2 * q : ℕ) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)
    _ = ‖f‖ := by field_simp

lemma norm_Gamma (hα : 0 < α) (hT : 0 < T) {β : ℝ} (hH : IsHamiltonian H α β T)
    (hO : IsHAMT H α T O) (ψ : Ket (Bits n)) :
    ‖(contGamma H α T O ψ : L2 a n T)‖ = Real.sqrt (α * T) * ‖ψ‖ := by
  have hHerm : ∀ j, j < 2 ^ p → (H (grid (2 ^ p) T j)).IsHermitian := fun j hj =>
    (hH.1 _ (grid_mem T hT p j hj.le)).1
  have h := part2 (a := a) hα hT hHerm hO ψ ψ
  have h3 := congrArg Complex.re h
  rw [Complex.re_ofReal_mul] at h3
  have e1 : (inner ℂ (contGamma H α T O ψ : L2 a n T) (contGamma H α T O ψ)).re =
      ‖(contGamma H α T O ψ : L2 a n T)‖ ^ 2 := by
    rw [← RCLike.re_to_complex]; exact inner_self_eq_norm_sq _
  have e2 : (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2 := by
    rw [← RCLike.re_to_complex]; exact inner_self_eq_norm_sq _
  have h' : ‖(contGamma H α T O ψ : L2 a n T)‖ ^ 2 = (α * T) * ‖ψ‖ ^ 2 := by
    rw [← e1, ← e2]; exact h3
  have hαT : 0 ≤ α * T := by positivity
  rw [← Real.sqrt_sq (norm_nonneg (contGamma H α T O ψ : L2 a n T)), h', Real.sqrt_mul hαT,
    Real.sqrt_sq (norm_nonneg _)]

lemma act_lin (M : Mat (Bits n)) (ψ : Ket (Bits n)) : act M ψ = Matrix.toEuclideanLin M ψ := by
  rw [Matrix.toEuclideanLin_apply]; rfl

lemma main_vec (hα : 0 < α) (hT : 0 < T) (hO : IsHAMT H α T O) (q : ℕ) (hq : 1 ≤ q)
    (Fs : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ) (hFs : ∀ r : ℕ, IsUniformPrep (Fs (r + 1)))
    (ψ : Ket (Bits n)) :
    act (UM H T p - contUTilde q α T O Fs) ψ =
      Clin (α := α) hT O ((Qlin hα hT O ^ q) (((((2 * q : ℕ) : ℂ))⁻¹ •
        ∑ i ∈ Finset.range (2 * q), Alin hα hT O ^ i) (contGamma H α T O ψ))) := by
  set Γ := contGamma H α T O ψ with hΓ
  rw [act_lin, map_sub, LinearMap.sub_apply, contUTilde, map_sum, LinearMap.sum_apply]
  have hterm : ∀ r ∈ Finset.range (4 * q),
      (Matrix.toEuclideanLin (((lambda q (r + 1) : ℝ) : ℂ) • contReuseP (r + 1) α T O (Fs (r + 1)))) ψ =
      ((lambda q (r + 1) : ℝ) : ℂ) • (act (UM H T p) ψ - ((((r + 1 : ℕ) : ℂ))⁻¹ •
        ∑ k ∈ Finset.range (r + 1), Clin (α := α) hT O ((contA α T O)^[k] Γ))) := by
    intro r _
    rw [map_smul, LinearMap.smul_apply, ← act_lin, act_reuse hα hT hO (r + 1) (Fs (r + 1))
      (hFs r) ψ, Llin_apply]
    congr 2
    rw [Fin.sum_univ_eq_sum_range (fun k => Clin (α := α) hT O ((contA α T O)^[k] Γ)) (r + 1)]
  rw [Finset.sum_congr rfl hterm, ← act_lin]
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, lambda_sum q hq, one_smul, sub_sub_cancel]
  -- now: Σ_r λ • ((r+1)⁻¹ • Σ_k C(A^k Γ)) = C((Q^q * G) Γ)
  have hid := lhs_eq q (Alin hα hT O)
  rw [← rhs_eq q (Alin hα hT O)] at hid
  have hQ : (1 / 2 : ℂ) • (1 + Alin hα hT O ^ 2) = Qlin hα hT O := rfl
  rw [hQ] at hid
  rw [← Module.End.mul_apply, ← hid]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Alin_pow_apply]
end Final
end E77Aux

namespace E77Aux
open TDHamSim.QueryOptimal TDHamSim.OptimalQuery TDHamSim.OptimalQuery.Continuous MeasureTheory
open P11Aux L10Aux
open scoped Matrix Matrix.Norms.L2Operator

theorem eq77_main {a n p : ℕ} {H : ℝ → Mat (Bits n)} {O : Fin (2 ^ p) → Mat (Bits a × Bits n)}
    {α β T : ℝ} (hα : 0 < α) (hT : 0 < T) (hH : IsHamiltonian H α β T)
    (hO : IsHAMT H α T O) (q : ℕ) (hq : 1 ≤ q) (hαT : α * T ≤ q)
    (Fs : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ) (hFs : ∀ r : ℕ, IsUniformPrep (Fs (r + 1))) :
    opNorm (UM H T p - contUTilde q α T O Fs) ≤
      Real.sqrt (α * T) * (4 * Real.exp 1 * α * T / q) ^ q := by
  have hc0 : 0 ≤ Real.sqrt (α * T) * (4 * Real.exp 1 * α * T / q) ^ q := by positivity
  have hpt : ∀ ψ : Ket (Bits n), ‖act (UM H T p - contUTilde q α T O Fs) ψ‖ ≤
      (Real.sqrt (α * T) * (4 * Real.exp 1 * α * T / q) ^ q) * ‖ψ‖ := by
    intro ψ
    rw [main_vec hα hT hO q hq Fs hFs ψ]
    refine (C_le hα hT hO _).trans ?_
    rw [contQ_iter]
    refine (prop12_main O hα hT hO q hq hαT _).trans ?_
    have hG := G_le hα hT hO q hq (contGamma H α T O ψ : L2 a n T)
    have hN := norm_Gamma (a := a) hα hT hH hO ψ
    have hk : 0 ≤ (4 * Real.exp 1 * α * T / q) ^ q := by positivity
    calc (4 * Real.exp 1 * α * T / q) ^ q * ‖((((2 * q : ℕ) : ℂ))⁻¹ •
          ∑ i ∈ Finset.range (2 * q), Alin hα hT O ^ i) (contGamma H α T O ψ)‖
        ≤ (4 * Real.exp 1 * α * T / q) ^ q * ‖(contGamma H α T O ψ : L2 a n T)‖ :=
          mul_le_mul_of_nonneg_left hG hk
      _ = _ := by rw [hN]; ring
  unfold opNorm
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun x => ?_
  have := hpt x
  rw [act_lin] at this
  exact this

end E77Aux

open TDHamSim.OptimalQuery TDHamSim.QueryOptimal TDHamSim.OptimalQuery.Continuous in
theorem solution {a n : ℕ} (p q : ℕ) (H : ℝ → Mat (Bits n))
    (O : Fin (2 ^ p) → Mat (Bits a × Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hH : IsHamiltonian H α β T)
    (hO : IsHAMT H α T O) (hq : 1 ≤ q) (hαT : α * T ≤ q)
    (Fs : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ) (hFs : ∀ r : ℕ, IsUniformPrep (Fs (r + 1))) :
    opNorm (UM H T p - contUTilde q α T O Fs) ≤
      Real.sqrt (α * T) * (4 * Real.exp 1 * α * T / q) ^ q :=
  E77Aux.eq77_main hα hT hH hO q hq hαT Fs hFs
