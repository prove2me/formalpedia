-- Prove2me | solution 1 for GrossWilsonK3.lemma_3_1_b
-- status  : ACCEPTED   (prove)
-- author  : @sideart314
-- created : 2026-11-30T05:27:41.799483+00:00
-- url     : https://prove2.me/submissions/1a9dca03-754e-44b9-baac-c04340fc7003

import Mathlib
import Definitions.hex_01.hex_54.Def_GrossWilsonK3_OoguriVafa

open Filter Real Topology
open scoped RealInnerProductSpace

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace GrossWilsonK3.OVAux

noncomputable abbrev L3 : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

@[simp] lemma L3_apply (x v : E3) : L3 x v = ⟪x, v⟫ := rfl

lemma hasFDerivAt_norm' {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖) (‖x‖⁻¹ • L3 x) x := by
  have h2 : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt h2
  simp only [Real.sqrt_sq (norm_nonneg _)] at this
  refine this.congr_fderiv ?_
  ext v
  simp
  field_simp

lemma hasFDerivAt_inv_norm_pow (m : ℕ) {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => (‖y‖ ^ m)⁻¹) ((-(m : ℝ) * (‖x‖ ^ (m + 2))⁻¹) • L3 x) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hd : HasDerivAt (fun t : ℝ => (t ^ m)⁻¹) (-((m : ℝ) * ‖x‖ ^ (m - 1)) / (‖x‖ ^ m) ^ 2) ‖x‖ :=
    (hasDerivAt_pow m ‖x‖).fun_inv (pow_ne_zero _ hn.ne')
  refine (hd.comp_hasFDerivAt x (hasFDerivAt_norm' hx)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- First derivative of `x ↦ ‖x‖⁻¹`. -/
noncomputable def D1 (x : E3) : E3 →L[ℝ] ℝ := (-(‖x‖ ^ 3)⁻¹) • L3 x

/-- Second derivative of `x ↦ ‖x‖⁻¹`. -/
noncomputable def D2 (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (3 * (‖x‖ ^ 5)⁻¹) • (L3 x).smulRight (L3 x) - (‖x‖ ^ 3)⁻¹ • L3

@[simp] lemma D2_apply (x v w : E3) :
    D2 x v w = 3 * (‖x‖ ^ 5)⁻¹ * (⟪x, v⟫ * ⟪x, w⟫) - (‖x‖ ^ 3)⁻¹ * ⟪v, w⟫ := by
  simp [D2]

lemma hasFDerivAt_inv_norm {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖⁻¹) (D1 x) x := by
  have := hasFDerivAt_inv_norm_pow 1 hx
  simp only [pow_one, Nat.cast_one, neg_mul, one_mul] at this
  refine this.congr_fderiv ?_
  simp [D1]

lemma hasFDerivAt_D1 {x : E3} (hx : x ≠ 0) : HasFDerivAt D1 (D2 x) x := by
  have hc := (hasFDerivAt_inv_norm_pow 3 hx).neg
  have hL : HasFDerivAt (fun y : E3 => L3 y) L3 x := L3.hasFDerivAt
  refine (hc.smul hL).congr_fderiv ?_
  ext v w
  simp [D2]
  ring

lemma D1_norm_le (x : E3) : ‖D1 x‖ ≤ (‖x‖ ^ 2)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [D1]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [D1, norm_smul, innerSL_apply_norm, norm_neg, norm_inv, norm_pow, norm_norm]
  apply le_of_eq
  field_simp

lemma D2_norm_le (x : E3) : ‖D2 x‖ ≤ 4 * (‖x‖ ^ 3)⁻¹ := by
  have h5 : (0 : ℝ) ≤ (‖x‖ ^ 5)⁻¹ := by positivity
  have h3 : (0 : ℝ) ≤ (‖x‖ ^ 3)⁻¹ := by positivity
  have key : (‖x‖ ^ 5)⁻¹ * (‖x‖ * ‖x‖) ≤ (‖x‖ ^ 3)⁻¹ := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    apply le_of_eq; field_simp
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
  rw [D2_apply, Real.norm_eq_abs]
  have hv := abs_real_inner_le_norm x v
  have hw := abs_real_inner_le_norm x w
  have hvw := abs_real_inner_le_norm v w
  calc |3 * (‖x‖ ^ 5)⁻¹ * (⟪x, v⟫ * ⟪x, w⟫) - (‖x‖ ^ 3)⁻¹ * ⟪v, w⟫|
      ≤ 3 * (‖x‖ ^ 5)⁻¹ * (|⟪x, v⟫| * |⟪x, w⟫|) + (‖x‖ ^ 3)⁻¹ * |⟪v, w⟫| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        simp only [abs_mul, abs_of_nonneg h5, abs_of_nonneg h3]; norm_num
    _ ≤ 3 * (‖x‖ ^ 5)⁻¹ * ((‖x‖ * ‖v‖) * (‖x‖ * ‖w‖)) + (‖x‖ ^ 3)⁻¹ * (‖v‖ * ‖w‖) := by
        gcongr
    _ = 3 * ((‖x‖ ^ 5)⁻¹ * (‖x‖ * ‖x‖)) * ‖v‖ * ‖w‖ + (‖x‖ ^ 3)⁻¹ * ‖v‖ * ‖w‖ := by ring
    _ ≤ 3 * (‖x‖ ^ 3)⁻¹ * ‖v‖ * ‖w‖ + (‖x‖ ^ 3)⁻¹ * ‖v‖ * ‖w‖ := by gcongr
    _ = 4 * (‖x‖ ^ 3)⁻¹ * ‖v‖ * ‖w‖ := by ring

lemma D2_trace (x : E3) :
    ∑ i, D2 x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  have hsq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  simp only [D2_apply, Fin.sum_univ_three, EuclideanSpace.inner_single_right,
    PiLp.single_apply]
  simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have : 3 * (‖x‖ ^ 5)⁻¹ * (x.ofLp 0 * x.ofLp 0) + 3 * (‖x‖ ^ 5)⁻¹ * (x.ofLp 1 * x.ofLp 1) +
      3 * (‖x‖ ^ 5)⁻¹ * (x.ofLp 2 * x.ofLp 2) = 3 * (‖x‖ ^ 5)⁻¹ * ‖x‖ ^ 2 := by
    rw [← hsq]; ring
  have h' : (‖x‖ ^ 5)⁻¹ * ‖x‖ ^ 2 = (‖x‖ ^ 3)⁻¹ := by field_simp
  linear_combination this + 3 * h'


lemma continuousAt_D2 {x : E3} (hx : x ≠ 0) : ContinuousAt D2 x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hf : ContDiffAt ℝ 2 (fun y : E3 => ‖y‖⁻¹) x :=
    (contDiffAt_norm ℝ hx).inv hn
  have hopen : {y : E3 | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
  have e1 : fderiv ℝ (fun y : E3 => ‖y‖⁻¹) =ᶠ[𝓝 x] D1 :=
    Filter.eventually_of_mem hopen fun y hy => (hasFDerivAt_inv_norm hy).fderiv
  have e2 : fderiv ℝ (fderiv ℝ (fun y : E3 => ‖y‖⁻¹)) =ᶠ[𝓝 x] D2 := by
    filter_upwards [hopen] with y hy
    have e1y : fderiv ℝ (fun y : E3 => ‖y‖⁻¹) =ᶠ[𝓝 y] D1 :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz => (hasFDerivAt_inv_norm hz).fderiv
    rw [e1y.fderiv_eq, (hasFDerivAt_D1 hy).fderiv]
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun y : E3 => ‖y‖⁻¹)) x := hf.fderiv_right (by norm_num)
  have h0 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (fun y : E3 => ‖y‖⁻¹))) x :=
    h1.fderiv_right (by norm_num)
  exact h0.continuousAt.congr e2

/-! ### The terms of the series -/

/-- The point `(n ε, 0, 0)`. -/
noncomputable def shift (ε : ℝ) (n : ℤ) : E3 := EuclideanSpace.single 0 ((n : ℝ) * ε)

lemma sqrt_eq_norm (ε : ℝ) (n : ℤ) (p : E3) :
    Real.sqrt ((p 0 + n * ε) ^ 2 + p 1 ^ 2 + p 2 ^ 2) = ‖p + shift ε n‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [shift, Fin.sum_univ_three, PiLp.single_apply, sq_abs]

lemma norm_shift {ε : ℝ} (hε : 0 < ε) (n : ℤ) : ‖shift ε n‖ = |(n : ℝ)| * ε := by
  rw [EuclideanSpace.norm_eq]
  simp [shift, Fin.sum_univ_three, PiLp.single_apply, sq_abs, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos hε]

lemma shift_ne_zero {ε : ℝ} {p : E3} (hp : p ∈ ovDomain ε) (n : ℤ) : p + shift ε n ≠ 0 := by
  intro h
  have h0 := congrArg (fun q : E3 => q 0) h
  have h1 := congrArg (fun q : E3 => q 1) h
  have h2 := congrArg (fun q : E3 => q 2) h
  simp [shift, PiLp.single_apply] at h0 h1 h2
  exact hp.2 ⟨h1, h2, -n, by push_cast; linarith⟩

lemma isOpen_ovDomain {ε : ℝ} (hε : 0 < ε) : IsOpen (ovDomain ε) := by
  have e : {p : E3 | p 1 = 0 ∧ p 2 = 0 ∧ ∃ n : ℤ, p 0 = n * ε} =
      {p : E3 | p 1 = 0 ∧ p 2 = 0 ∧ Real.sin (π * p 0 / ε) = 0} := by
    ext p
    simp only [Set.mem_setOf_eq, Real.sin_eq_zero_iff]
    refine and_congr_right' (and_congr_right' ⟨fun ⟨n, h⟩ => ⟨n, ?_⟩, fun ⟨n, h⟩ => ⟨n, ?_⟩⟩)
    · rw [h]; field_simp
    · field_simp at h; linarith
  unfold ovDomain
  rw [e]
  refine IsOpen.sdiff ?_ ?_
  · exact isOpen_lt (by fun_prop) continuous_const
  · refine (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const))

/-- The constant `1/(4π)`. -/
noncomputable def κ : ℝ := 1 / (4 * π)

lemma κ_pos : 0 < κ := by unfold κ; positivity

/-- The terms of `T_j`, and of its first and second derivatives. -/
noncomputable def φ0 (ε : ℝ) (n : ℤ) (p : E3) : ℝ :=
  κ * (‖p + shift ε n‖⁻¹ - ovCoeff ε n.natAbs)
noncomputable def φ1 (ε : ℝ) (n : ℤ) (p : E3) : E3 →L[ℝ] ℝ := κ • D1 (p + shift ε n)
noncomputable def φ2 (ε : ℝ) (n : ℤ) (p : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ := κ • D2 (p + shift ε n)

/-- Pairing the terms `n` and `-n`. -/
def sym {X : Type*} [Add X] (φ : ℤ → X) (k : ℕ) : X :=
  if k = 0 then φ 0 else φ k + φ (-(k : ℤ))

lemma sum_Icc_eq_sum_range {X : Type*} [AddCommMonoid X] (φ : ℤ → X) (j : ℕ) :
    ∑ n ∈ Finset.Icc (-(j : ℤ)) j, φ n = ∑ k ∈ Finset.range (j + 1), sym φ k := by
  induction j with
  | zero => simp [sym]
  | succ j ih =>
    have e : Finset.Icc (-((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) =
        insert (-((j + 1 : ℕ) : ℤ)) (insert ((j + 1 : ℕ) : ℤ) (Finset.Icc (-(j : ℤ)) j)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ _ (j + 1)]
    simp only [sym, Nat.add_one_ne_zero, if_false]
    abel

lemma partialSum_eq (ε : ℝ) (j : ℕ) :
    ovPartialSum ε j = fun p => ∑ k ∈ Finset.range (j + 1), sym (fun n => φ0 ε n p) k := by
  funext p
  rw [← sum_Icc_eq_sum_range, ovPartialSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [φ0, κ, sqrt_eq_norm, one_div ‖p + shift ε n‖]

/-! ### Uniform convergence -/

lemma tendstoLocallyUniformlyOn_sum {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (ψ : ℕ → E3 → X) {s : Set E3} (hs : IsOpen s)
    (hb : ∀ R : ℝ, 0 ≤ R → ∃ u : ℕ → ℝ, Summable u ∧
      ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ s, ‖p‖ ≤ R → ‖ψ k p‖ ≤ u k) :
    TendstoLocallyUniformlyOn (fun j p => ∑ k ∈ Finset.range (j + 1), ψ k p)
      (fun p => ∑' k, ψ k p) atTop s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hs]
  intro K hKs hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨u, hu, N, hN⟩ := hb (max R 0) (le_max_right _ _)
  have h := tendstoUniformlyOn_tsum_nat_eventually hu (s := K) (f := ψ)
    (eventually_atTop.2 ⟨N, fun k hk p hp => hN k hk p (hKs hp)
      ((mem_closedBall_zero_iff.1 (hR hp)).trans (le_max_left _ _))⟩)
  exact fun v hv => (tendsto_add_atTop_nat 1).eventually (h v hv)

lemma inv_sub_inv_le {a b R : ℝ} (hb : 0 < b) (ha : b / 2 ≤ a) (hab : |a - b| ≤ R) :
    |a⁻¹ - b⁻¹| ≤ 2 * R / b ^ 2 := by
  have ha0 : 0 < a := by linarith
  rw [inv_sub_inv ha0.ne' hb.ne', abs_div, abs_of_pos (mul_pos ha0 hb), abs_sub_comm,
    div_le_div_iff₀ (mul_pos ha0 hb) (by positivity)]
  have hR : 0 ≤ R := (abs_nonneg _).trans hab
  nlinarith [mul_le_mul_of_nonneg_right hab (sq_nonneg b), mul_le_mul_of_nonneg_left ha
    (mul_nonneg hR hb.le)]

/-- Geometry of the far terms: `|n| ε ≥ 2R` and `‖p‖ ≤ R` force `‖p + nε e₀‖ ≥ |n|ε/2`. -/
lemma far {ε : ℝ} (hε : 0 < ε) {n : ℤ} {k : ℕ} (hn : n.natAbs = k) {p : E3} {R : ℝ}
    (hp : ‖p‖ ≤ R) (hk : 2 * R ≤ k * ε) :
    k * ε / 2 ≤ ‖p + shift ε n‖ ∧ |‖p + shift ε n‖ - k * ε| ≤ R := by
  have hn' : |(n : ℝ)| = k := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hn]; simp
  have hc : ‖shift ε n‖ = k * ε := by rw [norm_shift hε, hn']
  have h1 := abs_norm_sub_norm_le (p + shift ε n) (shift ε n)
  simp only [add_sub_cancel_right, hc] at h1
  refine ⟨?_, h1.trans hp⟩
  have := neg_abs_le (‖p + shift ε n‖ - k * ε)
  linarith

lemma natAbs_sym (k : ℕ) : (k : ℤ).natAbs = k ∧ (-(k : ℤ)).natAbs = k := by simp

lemma bound_terms {ε : ℝ} (hε : 0 < ε) {X : Type*} [NormedAddCommGroup X] (φ : ℤ → E3 → X)
    (m : ℕ) (A : ℝ → ℝ)
    (hφ : ∀ R, 0 ≤ R → ∀ (n : ℤ) (k : ℕ), 1 ≤ k → n.natAbs = k → ∀ p : E3, ‖p‖ ≤ R →
      2 * R ≤ k * ε → ‖φ n p‖ ≤ A R * ((k : ℝ) ^ m)⁻¹) (hm : 2 ≤ m) :
    ∀ R : ℝ, 0 ≤ R → ∃ u : ℕ → ℝ, Summable u ∧
      ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ (Set.univ : Set E3), ‖p‖ ≤ R →
        ‖sym (fun n => φ n p) k‖ ≤ u k := by
  intro R hR
  refine ⟨fun k => 2 * A R * ((k : ℝ) ^ m)⁻¹,
    ((Real.summable_nat_pow_inv.2 (by omega)).mul_left (2 * A R)), ⌈2 * R / ε⌉₊ + 1, ?_⟩
  intro k hk p _ hp
  have hk1 : 1 ≤ k := by omega
  have hkε : 2 * R ≤ k * ε := by
    have h1 : 2 * R / ε ≤ ⌈2 * R / ε⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * R / ε⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : ⌈2 * R / ε⌉₊ ≤ k)
    rw [div_le_iff₀ hε] at h1
    nlinarith
  simp only [sym, show k ≠ 0 by omega, if_false]
  refine (norm_add_le _ _).trans ?_
  have := hφ R hR k k hk1 (natAbs_sym k).1 p hp hkε
  have := hφ R hR (-(k : ℤ)) k hk1 (natAbs_sym k).2 p hp hkε
  linarith


lemma bound0 {ε : ℝ} (hε : 0 < ε) : ∀ R, 0 ≤ R → ∀ (n : ℤ) (k : ℕ), 1 ≤ k → n.natAbs = k →
    ∀ p : E3, ‖p‖ ≤ R → 2 * R ≤ k * ε →
      ‖φ0 ε n p‖ ≤ (κ * (2 * R / ε ^ 2)) * ((k : ℝ) ^ 2)⁻¹ := by
  intro R hR n k hk hn p hp hkε
  obtain ⟨h1, h2⟩ := far hε hn hp hkε
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : 0 < (k : ℝ) * ε := by positivity
  have hc : ovCoeff ε n.natAbs = ((k : ℝ) * ε)⁻¹ := by
    rw [hn, ovCoeff, if_neg (by omega), one_div]
  rw [φ0, hc, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos κ_pos]
  have := inv_sub_inv_le hb h1 h2
  calc κ * |‖p + shift ε n‖⁻¹ - ((k : ℝ) * ε)⁻¹| ≤ κ * (2 * R / ((k : ℝ) * ε) ^ 2) :=
        mul_le_mul_of_nonneg_left this κ_pos.le
    _ = _ := by field_simp

lemma bound1 {ε : ℝ} (hε : 0 < ε) : ∀ R, 0 ≤ R → ∀ (n : ℤ) (k : ℕ), 1 ≤ k → n.natAbs = k →
    ∀ p : E3, ‖p‖ ≤ R → 2 * R ≤ k * ε →
      ‖φ1 ε n p‖ ≤ (fun _ : ℝ => κ * (4 / ε ^ 2)) R * ((k : ℝ) ^ 2)⁻¹ := by
  intro R hR n k hk hn p hp hkε
  obtain ⟨h1, -⟩ := far hε hn hp hkε
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : 0 < (k : ℝ) * ε / 2 := by positivity
  rw [φ1, norm_smul, Real.norm_eq_abs, abs_of_pos κ_pos]
  have h3 : (‖p + shift ε n‖ ^ 2)⁻¹ ≤ (((k : ℝ) * ε / 2) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le h1 2)
  calc κ * ‖D1 (p + shift ε n)‖ ≤ κ * (((k : ℝ) * ε / 2) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left ((D1_norm_le _).trans h3) κ_pos.le
    _ = _ := by field_simp; ring

lemma bound2 {ε : ℝ} (hε : 0 < ε) : ∀ R, 0 ≤ R → ∀ (n : ℤ) (k : ℕ), 1 ≤ k → n.natAbs = k →
    ∀ p : E3, ‖p‖ ≤ R → 2 * R ≤ k * ε →
      ‖φ2 ε n p‖ ≤ (fun _ : ℝ => κ * (32 / ε ^ 3)) R * ((k : ℝ) ^ 3)⁻¹ := by
  intro R hR n k hk hn p hp hkε
  obtain ⟨h1, -⟩ := far hε hn hp hkε
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : 0 < (k : ℝ) * ε / 2 := by positivity
  rw [φ2]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos κ_pos]
  have h3 : (‖p + shift ε n‖ ^ 3)⁻¹ ≤ (((k : ℝ) * ε / 2) ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le h1 3)
  calc κ * ‖D2 (p + shift ε n)‖ ≤ κ * (4 * (((k : ℝ) * ε / 2) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left ((D2_norm_le _).trans (by linarith)) κ_pos.le
    _ = _ := by field_simp; ring

lemma hasFDerivAt_φ0 {ε : ℝ} {p : E3} (hp : p ∈ ovDomain ε) (n : ℤ) :
    HasFDerivAt (φ0 ε n) (φ1 ε n p) p := by
  have h := (hasFDerivAt_comp_add_right (shift ε n)).2 (hasFDerivAt_inv_norm (shift_ne_zero hp n))
  unfold φ0 φ1
  exact (h.sub_const _).const_mul κ

lemma hasFDerivAt_φ1 {ε : ℝ} {p : E3} (hp : p ∈ ovDomain ε) (n : ℤ) :
    HasFDerivAt (φ1 ε n) (φ2 ε n p) p := by
  have h := (hasFDerivAt_comp_add_right (shift ε n)).2 (hasFDerivAt_D1 (shift_ne_zero hp n))
  unfold φ1 φ2
  exact h.const_smul κ

lemma hasFDerivAt_partial {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ℤ → E3 → Y) (f' : ℤ → E3 → (E3 →L[ℝ] Y)) {p : E3}
    (h : ∀ n, HasFDerivAt (f n) (f' n p) p) (j : ℕ) :
    HasFDerivAt (fun q => ∑ k ∈ Finset.range (j + 1), sym (fun n => f n q) k)
      (∑ k ∈ Finset.range (j + 1), sym (fun n => f' n p) k) p := by
  refine HasFDerivAt.fun_sum fun k _ => ?_
  unfold sym
  split_ifs
  · exact h 0
  · exact (h k).add (h _)

lemma continuousAt_sym {Y : Type*} [NormedAddCommGroup Y] (f : ℤ → E3 → Y) {q : E3}
    (h : ∀ n, ContinuousAt (f n) q) (k : ℕ) :
    ContinuousAt (fun x => sym (fun n => f n x) k) q := by
  unfold sym
  split_ifs
  · exact h 0
  · exact (h k).add (h _)

lemma trace_sym {ε : ℝ} (p : E3) (k : ℕ) :
    ∑ i, sym (fun n => φ2 ε n p) k (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  unfold sym
  split_ifs
  · simp only [φ2, ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, D2_trace,
      mul_zero]
  · simp only [φ2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, D2_trace, mul_zero, add_zero]

end GrossWilsonK3.OVAux

open GrossWilsonK3 GrossWilsonK3.OVAux InnerProductSpace in
/-- Gross–Wilson, Lemma 3.1(a). -/
theorem lemma_3_1_a_proof (ε : ℝ) (hε : 0 < ε) :
    TendstoLocallyUniformlyOn (fun j : ℕ => ovPartialSum ε j) (ovV0 ε) atTop (ovDomain ε) ∧
      InnerProductSpace.HarmonicOnNhd (ovV0 ε) (ovDomain ε) := by
  set s := ovDomain ε with hs_def
  have hs : IsOpen s := isOpen_ovDomain hε
  have hb : ∀ {X : Type} [NormedAddCommGroup X] (φ : ℤ → E3 → X) (m : ℕ) (A : ℝ → ℝ),
      (∀ R, 0 ≤ R → ∀ (n : ℤ) (k : ℕ), 1 ≤ k → n.natAbs = k → ∀ p : E3, ‖p‖ ≤ R →
        2 * R ≤ k * ε → ‖φ n p‖ ≤ A R * ((k : ℝ) ^ m)⁻¹) → 2 ≤ m →
      ∀ R : ℝ, 0 ≤ R → ∃ u : ℕ → ℝ, Summable u ∧
        ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ s, ‖p‖ ≤ R → ‖sym (fun n => φ n p) k‖ ≤ u k := by
    intro X _ φ m A hφ hm R hR
    obtain ⟨u, hu, N, hN⟩ := bound_terms hε φ m A hφ hm R hR
    exact ⟨u, hu, N, fun k hk p _ hp => hN k hk p trivial hp⟩
  have h0 := tendstoLocallyUniformlyOn_sum (fun k p => sym (fun n => φ0 ε n p) k) hs
    (hb (φ0 ε) 2 _ (bound0 hε) le_rfl)
  have h1 := tendstoLocallyUniformlyOn_sum (fun k p => sym (fun n => φ1 ε n p) k) hs
    (hb (φ1 ε) 2 _ (bound1 hε) le_rfl)
  have h2 := tendstoLocallyUniformlyOn_sum (fun k p => sym (fun n => φ2 ε n p) k) hs
    (hb (φ2 ε) 3 _ (bound2 hε) (by norm_num))
  set S0 := fun p => ∑' k, sym (fun n => φ0 ε n p) k
  set G1 := fun p => ∑' k, sym (fun n => φ1 ε n p) k
  set G2 := fun p => ∑' k, sym (fun n => φ2 ε n p) k
  have hV : Set.EqOn (ovV0 ε) S0 s := by
    intro p hp
    simp only [ovV0, partialSum_eq]
    exact (h0.tendsto_at hp).limUnder_eq
  have hT : (fun j : ℕ => ovPartialSum ε j) =
      fun j p => ∑ k ∈ Finset.range (j + 1), sym (fun n => φ0 ε n p) k :=
    funext fun j => partialSum_eq ε j
  refine ⟨hT ▸ h0.congr_right hV.symm, ?_⟩
  have hS0' : ∀ p ∈ s, HasFDerivAt S0 (G1 p) p := fun p hp =>
    hasFDerivAt_of_tendstoLocallyUniformlyOn hs h1
      (fun j q hq => hasFDerivAt_partial (φ0 ε) (φ1 ε) (fun n => hasFDerivAt_φ0 hq n) j)
      (fun q hq => h0.tendsto_at hq) hp
  have hG1' : ∀ p ∈ s, HasFDerivAt G1 (G2 p) p := fun p hp =>
    hasFDerivAt_of_tendstoLocallyUniformlyOn hs h2
      (fun j q hq => hasFDerivAt_partial (φ1 ε) (φ2 ε) (fun n => hasFDerivAt_φ1 hq n) j)
      (fun q hq => h1.tendsto_at hq) hp
  have hG2c : ContinuousOn G2 s := by
    refine h2.continuousOn (Frequently.of_forall fun j => ?_)
    refine continuousOn_finset_sum _ fun k _ => fun q hq => ContinuousAt.continuousWithinAt ?_
    have hc : ∀ n, ContinuousAt (φ2 ε n) q := fun n =>
      ((continuousAt_D2 (shift_ne_zero hq n)).comp (f := fun y : E3 => y + shift ε n)
        (continuous_add_right _).continuousAt).const_smul κ
    exact continuousAt_sym (φ2 ε) hc k
  have harm : ∀ x ∈ s, HarmonicAt S0 x := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hG1 : ContDiffAt ℝ 1 G1 x := by
        simpa using (contDiffAt_succ_iff_hasFDerivAt (n := 0)).2
          ⟨G2, ⟨s, hs.mem_nhds hx, hG1'⟩, contDiffAt_zero.2 ⟨s, hs.mem_nhds hx, hG2c⟩⟩
      have := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).2
        ⟨G1, ⟨s, hs.mem_nhds hx, hS0'⟩, by simpa using hG1⟩
      have e : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
      rw [e]
      exact this
    · filter_upwards [hs.mem_nhds hx] with p hp
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis S0 (EuclideanSpace.basisFun (Fin 3) ℝ)]
      simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]
      have hfd : fderiv ℝ S0 =ᶠ[𝓝 p] G1 :=
        Filter.eventually_of_mem (hs.mem_nhds hp) fun q hq => (hS0' q hq).fderiv
      rw [hfd.fderiv_eq, (hG1' p hp).fderiv]
      have hlim : Tendsto (fun j => ∑ i, (∑ k ∈ Finset.range (j + 1),
          sym (fun n => φ2 ε n p) k) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
          atTop (𝓝 (∑ i, G2 p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) :=
        tendsto_finset_sum _ fun i _ => by
          have hc : Continuous fun L : E3 →L[ℝ] E3 →L[ℝ] ℝ =>
              L (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by fun_prop
          exact (hc.tendsto _).comp (h2.tendsto_at hp)
      have hzero : ∀ j : ℕ, ∑ i, (∑ k ∈ Finset.range (j + 1),
          sym (fun n => φ2 ε n p) k) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
        intro j
        simp only [ContinuousLinearMap.sum_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun k _ => trace_sym p k
      simp only [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
  intro x hx
  rw [harmonicAt_congr_nhds (hV.eventuallyEq_of_mem (hs.mem_nhds hx))]
  exact harm x hx


open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace GrossWilsonK3.Bessel

lemma self_le_cosh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.cosh t :=
  (Real.self_le_sinh_iff.2 ht).trans (Real.sinh_lt_cosh t).le

lemma integrableOn_K0 {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-x * Real.cosh t)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 hx).mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  nlinarith [self_le_cosh ht.le]

/-- The entire function used in the contour shift. -/
noncomputable def g (x : ℝ) (z : ℂ) : ℂ := Complex.exp (I * x * Complex.sinh z)

lemma g_real (x t : ℝ) : g x t = Complex.exp (I * ((x * Real.sinh t : ℝ) : ℂ)) := by
  simp [g, mul_assoc]

lemma g_top (x t : ℝ) : g x ((t : ℂ) + ((π / 2 : ℝ) : ℂ) * I) = (Real.exp (-x * Real.cosh t) : ℂ) := by
  rw [g, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

lemma g_left (x y : ℝ) : g x ((0 : ℝ) + (y : ℂ) * I) = (Real.exp (-x * Real.sin y) : ℂ) := by
  rw [g, Complex.ofReal_zero, zero_add, Complex.sinh_mul_I]
  push_cast
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

lemma norm_g_right (x R y : ℝ) :
    ‖g x ((R : ℂ) + (y : ℂ) * I)‖ = Real.exp (-x * (Real.cosh R * Real.sin y)) := by
  rw [g, Complex.norm_exp]
  congr 1
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.mul_re, Complex.mul_im]

/-- The vertical side of the rectangle tends to zero. -/
lemma tendsto_right_side {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..(π / 2), g x ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
  have hcosh : Tendsto Real.cosh atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨0, fun R hR => self_le_cosh hR⟩) tendsto_id
  have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := atTop) (a := 0) (b := π / 2)
    (F := fun (R : ℝ) (y : ℝ) => g x ((R : ℂ) + (y : ℂ) * I)) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun R => (Continuous.aestronglyMeasurable (by unfold g; fun_prop)))
    (eventually_atTop.2 ⟨0, fun R hR => Eventually.of_forall fun y hy => by
      rw [Set.uIoc_of_le (by positivity)] at hy
      rw [norm_g_right, Real.exp_le_one_iff]
      have hs0 : 0 ≤ Real.sin y :=
        Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le (by linarith [hy.2, pi_pos])
      nlinarith [mul_nonneg (Real.cosh_pos R).le hs0]⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun y hy => by
      rw [Set.uIoc_of_le (by positivity)] at hy
      have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, pi_pos])
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_g_right]
      refine Real.tendsto_exp_atBot.comp ?_
      have : Tendsto (fun R => Real.cosh R * Real.sin y) atTop atTop :=
        hcosh.atTop_mul_const hs
      refine (tendsto_neg_atTop_atBot.comp (this.const_mul_atTop hx)).congr fun R => ?_
      simp [neg_mul])
  simpa using this


lemma rect (x R : ℝ) :
    (∫ t in (0 : ℝ)..R, g x t) = (∫ t in (0 : ℝ)..R, (Real.exp (-x * Real.cosh t) : ℂ))
      - I * (∫ y in (0 : ℝ)..(π / 2), g x ((R : ℂ) + (y : ℂ) * I))
      + I * (∫ y in (0 : ℝ)..(π / 2), (Real.exp (-x * Real.sin y) : ℂ)) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (g x) 0
    ((R : ℂ) + ((π / 2 : ℝ) : ℂ) * I) (by unfold g; fun_prop)
  have hre : ((R : ℂ) + ((π / 2 : ℝ) : ℂ) * I).re = R := by simp
  have him : ((R : ℂ) + ((π / 2 : ℝ) : ℂ) * I).im = π / 2 := by simp
  rw [hre, him, Complex.zero_re, Complex.zero_im] at h
  simp_rw [g_top, g_left] at h
  simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at h
  linear_combination h

lemma intervalIntegrable_g (x : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => g x t) volume a b :=
  (by unfold g; fun_prop : Continuous fun t : ℝ => g x t).intervalIntegrable a b

/-- `∫₀^R cos(x sinh t) dt → K₀(x)` as `R → ∞`: Abramowitz–Stegun 9.6.21 after `u = sinh t`. -/
theorem tendsto_cos_sinh {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R => ∫ t in (0 : ℝ)..R, Real.cos (x * Real.sinh t)) atTop (𝓝 (besselK0 x)) := by
  have key : ∀ R : ℝ, ∫ t in (0 : ℝ)..R, Real.cos (x * Real.sinh t) =
      (∫ t in (0 : ℝ)..R, Real.exp (-x * Real.cosh t)) +
        (∫ y in (0 : ℝ)..(π / 2), g x ((R : ℂ) + (y : ℂ) * I)).im := by
    intro R
    have h1 : ∫ t in (0 : ℝ)..R, Real.cos (x * Real.sinh t) = (∫ t in (0 : ℝ)..R, g x t).re := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
        (intervalIntegrable_g x 0 R)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Complex.reCLM_apply, g_real, mul_comm I, Complex.exp_ofReal_mul_I_re]
    rw [h1, rect, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
  simp_rw [key]
  have hA := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 (integrableOn_K0 hx) tendsto_id
  have hV := (Complex.continuous_im.tendsto 0).comp (tendsto_right_side hx)
  simpa [besselK0] using hA.add hV


lemma tendsto_arsinh_div {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun R : ℝ => Real.arsinh (R / ρ)) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨ρ * Real.sinh b, fun a ha => ?_⟩
  rw [← Real.arsinh_sinh b]
  exact Real.arsinh_le_arsinh.2 ((le_div_iff₀ hρ).2 (by linarith))

/-- `∫₀^R cos(c u)/√(u² + ρ²) du = ∫₀^{arsinh(R/ρ)} cos(c ρ sinh t) dt`. -/
lemma integral_cos_div_sqrt (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) :
    ∫ u in (0 : ℝ)..R, Real.cos (c * u) / Real.sqrt (u ^ 2 + ρ ^ 2) =
      ∫ t in (0 : ℝ)..(Real.arsinh (R / ρ)), Real.cos (c * ρ * Real.sinh t) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.arsinh (R / ρ))
    (f := fun t => ρ * Real.sinh t) (f' := fun t => ρ * Real.cosh t)
    (g := fun u => Real.cos (c * u) / Real.sqrt (u ^ 2 + ρ ^ 2))
    (fun t _ => (Real.hasDerivAt_sinh t).const_mul ρ) (by fun_prop)
    (by
      refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
      exact (Real.sqrt_pos.2 (by positivity)).ne')
  simp only [Function.comp, Real.sinh_zero, mul_zero, Real.sinh_arsinh] at hsub
  rw [mul_div_cancel₀ _ hρ.ne'] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have : Real.sqrt ((ρ * Real.sinh t) ^ 2 + ρ ^ 2) = ρ * Real.cosh t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ * Real.cosh t)]
    congr 1
    rw [mul_pow, mul_pow, Real.cosh_sq]
    ring
  show Real.cos (c * (ρ * Real.sinh t)) / Real.sqrt ((ρ * Real.sinh t) ^ 2 + ρ ^ 2) *
    (ρ * Real.cosh t) = _
  rw [this]
  field_simp

/-- The Fourier transform of `u ↦ 1/√(u² + ρ²)` (as a symmetric improper integral) is
`2 K₀(|c| ρ)`. -/
theorem tendsto_kernel {c ρ : ℝ} (hc : c ≠ 0) (hρ : 0 < ρ) :
    Tendsto (fun R : ℝ => ∫ u in -R..R,
        Complex.exp (((c * u : ℝ) : ℂ) * I) * ((1 / Real.sqrt (u ^ 2 + ρ ^ 2) : ℝ) : ℂ))
      atTop (𝓝 ((2 * besselK0 (|c| * ρ) : ℝ) : ℂ)) := by
  have hcont : Continuous fun u : ℝ =>
      Complex.exp (((c * u : ℝ) : ℂ) * I) * ((1 / Real.sqrt (u ^ 2 + ρ ^ 2) : ℝ) : ℂ) := by
    refine Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp ?_)
    refine Continuous.div continuous_const (by fun_prop) fun u => ?_
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  have key : ∀ R : ℝ, ∫ u in -R..R,
      Complex.exp (((c * u : ℝ) : ℂ) * I) * ((1 / Real.sqrt (u ^ 2 + ρ ^ 2) : ℝ) : ℂ) =
      ((2 * ∫ t in (0 : ℝ)..(Real.arsinh (R / ρ)), Real.cos (|c| * ρ * Real.sinh t) : ℝ) : ℂ) := by
    intro R
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
    have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := R)
      (fun u : ℝ => Complex.exp (((c * u : ℝ) : ℂ) * I) *
        ((1 / Real.sqrt (u ^ 2 + ρ ^ 2) : ℝ) : ℂ))
    rw [neg_zero] at hneg
    rw [← hneg, ← intervalIntegral.integral_add (f := fun x : ℝ =>
        Complex.exp (((c * -x : ℝ) : ℂ) * I) * ((1 / Real.sqrt ((-x) ^ 2 + ρ ^ 2) : ℝ) : ℂ))
      ((hcont.comp continuous_neg).intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hcos : ∀ u : ℝ, Complex.exp (((c * -u : ℝ) : ℂ) * I) *
          ((1 / Real.sqrt ((-u) ^ 2 + ρ ^ 2) : ℝ) : ℂ) +
        Complex.exp (((c * u : ℝ) : ℂ) * I) * ((1 / Real.sqrt (u ^ 2 + ρ ^ 2) : ℝ) : ℂ) =
        ((2 * (Real.cos (c * u) / Real.sqrt (u ^ 2 + ρ ^ 2)) : ℝ) : ℂ) := by
      intro u
      rw [neg_sq]
      push_cast
      rw [Complex.cos, show ((c : ℂ) * -↑u) * I = -((c : ℂ) * ↑u * I) by ring]
      ring
    simp_rw [hcos]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      integral_cos_div_sqrt c hρ R]
    congr 2
    refine intervalIntegral.integral_congr fun t _ => ?_
    rcases le_or_gt 0 c with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, neg_mul, Real.cos_neg]
  simp_rw [key]
  have hx : 0 < |c| * ρ := mul_pos (abs_pos.2 hc) hρ
  have := ((tendsto_cos_sinh hx).comp (tendsto_arsinh_div hρ)).const_mul 2
  exact (Complex.continuous_ofReal.tendsto _).comp this

end GrossWilsonK3.Bessel


open Real Filter Topology

namespace GrossWilsonK3.Const

lemma tendsto_arsinh_sub_log :
    Tendsto (fun z : ℝ => Real.arsinh z - Real.log (2 * z)) atTop (𝓝 0) := by
  have hc : Continuous fun w : ℝ => (1 + Real.sqrt (w ^ 2 + 1)) / 2 := by fun_prop
  have h1 := (hc.tendsto 0).comp tendsto_inv_atTop_zero
  have h0 : (1 + Real.sqrt ((0 : ℝ) ^ 2 + 1)) / 2 = 1 := by norm_num
  rw [h0] at h1
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at h2
  refine h2.congr' ((eventually_gt_atTop 0).mono fun z hz => ?_)
  have hs : Real.sqrt ((z⁻¹) ^ 2 + 1) = Real.sqrt (1 + z ^ 2) / z := by
    rw [eq_div_iff hz.ne']
    calc Real.sqrt ((z⁻¹) ^ 2 + 1) * z = Real.sqrt ((z⁻¹) ^ 2 + 1) * Real.sqrt (z ^ 2) := by
          rw [Real.sqrt_sq hz.le]
      _ = Real.sqrt (((z⁻¹) ^ 2 + 1) * z ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (1 + z ^ 2) := by
          congr 1
          field_simp
  have hpos : 0 < z + Real.sqrt (1 + z ^ 2) := by positivity
  simp only [Function.comp, hs]
  rw [Real.arsinh, ← Real.log_div hpos.ne' (by positivity)]
  congr 1
  field_simp

lemma sum_coeff (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    ε * ∑ n ∈ Finset.Icc (-(j : ℤ)) j, ovCoeff ε n.natAbs =
      2 * (-eulerMascheroniConstant + Real.log (2 * ε)) + 2 * (harmonic j : ℝ) := by
  have hk : ∀ i : ℕ, GrossWilsonK3.OVAux.sym (fun n : ℤ => ovCoeff ε n.natAbs) (i + 1) =
      2 / (((i : ℝ) + 1) * ε) := by
    intro i
    have h1 : ((i + 1 : ℕ) : ℤ).natAbs = i + 1 := by omega
    have h2 : (-((i + 1 : ℕ) : ℤ)).natAbs = i + 1 := by omega
    simp only [GrossWilsonK3.OVAux.sym, Nat.add_one_ne_zero, if_false, h1, h2, ovCoeff]
    push_cast
    ring
  have h0 : GrossWilsonK3.OVAux.sym (fun n : ℤ => ovCoeff ε n.natAbs) 0 =
      2 * (-eulerMascheroniConstant + Real.log (2 * ε)) / ε := by
    simp [GrossWilsonK3.OVAux.sym, ovCoeff]
  rw [GrossWilsonK3.OVAux.sum_Icc_eq_sum_range, Finset.sum_range_succ', h0]
  simp_rw [hk]
  rw [harmonic]
  push_cast
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    field_simp

/-- The constant term: `arsinh((j+1)ε/ρ) + arsinh(jε/ρ) - ε Σ_{|n| ≤ j} a_{|n|} → -log ρ²`. -/
theorem tendsto_const_term {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    Tendsto (fun j : ℕ => Real.arsinh (((j : ℝ) + 1) * ε / ρ) + Real.arsinh ((j : ℝ) * ε / ρ) -
        ε * ∑ n ∈ Finset.Icc (-(j : ℤ)) j, ovCoeff ε n.natAbs) atTop (𝓝 (-Real.log (ρ ^ 2))) := by
  have hερ : 0 < ε / ρ := div_pos hε hρ
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hBt : Tendsto (fun j : ℕ => ((j : ℝ) + 1) * ε / ρ) atTop atTop := by
    have := (tendsto_atTop_add_const_right _ 1 hNat).atTop_mul_const hερ
    exact this.congr fun j => by ring
  have hAt : Tendsto (fun j : ℕ => (j : ℝ) * ε / ρ) atTop atTop := by
    exact (hNat.atTop_mul_const hερ).congr fun j => by ring
  have hX := tendsto_arsinh_sub_log.comp hBt
  have hY := tendsto_arsinh_sub_log.comp hAt
  have hL := (tendsto_log_comp_add_sub_log 1).comp hNat
  have hH := tendsto_harmonic_sub_log
  have hall := ((hX.add hY).add hL).sub (((hH.sub_const eulerMascheroniConstant).const_mul 2).add
    (tendsto_const_nhds (x := 2 * Real.log ρ)))
  have hlim : (0 + 0 + 0 - (2 * (eulerMascheroniConstant - eulerMascheroniConstant) +
      2 * Real.log ρ) : ℝ) = -Real.log (ρ ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  rw [hlim] at hall
  refine hall.congr' ((eventually_ge_atTop 1).mono fun j hj => ?_)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hB : Real.log (2 * (((j : ℝ) + 1) * ε / ρ)) =
      Real.log 2 + Real.log ((j : ℝ) + 1) + Real.log ε - Real.log ρ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hρ.ne',
      Real.log_mul (by positivity) hε.ne']
    ring
  have hA : Real.log (2 * ((j : ℝ) * ε / ρ)) =
      Real.log 2 + Real.log (j : ℝ) + Real.log ε - Real.log ρ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hρ.ne',
      Real.log_mul (by positivity) hε.ne']
    ring
  have h2ε : Real.log (2 * ε) = Real.log 2 + Real.log ε := Real.log_mul (by norm_num) hε.ne'
  simp only [Function.comp]
  rw [sum_coeff ε hε j, hB, hA, h2ε]
  ring

end GrossWilsonK3.Const


open Real Filter Topology MeasureTheory Set
open Complex (I)

namespace GrossWilsonK3.L31b

/-- The line through `p` parallel to the `u`-axis. -/
noncomputable def line (p : E3) (u : ℝ) : E3 := WithLp.toLp 2 ![u, p 1, p 2]

@[simp] lemma line_0 (p : E3) (u : ℝ) : line p u 0 = u := rfl
@[simp] lemma line_1 (p : E3) (u : ℝ) : line p u 1 = p 1 := rfl
@[simp] lemma line_2 (p : E3) (u : ℝ) : line p u 2 = p 2 := rfl

lemma line_self (p : E3) : line p (p 0) = p := by
  ext i; fin_cases i <;> rfl

lemma continuous_line (p : E3) : Continuous (line p) := by
  unfold line; fun_prop

lemma line_mem {ε : ℝ} {p : E3} (hp : p ∈ ovDomain ε) (hy : yNorm p ≠ 0) (u : ℝ) :
    line p u ∈ ovDomain ε := by
  refine ⟨by simpa using hp.1, ?_⟩
  rintro ⟨h1, h2, -⟩
  apply hy
  simp only [line_1, line_2] at h1 h2
  simp [yNorm, h1, h2]

/-- `1/√(v² + ρ²)`. -/
noncomputable def r (ρ v : ℝ) : ℝ := 1 / Real.sqrt (v ^ 2 + ρ ^ 2)

lemma continuous_r {ρ : ℝ} (hρ : 0 < ρ) : Continuous (r ρ) := by
  unfold r
  exact continuous_const.div (by fun_prop) fun v => (Real.sqrt_pos.2 (by positivity)).ne'

lemma partial_line (ε : ℝ) (p : E3) (j : ℕ) (u : ℝ) :
    ovPartialSum ε j (line p u) = 1 / (4 * π) * ∑ n ∈ Finset.Icc (-(j : ℤ)) j,
      (r (yNorm p) (u + n * ε) - ovCoeff ε n.natAbs) := by
  have hρ2 : yNorm p ^ 2 = p 1 ^ 2 + p 2 ^ 2 := Real.sq_sqrt (by positivity)
  simp only [ovPartialSum, line_0, line_1, line_2, r, hρ2, add_assoc]

lemma sum_Icc_telescope {X : Type*} [AddCommGroup X] (S : ℤ → ℤ → X)
    (hS : ∀ a b c, S a b + S b c = S a c) (j : ℕ) :
    ∑ n ∈ Finset.Icc (-(j : ℤ)) j, S n (n + 1) = S (-(j : ℤ)) (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : Finset.Icc (-((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) =
        insert (-((j + 1 : ℕ) : ℤ)) (insert ((j + 1 : ℕ) : ℤ) (Finset.Icc (-(j : ℤ)) j)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
    have h1 : -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) := by push_cast; ring
    rw [h1, add_comm (S _ _) (S _ _), ← add_assoc, hS]
    push_cast
    exact hS _ _ _

lemma tendsto_r_atTop {ρ : ℝ} : Tendsto (r ρ) atTop (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => Real.sqrt (v ^ 2 + ρ ^ 2)) atTop atTop :=
    tendsto_atTop_mono (fun v => (le_abs_self v).trans
      (Real.abs_le_sqrt (by nlinarith [sq_nonneg ρ]))) tendsto_id
  exact (tendsto_inv_atTop_zero.comp h).congr fun v => by simp [r]

lemma tendsto_r_atBot {ρ : ℝ} : Tendsto (r ρ) atBot (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => Real.sqrt (v ^ 2 + ρ ^ 2)) atBot atTop :=
    tendsto_atTop_mono (fun v => (neg_le_abs v).trans
      (Real.abs_le_sqrt (by nlinarith [sq_nonneg ρ]))) tendsto_neg_atBot_atTop
  exact (tendsto_inv_atTop_zero.comp h).congr fun v => by simp [r]

/-- `V₀` is `ε`-periodic in `u`. -/
lemma periodic_line {ε : ℝ} (hε : 0 < ε) {p : E3} (hp : p ∈ ovDomain ε) (hy : yNorm p ≠ 0)
    (H : TendstoLocallyUniformlyOn (fun j : ℕ => ovPartialSum ε j) (ovV0 ε) atTop (ovDomain ε)) :
    Function.Periodic (fun u => ovV0 ε (line p u)) ε := by
  intro u
  have h1 := H.tendsto_at (line_mem hp hy (u + ε))
  have h0 := H.tendsto_at (line_mem hp hy u)
  have hdiff : ∀ j : ℕ, ovPartialSum ε j (line p (u + ε)) - ovPartialSum ε j (line p u) =
      1 / (4 * π) * (r (yNorm p) (u + ((j : ℤ) + 1 : ℤ) * ε) - r (yNorm p) (u + (-(j : ℤ) : ℤ) * ε)) := by
    intro j
    rw [partial_line, partial_line, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [← sum_Icc_telescope (fun a b : ℤ => r (yNorm p) (u + b * ε) - r (yNorm p) (u + a * ε))
      (fun a b c => by ring) j]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring_nf
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hA : Tendsto (fun j : ℕ => u + (((j : ℤ) + 1 : ℤ) : ℝ) * ε) atTop atTop := by
    have := tendsto_atTop_add_const_left atTop u
      ((tendsto_atTop_add_const_right _ 1 hNat).atTop_mul_const hε)
    exact this.congr fun j => by push_cast; ring
  have hB : Tendsto (fun j : ℕ => u + (((-(j : ℤ)) : ℤ) : ℝ) * ε) atTop atBot := by
    have := tendsto_atBot_add_const_left atTop u
      ((tendsto_neg_atTop_atBot.comp hNat).atBot_mul_const hε)
    exact this.congr fun j => by simp
  have hd : Tendsto (fun j : ℕ => ovPartialSum ε j (line p (u + ε)) -
      ovPartialSum ε j (line p u)) atTop (𝓝 0) := by
    simp_rw [hdiff]
    simpa using ((tendsto_r_atTop.comp hA).sub (tendsto_r_atBot.comp hB)).const_mul (1 / (4 * π))
  exact tendsto_nhds_unique h1 (by simpa using h0.add hd)


/-! ### Fourier modes -/

/-- `e_m(u) = exp(2πi(-m)u/ε)`. -/
noncomputable def em (ε : ℝ) (m : ℤ) (u : ℝ) : ℂ :=
  Complex.exp (2 * π * I * ((-m : ℤ) : ℂ) * (u : ℂ) / (ε : ℂ))

lemma continuous_em (ε : ℝ) (m : ℤ) : Continuous (em ε m) := by
  unfold em; fun_prop

lemma em_eq {ε : ℝ} (hε : 0 < ε) (m : ℤ) (u : ℝ) :
    em ε m u = Complex.exp (((2 * π * ((-m : ℤ) : ℝ) / ε * u : ℝ) : ℂ) * I) := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  unfold em
  congr 1
  push_cast
  field_simp

lemma norm_em {ε : ℝ} (hε : 0 < ε) (m : ℤ) (u : ℝ) : ‖em ε m u‖ = 1 := by
  rw [em_eq hε, Complex.norm_exp_ofReal_mul_I]

lemma em_periodic {ε : ℝ} (hε : 0 < ε) (m n : ℤ) (u : ℝ) : em ε m (u + n * ε) = em ε m u := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  unfold em
  have : 2 * π * I * ((-m : ℤ) : ℂ) * ((u + n * ε : ℝ) : ℂ) / (ε : ℂ) =
      2 * π * I * ((-m : ℤ) : ℂ) * (u : ℂ) / (ε : ℂ) + ((-m * n : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma em_zero (ε u : ℝ) : em ε 0 u = 1 := by simp [em]

lemma integral_em {ε : ℝ} (hε : 0 < ε) {m : ℤ} (hm : m ≠ 0) :
    ∫ u in (0 : ℝ)..ε, em ε m u = 0 := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  set c : ℂ := 2 * π * I * ((-m : ℤ) : ℂ) / ε with hc_def
  have hc : c ≠ 0 := by
    simp only [hc_def]
    have : ((-m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.2 hm
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp [hε', this, hpi, Complex.I_ne_zero, hm]
  have he : ∀ u : ℝ, em ε m u = Complex.exp (c * u) := fun u => by
    unfold em; congr 1; simp only [hc_def]; ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  have h1 : c * (ε : ℂ) = ((-m : ℤ) : ℂ) * (2 * π * I) := by
    simp only [hc_def]; field_simp
  rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  simp

lemma intervalIntegrable_er {ε ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) (a b : ℝ) :
    IntervalIntegrable (fun v => em ε m v * (r ρ v : ℂ)) volume a b :=
  ((continuous_em ε m).mul (Complex.continuous_ofReal.comp (continuous_r hρ))).intervalIntegrable a b

/-- The Fourier integrals of the partial sums, by periodicity and telescoping. -/
lemma integral_T {ε : ℝ} (hε : 0 < ε) (p : E3) (hρ : 0 < yNorm p) (m : ℤ) (j : ℕ) :
    ∫ u in (0 : ℝ)..ε, em ε m u * ((ovPartialSum ε j (line p u) : ℝ) : ℂ) =
      ((1 / (4 * π) : ℝ) : ℂ) *
        ((∫ v in ((-(j : ℤ) : ℤ) : ℝ) * ε..(((j : ℤ) + 1 : ℤ) : ℝ) * ε,
            em ε m v * (r (yNorm p) v : ℂ)) -
          ((∑ n ∈ Finset.Icc (-(j : ℤ)) j, ovCoeff ε n.natAbs : ℝ) : ℂ) *
            ∫ u in (0 : ℝ)..ε, em ε m u) := by
  set ρ := yNorm p
  have hpt : ∀ u, em ε m u * ((ovPartialSum ε j (line p u) : ℝ) : ℂ) =
      ((1 / (4 * π) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc (-(j : ℤ)) j,
        (em ε m u * (r ρ (u + n * ε) : ℂ) - (ovCoeff ε n.natAbs : ℂ) * em ε m u) := by
    intro u
    rw [partial_line]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hint1 : ∀ n : ℤ, IntervalIntegrable (fun u => em ε m u * (r ρ (u + n * ε) : ℂ)) volume 0 ε :=
    fun n => ((continuous_em ε m).mul (Complex.continuous_ofReal.comp
      ((continuous_r hρ).comp (continuous_add_right _)))).intervalIntegrable _ _
  have hint2 : ∀ n : ℤ, IntervalIntegrable (fun u => (ovCoeff ε n.natAbs : ℂ) * em ε m u) volume 0 ε :=
    fun n => (continuous_const.mul (continuous_em ε m)).intervalIntegrable _ _
  have hn : ∀ n : ℤ, ∫ u in (0 : ℝ)..ε,
      (em ε m u * (r ρ (u + n * ε) : ℂ) - (ovCoeff ε n.natAbs : ℂ) * em ε m u) =
      (∫ v in (n : ℝ) * ε..((n + 1 : ℤ) : ℝ) * ε, em ε m v * (r ρ v : ℂ)) -
        (ovCoeff ε n.natAbs : ℂ) * ∫ u in (0 : ℝ)..ε, em ε m u := by
    intro n
    rw [intervalIntegral.integral_sub (hint1 n) (hint2 n), intervalIntegral.integral_const_mul]
    congr 1
    have hsh := intervalIntegral.integral_comp_add_right (a := 0) (b := ε)
      (fun v => em ε m v * (r ρ v : ℂ)) ((n : ℝ) * ε)
    rw [zero_add, show ε + (n : ℝ) * ε = ((n + 1 : ℤ) : ℝ) * ε by push_cast; ring] at hsh
    rw [← hsh]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [em_periodic hε]
  rw [intervalIntegral.integral_congr (fun u _ => hpt u), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum (fun n _ => (hint1 n).sub (hint2 n))]
  simp_rw [hn]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_Icc_telescope
    (fun a b : ℤ => ∫ v in (a : ℝ) * ε..(b : ℝ) * ε, em ε m v * (r ρ v : ℂ))
    (fun a b c => intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_er hρ m _ _) (intervalIntegrable_er hρ m _ _)) j]
  push_cast
  ring

/-- Locally uniform convergence passes to the Fourier integrals. -/
lemma tendsto_integral_mul_of_unif {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {e : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hU : TendstoUniformlyOn G g atTop (Icc a b)) (he : Continuous e) (hen : ∀ x, ‖e x‖ ≤ 1)
    (hGc : ∀ j, ContinuousOn (G j) (Icc a b)) (hgc : ContinuousOn g (Icc a b)) :
    Tendsto (fun j => ∫ x in a..b, e x * (G j x : ℂ)) atTop (𝓝 (∫ x in a..b, e x * (g x : ℂ))) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hδ : 0 < η / (2 * (b - a + 1)) := by
    have : 0 < b - a + 1 := by linarith
    positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hU _ hδ)
  refine ⟨N, fun j hj => ?_⟩
  have hi1 : IntervalIntegrable (fun x => e x * (G j x : ℂ)) volume a b :=
    (he.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (hGc j))).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun x => e x * (g x : ℂ)) volume a b :=
    (he.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hgc)).intervalIntegrable_of_Icc hab
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hi1 hi2]
  calc ‖∫ x in a..b, (e x * (G j x : ℂ) - e x * (g x : ℂ))‖
      ≤ η / (2 * (b - a + 1)) * |b - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [Set.uIoc_of_le hab] at hx
        have hxI : x ∈ Icc a b := Ioc_subset_Icc_self hx
        rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h1 := hN j hj x hxI
        rw [Real.dist_eq, abs_sub_comm] at h1
        nlinarith [hen x, abs_nonneg (G j x - g x), norm_nonneg (e x)]
    _ < η := by
        rw [abs_of_nonneg (by linarith), div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-- `K₀(x) ≤ e^{-(x - x₀)} K₀(x₀)` for `0 < x₀ ≤ x`. -/
lemma besselK0_le {x0 x : ℝ} (h0 : 0 < x0) (h : x0 ≤ x) :
    besselK0 x ≤ Real.exp (-(x - x0)) * besselK0 x0 := by
  unfold besselK0
  rw [← integral_const_mul]
  refine setIntegral_mono_on (Bessel.integrableOn_K0 (by linarith))
    ((Bessel.integrableOn_K0 h0).const_mul _) measurableSet_Ioi fun t _ => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.one_le_cosh t))]

lemma besselK0_nonneg (x : ℝ) : 0 ≤ besselK0 x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma summable_exp_abs {α : ℝ} (hα : 0 < α) (C : ℝ) :
    Summable (fun m : ℤ => C * Real.exp (-(α * |(m : ℝ)|))) := by
  apply Summable.mul_left
  have hg : Summable (fun n : ℕ => Real.exp (-α) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (by simpa using Real.exp_lt_exp.2 (show -α < 0 by linarith))
  apply Summable.of_nat_of_neg
  · refine hg.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    ring
  · refine hg.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    ring

lemma tendsto_coeff_ne {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun j : ℕ => ∫ v in ((-(j : ℤ) : ℤ) : ℝ) * ε..(((j : ℤ) + 1 : ℤ) : ℝ) * ε,
        em ε m v * (r ρ v : ℂ)) atTop
      (𝓝 ((2 * besselK0 (2 * π * |(m : ℝ)| * ρ / ε) : ℝ) : ℂ)) := by
  set c : ℝ := 2 * π * ((-m : ℤ) : ℝ) / ε with hc_def
  have hm' : ((-m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast neg_ne_zero.2 hm
  have hc : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hm') hε.ne'
  have habs : |c| * ρ = 2 * π * |(m : ℝ)| * ρ / ε := by
    simp only [hc_def]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hε, abs_two]
    push_cast
    rw [abs_neg]
    ring
  have hk := Bessel.tendsto_kernel hc hρ
  rw [habs] at hk
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hjε : Tendsto (fun j : ℕ => (j : ℝ) * ε) atTop atTop := hNat.atTop_mul_const hε
  have h1 := hk.comp hjε
  have htail : Tendsto (fun j : ℕ => ∫ v in (j : ℝ) * ε..((j : ℝ) + 1) * ε,
      em ε m v * (r ρ v : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j : ℝ) * ε)
      (b := ((j : ℝ) + 1) * ε) (C := 1 / ((j : ℝ) * ε))
      (f := fun v => em ε m v * (r ρ v : ℂ)) (fun x hx => by
        rw [Set.uIoc_of_le (by nlinarith)] at hx
        have hxpos : 0 < x := lt_trans (by positivity) hx.1
        rw [norm_mul, norm_em hε, one_mul, Complex.norm_real, Real.norm_eq_abs, r,
          abs_of_pos (by positivity)]
        apply one_div_le_one_div_of_le (by positivity)
        calc (j : ℝ) * ε ≤ x := hx.1.le
          _ ≤ |x| := le_abs_self x
          _ ≤ Real.sqrt (x ^ 2 + ρ ^ 2) := Real.abs_le_sqrt (by nlinarith))
    refine hb.trans (le_of_eq ?_)
    rw [show ((j : ℝ) + 1) * ε - (j : ℝ) * ε = ε by ring, abs_of_pos hε]
    field_simp
  have hsum := h1.add htail
  rw [add_zero] at hsum
  refine hsum.congr fun j => ?_
  simp only [Function.comp_apply]
  have e1 : ((-(j : ℤ) : ℤ) : ℝ) * ε = -((j : ℝ) * ε) := by push_cast; ring
  have e2 : (((j : ℤ) + 1 : ℤ) : ℝ) * ε = ((j : ℝ) + 1) * ε := by push_cast; ring
  have hk' : (∫ u in -((j : ℝ) * ε)..((j : ℝ) * ε),
      Complex.exp (((c * u : ℝ) : ℂ) * I) * ((1 / Real.sqrt (u ^ 2 + ρ ^ 2) : ℝ) : ℂ)) =
      ∫ v in -((j : ℝ) * ε)..((j : ℝ) * ε), em ε m v * (r ρ v : ℂ) :=
    intervalIntegral.integral_congr fun v _ => by simp only [em_eq hε, r, hc_def]
  rw [hk', e1, e2, intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_er hρ m _ _) (intervalIntegrable_er hρ m _ _)]

lemma hasDerivAt_arsinh_div {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    HasDerivAt (fun v => Real.arsinh (v / ρ)) (r ρ x) x := by
  have h := (Real.hasDerivAt_arsinh (x / ρ)).comp x ((hasDerivAt_id x).div_const ρ)
  refine h.congr_deriv ?_
  have hs : Real.sqrt (1 + (x / ρ) ^ 2) = Real.sqrt (x ^ 2 + ρ ^ 2) / ρ := by
    rw [eq_div_iff hρ.ne']
    calc Real.sqrt (1 + (x / ρ) ^ 2) * ρ = Real.sqrt (1 + (x / ρ) ^ 2) * Real.sqrt (ρ ^ 2) := by
          rw [Real.sqrt_sq hρ.le]
      _ = Real.sqrt ((1 + (x / ρ) ^ 2) * ρ ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (x ^ 2 + ρ ^ 2) := by congr 1; field_simp; ring
  have : 0 < Real.sqrt (x ^ 2 + ρ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [hs, r]
  field_simp

lemma integral_r {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) :
    ∫ v in a..b, r ρ v = Real.arsinh (b / ρ) - Real.arsinh (a / ρ) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_arsinh_div hρ x)
    ((continuous_r hρ).intervalIntegrable a b)

lemma tendsto_coeff_zero {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    Tendsto (fun j : ℕ => ((1 / (4 * π) : ℝ) : ℂ) *
        ((∫ v in ((-(j : ℤ) : ℤ) : ℝ) * ε..(((j : ℤ) + 1 : ℤ) : ℝ) * ε, em ε 0 v * (r ρ v : ℂ)) -
          ((∑ n ∈ Finset.Icc (-(j : ℤ)) j, ovCoeff ε n.natAbs : ℝ) : ℂ) *
            ∫ u in (0 : ℝ)..ε, em ε 0 u)) atTop
      (𝓝 (((1 / (4 * π)) * (-Real.log (ρ ^ 2)) : ℝ) : ℂ)) := by
  have h := (Const.tendsto_const_term hε hρ).const_mul (1 / (4 * π))
  refine ((Complex.continuous_ofReal.tendsto _).comp h).congr fun j => ?_
  simp only [Function.comp_apply, em_zero, one_mul]
  rw [intervalIntegral.integral_ofReal, integral_r hρ, intervalIntegral.integral_const,
    Complex.real_smul]
  have e1 : ((-(j : ℤ) : ℤ) : ℝ) * ε / ρ = -((j : ℝ) * ε / ρ) := by push_cast; ring
  have e2 : (((j : ℤ) + 1 : ℤ) : ℝ) * ε / ρ = ((j : ℝ) + 1) * ε / ρ := by push_cast; ring
  rw [e1, e2, Real.arsinh_neg]
  push_cast
  ring

/-- Lemma 3.1(b), assuming Lemma 3.1(a). -/
theorem lemma_3_1_b_of_a (ε : ℝ) (hε : 0 < ε)
    (H : TendstoLocallyUniformlyOn (fun j : ℕ => ovPartialSum ε j) (ovV0 ε) atTop (ovDomain ε) ∧
      InnerProductSpace.HarmonicOnNhd (ovV0 ε) (ovDomain ε))
    (p : E3) (hp : p ∈ ovDomain ε) (hy : yNorm p ≠ 0) :
    (ovV0 ε p : ℂ) =
      ((-(1 / (4 * π * ε)) * Real.log (yNorm p ^ 2) : ℝ) : ℂ) +
        ∑' m : ℤ, if m = 0 then 0 else
          ((1 / (2 * π * ε) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * m * p 0 / ε) *
            ((besselK0 (2 * π * |(m : ℝ)| * yNorm p / ε) : ℝ) : ℂ) := by
  have hρ : 0 < yNorm p := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hy)
  have : Fact (0 < ε) := ⟨hε⟩
  have hper := periodic_line hε hp hy H.1
  have hVc : Continuous (fun u => ovV0 ε (line p u)) :=
    H.2.continuousOn.comp_continuous (continuous_line p) (line_mem hp hy)
  set F : ℝ → ℂ := fun u => ((ovV0 ε (line p u) : ℝ) : ℂ) with hF
  have hFper : Function.Periodic F ε := fun u => by
    simp only [hF]
    rw [show ovV0 ε (line p (u + ε)) = ovV0 ε (line p u) from hper u]
  have hFc : Continuous F := Complex.continuous_ofReal.comp hVc
  let Fc : C(AddCircle ε, ℂ) := ⟨hFper.lift, continuous_coinduced_dom.mpr hFc⟩
  have hFc_apply : ∀ u : ℝ, Fc (u : AddCircle ε) = F u := fun u => rfl
  have hcoeff : ∀ m : ℤ, fourierCoeff Fc m =
      ((1 / ε : ℝ) : ℂ) * ∫ u in (0 : ℝ)..ε, em ε m u * F u := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral _ m 0, zero_add, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [smul_eq_mul, hFc_apply, fourier_coe_apply]
    rfl
  have hK : IsCompact (line p '' Icc 0 ε) := isCompact_Icc.image (continuous_line p)
  have hKs : line p '' Icc 0 ε ⊆ ovDomain ε := by
    rintro _ ⟨u, -, rfl⟩; exact line_mem hp hy u
  have hU : TendstoUniformlyOn (fun (j : ℕ) (u : ℝ) => ovPartialSum ε j (line p u))
      (fun u => ovV0 ε (line p u)) atTop (Icc 0 ε) :=
    (((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      (H.1.mono hKs)).comp (line p)).mono (subset_preimage_image _ _)
  have hTc : ∀ j : ℕ, Continuous (fun u => ovPartialSum ε j (line p u)) := by
    intro j
    simp_rw [partial_line]
    exact continuous_const.mul (continuous_finset_sum _ fun n _ =>
      ((continuous_r hρ).comp (continuous_add_right _)).sub continuous_const)
  have hlim : ∀ m : ℤ, Tendsto (fun j : ℕ => ∫ u in (0 : ℝ)..ε,
      em ε m u * ((ovPartialSum ε j (line p u) : ℝ) : ℂ)) atTop
      (𝓝 (∫ u in (0 : ℝ)..ε, em ε m u * F u)) := fun m =>
    tendsto_integral_mul_of_unif hε.le hU (continuous_em ε m) (fun x => (norm_em hε m x).le)
      (fun j => (hTc j).continuousOn) hVc.continuousOn
  have hc_ne : ∀ m : ℤ, m ≠ 0 → fourierCoeff Fc m =
      ((besselK0 (2 * π * |(m : ℝ)| * yNorm p / ε) / (2 * π * ε) : ℝ) : ℂ) := by
    intro m hm
    have h1 := hlim m
    simp_rw [integral_T hε p hρ m, integral_em hε hm, mul_zero, sub_zero] at h1
    have h2 := (tendsto_coeff_ne hε hρ hm).const_mul (((1 / (4 * π) : ℝ) : ℂ))
    rw [hcoeff, tendsto_nhds_unique h1 h2]
    push_cast
    field_simp
    ring
  have hc_zero : fourierCoeff Fc 0 = ((-(1 / (4 * π * ε)) * Real.log (yNorm p ^ 2) : ℝ) : ℂ) := by
    have h1 := hlim 0
    simp_rw [integral_T hε p hρ 0] at h1
    rw [hcoeff, tendsto_nhds_unique h1 (tendsto_coeff_zero hε hρ)]
    push_cast
    field_simp
  set α : ℝ := 2 * π * yNorm p / ε with hα_def
  have hα : 0 < α := by positivity
  have hsum : Summable (fourierCoeff Fc) := by
    refine Summable.of_norm_bounded_eventually
      (summable_exp_abs hα (Real.exp α * besselK0 α / (2 * π * ε))) ?_
    filter_upwards [eventually_cofinite_ne 0] with m hm
    rw [hc_ne m hm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (besselK0_nonneg _) (by positivity))]
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hx : 2 * π * |(m : ℝ)| * yNorm p / ε = α * |(m : ℝ)| := by simp only [hα_def]; ring
    rw [hx]
    have hb := besselK0_le hα (le_mul_of_one_le_right hα.le hm1)
    have hpos : 0 < 2 * π * ε := by positivity
    rw [div_le_iff₀ hpos]
    calc besselK0 (α * |(m : ℝ)|) ≤ Real.exp (-(α * |(m : ℝ)| - α)) * besselK0 α := hb
      _ = Real.exp α * besselK0 α / (2 * π * ε) * Real.exp (-(α * |(m : ℝ)|)) * (2 * π * ε) := by
        rw [show -(α * |(m : ℝ)| - α) = α + -(α * |(m : ℝ)|) by ring, Real.exp_add]
        field_simp
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum ((p 0 : ℝ) : AddCircle ε)
  rw [hFc_apply] at hpt
  have hFp : F (p 0) = (ovV0 ε p : ℂ) := by simp only [hF, line_self]
  rw [hFp] at hpt
  rw [← hpt.tsum_eq, hpt.summable.tsum_eq_add_tsum_ite 0, hc_zero, fourier_zero, smul_eq_mul,
    mul_one]
  congr 1
  refine tsum_congr fun m => ?_
  split_ifs with hm
  · rfl
  · rw [hc_ne m hm, fourier_coe_apply, smul_eq_mul]
    push_cast
    ring

end GrossWilsonK3.L31b

open GrossWilsonK3 in
/-- Gross–Wilson, Lemma 3.1(b). -/
theorem solution (ε : ℝ) (hε : 0 < ε) (p : E3) (hp : p ∈ ovDomain ε) (hy : yNorm p ≠ 0) :
    (ovV0 ε p : ℂ) =
      ((-(1 / (4 * π * ε)) * Real.log (yNorm p ^ 2) : ℝ) : ℂ) +
        ∑' m : ℤ, if m = 0 then 0 else
          ((1 / (2 * π * ε) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * m * p 0 / ε) *
            ((besselK0 (2 * π * |(m : ℝ)| * yNorm p / ε) : ℝ) : ℂ) :=
  L31b.lemma_3_1_b_of_a ε hε (lemma_3_1_a_proof ε hε) p hp hy
