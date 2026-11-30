-- Prove2me | solution 1 for GrossWilsonK3.lemma_3_1_a
-- status  : ACCEPTED   (prove)
-- author  : @sideart314
-- created : 2026-11-30T05:26:48.143497+00:00
-- url     : https://prove2.me/submissions/64405893-69f4-41d6-93e5-184b65dc4543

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
theorem solution (ε : ℝ) (hε : 0 < ε) :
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
