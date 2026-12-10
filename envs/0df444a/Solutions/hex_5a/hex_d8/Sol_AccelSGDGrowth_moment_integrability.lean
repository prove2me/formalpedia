-- Prove2me | solution 1 for AccelSGDGrowth.moment_integrability
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:41:09.559802+00:00
-- url     : https://prove2.me/submissions/61f02107-daf1-4b22-9364-443fe6fc9a30

import Mathlib
import Definitions.hex_5c.hex_73.Def_AccelSGDGrowth_ClassF
import Definitions.hex_b1.hex_da.Def_AccelSGDGrowth_GrowthCondition
import Definitions.hex_2f.hex_47.Def_AccelSGDGrowth_IsDAMPlusRun
import Definitions.hex_93.hex_fc.Def_AccelSGDGrowth_lowerL
import Theorems.hex_70.hex_ca.Thm_AccelSGDGrowth_eq_4_7

namespace AccelSGDGrowthMomInt

open MeasureTheory AccelSGDGrowth

private lemma classF_grad_lip {d : ℕ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  have hL : 0 < L := hm.trans_le hmL
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun u => f u - inner ℝ (gradient f y) u
  have hh_min : ∀ u, h y ≤ h u := fun u => by
    have hsc := hf.2.2 y u
    have hnn : 0 ≤ m / 2 * ‖u - y‖ ^ 2 := by positivity
    dsimp only [h]
    rw [inner_sub_right] at hsc
    linarith
  have hh_up : h x - h y ≤ L / 2 * ‖x - y‖ ^ 2 := by
    have hsm := hf.2.1 y x
    dsimp only [h]
    rw [inner_sub_right] at hsm
    linarith
  let v : EuclideanSpace ℝ (Fin d) := gradient f x - gradient f y
  let w : EuclideanSpace ℝ (Fin d) := x - (1 / L) • v
  have hh_step : h w ≤ h x - 1 / (2 * L) * ‖v‖ ^ 2 := by
    have hsm := hf.2.1 x w
    have hwx : w - x = -((1 / L) • v) := by dsimp only [w]; abel
    have hhw : h w - h x = (f w - f x) - inner ℝ (gradient f y) (w - x) := by
      have hin := inner_sub_right (𝕜 := ℝ) (gradient f y) w x
      dsimp only [h]; linarith
    rw [hwx, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow] at hsm
    rw [hwx, inner_neg_right, real_inner_smul_right] at hhw
    have hv_inner : inner ℝ (gradient f x) v - inner ℝ (gradient f y) v = ‖v‖ ^ 2 := by
      rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq v
    have hmul_in : 1 / L * inner ℝ (gradient f x) v - 1 / L * inner ℝ (gradient f y) v =
        1 / L * ‖v‖ ^ 2 := by rw [← mul_sub, hv_inner]
    have hcoeff : L / 2 * ((1 / L) ^ 2 * ‖v‖ ^ 2) - 1 / L * ‖v‖ ^ 2 = -(1 / (2 * L) * ‖v‖ ^ 2) := by
      field_simp [hL.ne']; ring
    linarith [hsm, hhw, hmul_in, hcoeff]
  have hsq : ‖v‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    have h1 : 1 / (2 * L) * ‖v‖ ^ 2 ≤ L / 2 * ‖x - y‖ ^ 2 := by linarith [hh_min w, hh_up, hh_step]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * L by positivity)
    have hlhs : 2 * L * (1 / (2 * L) * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by field_simp [hL.ne']
    have hrhs : 2 * L * (L / 2 * ‖x - y‖ ^ 2) = (L * ‖x - y‖) ^ 2 := by ring
    linarith
  change ‖v‖ ≤ L * ‖x - y‖
  exact le_of_sq_le_sq hsq (mul_nonneg hL.le (norm_nonneg _))

private lemma classF_f_abs_bound {d : ℕ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    (u : EuclideanSpace ℝ (Fin d)) :
    |f u| ≤ |f 0| + ‖gradient f 0‖ + (‖gradient f 0‖ + L / 2) * ‖u‖ ^ 2 := by
  have hL : 0 < L := hm.trans_le hmL
  have hup := hf.2.1 0 u
  have hlo := hf.2.2 0 u
  rw [sub_zero] at hup hlo
  have hcs : |inner ℝ (gradient f 0) u| ≤ ‖gradient f 0‖ * ‖u‖ := abs_real_inner_le_norm _ _
  have hu_le : ‖u‖ ≤ 1 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - 1)]
  have hgnn : 0 ≤ ‖gradient f 0‖ := norm_nonneg _
  have hcs2 : |inner ℝ (gradient f 0) u| ≤ ‖gradient f 0‖ * (1 + ‖u‖ ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left hu_le hgnn)
  have hmnn : 0 ≤ m / 2 * ‖u‖ ^ 2 := by positivity
  have hLnn : 0 ≤ L / 2 * ‖u‖ ^ 2 := by positivity
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (f 0), (abs_le.mp hcs2).1]
  · linarith [le_abs_self (f 0), (abs_le.mp hcs2).2]

private lemma integrable_norm_sq_add {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_m : AEStronglyMeasurable u μ) (hv_m : AEStronglyMeasurable v μ)
    (hu : Integrable (fun ω => ‖u ω‖ ^ 2) μ) (hv : Integrable (fun ω => ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖u ω + v ω‖ ^ 2) μ := by
  refine ((hu.const_mul 2).add (hv.const_mul 2)).mono'
    ((hu_m.add hv_m).norm.pow 2) (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have htr : ‖u ω + v ω‖ ≤ ‖u ω‖ + ‖v ω‖ := norm_add_le _ _
  nlinarith [norm_nonneg (u ω), norm_nonneg (v ω), norm_nonneg (u ω + v ω),
    sq_nonneg (‖u ω‖ - ‖v ω‖)]

private lemma integrable_norm_sq_smul {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ) {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : Integrable (fun ω => ‖u ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖c • u ω‖ ^ 2) μ := by
  have heq : (fun ω => ‖c • u ω‖ ^ 2) = fun ω => c ^ 2 * ‖u ω‖ ^ 2 := by
    funext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq]; exact hu.const_mul (c ^ 2)

private lemma integrable_norm_sq_finset_sum {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ℕ) (u : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hm : ∀ i ∈ s, AEStronglyMeasurable (u i) μ)
    (hi : ∀ i ∈ s, Integrable (fun ω => ‖u i ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖∑ i ∈ s, u i ω‖ ^ 2) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsm : AEStronglyMeasurable (fun ω => ∑ i ∈ s, u i ω) μ := by
      have : (fun ω => ∑ i ∈ s, u i ω) = ∑ i ∈ s, u i := funext fun ω => by simp
      rw [this]
      exact Finset.aestronglyMeasurable_sum s fun i his => hm i (Finset.mem_insert_of_mem his)
    have hsi := ih (fun i his => hm i (Finset.mem_insert_of_mem his))
      (fun i his => hi i (Finset.mem_insert_of_mem his))
    have heq : (fun ω => ‖∑ i ∈ insert a s, u i ω‖ ^ 2) =
        fun ω => ‖u a ω + ∑ i ∈ s, u i ω‖ ^ 2 :=
      funext fun ω => by rw [Finset.sum_insert ha]
    rw [heq]
    exact integrable_norm_sq_add (hm a (Finset.mem_insert_self a s)) hsm
      (hi a (Finset.mem_insert_self a s)) hsi

private lemma integrable_inner_of_norm_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_m : AEStronglyMeasurable u μ) (hv_m : AEStronglyMeasurable v μ)
    (hu : Integrable (fun ω => ‖u ω‖ ^ 2) μ) (hv : Integrable (fun ω => ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω => inner ℝ (u ω) (v ω)) μ := by
  refine ((hu.const_mul (1 / 2)).add (hv.const_mul (1 / 2))).mono'
    (hu_m.inner hv_m) (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (u ω) (v ω)
  nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

private lemma cumWeight_pos {a : ℕ → ℝ} (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k) {k : ℕ} (hk : 1 ≤ k) :
    0 < cumWeight a k := by
  unfold cumWeight
  exact Finset.sum_pos (fun i hi => ha i (Finset.mem_Icc.mp hi).1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩

private lemma cumWeight_succ_sub {a : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    cumWeight a k = cumWeight a (k - 1) + a k := by
  unfold cumWeight
  have h1 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma z_eq_neg_sum {d : ℕ} {m : ℝ} (hm : 0 < m) {a η : ℕ → ℝ}
    (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k) {x y z g : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : IsDAMPlusRun m a η x y z g) :
    ∀ j : ℕ, z (j + 1) = -(∑ i ∈ Finset.Icc 1 j, a i • g i) := by
  intro j
  induction j with
  | zero =>
    have hz1 : z 1 = 0 :=
      ((eq_4_7 hm a x 1 le_rfl (fun i hi => ha i (Finset.mem_Icc.mp hi).1)).2.2
        rfl (y 1) (z 1)).mp (hrun 1 le_rfl).1
    simp [hz1]
  | succ n ih =>
    have hstep := (hrun (n + 1) (by omega)).2.1
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, ih, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    abel

private lemma x_succ_formula {d : ℕ} {m : ℝ} (hm : 0 < m) {a η : ℕ → ℝ}
    (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k) {x y z g : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : IsDAMPlusRun m a η x y z g) (k : ℕ) (hk : 1 ≤ k) :
    x (k + 1) = (1 - (a (k + 1) / cumWeight a (k + 1)) ^ 2)⁻¹ •
      ((cumWeight a k / cumWeight a (k + 1)) • y (k + 1) +
        (a (k + 1) / cumWeight a (k + 1)) •
          ((1 / (cumWeight a (k + 1) * m)) •
            (z (k + 1) + m • ∑ i ∈ Finset.Icc 1 k, a i • x i))) := by
  have hk1 : 1 ≤ k + 1 := by omega
  have ha_all : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < a i := fun i hi => ha i (Finset.mem_Icc.mp hi).1
  have hAk : 0 < cumWeight a k := cumWeight_pos ha hk
  have hAk1 : 0 < cumWeight a (k + 1) := cumWeight_pos ha hk1
  have ha_k1 : 0 < a (k + 1) := ha (k + 1) hk1
  have hAk_eq : cumWeight a (k + 1) = cumWeight a k + a (k + 1) := by
    simpa using cumWeight_succ_sub (a := a) hk1
  have hr_lt1 : a (k + 1) / cumWeight a (k + 1) < 1 := by rw [div_lt_one hAk1]; linarith
  have hc_pos : 0 < 1 - (a (k + 1) / cumWeight a (k + 1)) ^ 2 := by
    have hr_nn : 0 ≤ a (k + 1) / cumWeight a (k + 1) := div_nonneg ha_k1.le hAk1.le
    nlinarith
  obtain ⟨_, _, _, hgrad, hsplit⟩ := (eq_4_7 hm a x (k + 1) hk1 ha_all).1 (z (k + 1)) _ rfl
  simp only [Nat.add_sub_cancel] at hsplit
  have h46a := (hrun (k + 1) hk1).1
  simp only [Nat.add_sub_cancel] at h46a
  rw [hgrad, hsplit, smul_add, ← add_assoc,
    smul_smul (a (k + 1) / cumWeight a (k + 1)) (a (k + 1) / cumWeight a (k + 1)), ← sq] at h46a
  set r := (cumWeight a k / cumWeight a (k + 1)) • y (k + 1) +
    (a (k + 1) / cumWeight a (k + 1)) •
      ((1 / (cumWeight a (k + 1) * m)) • (z (k + 1) + m • ∑ i ∈ Finset.Icc 1 k, a i • x i))
  have hlin : (1 - (a (k + 1) / cumWeight a (k + 1)) ^ 2) • x (k + 1) = r := by
    rw [sub_smul, one_smul]
    calc x (k + 1) - (a (k + 1) / cumWeight a (k + 1)) ^ 2 • x (k + 1)
        = (r + (a (k + 1) / cumWeight a (k + 1)) ^ 2 • x (k + 1)) -
            (a (k + 1) / cumWeight a (k + 1)) ^ 2 • x (k + 1) :=
          congrArg (· - (a (k + 1) / cumWeight a (k + 1)) ^ 2 • x (k + 1)) h46a
      _ = r := add_sub_cancel_right _ _
  rw [← hlin, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]

theorem moment_integrability_impl {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L δ sig2 : ℝ} (hm : 0 < m) (hmL : m ≤ L) (_hδ : 0 ≤ δ) (_hsig : 0 ≤ sig2)
    (hf : ClassF m L f) (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hrun : ∀ ω : Ω, IsDAMPlusRun m a η (fun k => x k ω) (fun k => y k ω) (fun k => z k ω)
      (fun k => g k ω))
    (hgrowth : GrowthCondition μ 𝒢 f x g δ sig2)
    (hx1 : StronglyMeasurable[𝒢 1] (x 1)) (hx1int : Integrable (fun ω => ‖x 1 ω‖ ^ 2) μ)
    (xstar : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 1 ≤ k) :
    StronglyMeasurable[𝒢 k] (x k) ∧
    Integrable (fun ω => ‖x k ω‖ ^ 2) μ ∧
    Integrable (fun ω => ‖g k ω‖ ^ 2) μ ∧
    Integrable (fun ω => ‖y (k + 1) ω‖ ^ 2) μ ∧
    Integrable (fun ω => ‖z (k + 1) ω‖ ^ 2) μ ∧
    Integrable (fun ω => f (x k ω)) μ ∧
    Integrable (fun ω => f (y (k + 1) ω)) μ ∧
    Integrable (fun ω => lowerL f m a (fun j => x j ω) (fun j => g j ω) xstar (k + 1)) μ ∧
    Integrable (fun ω => ‖gradient f (x k ω)‖ ^ 2) μ := by
  have hgrad_cont : Continuous (gradient f) := by
    have hlip : LipschitzWith ⟨L, (hm.trans_le hmL).le⟩ (gradient f) :=
      LipschitzWith.of_dist_le_mul fun u v => by
        rw [dist_eq_norm, dist_eq_norm]; exact classF_grad_lip hm hmL hf u v
    exact hlip.continuous
  have hf_cont : Continuous f := hf.1.continuous
  have hgrad_int_of_x : ∀ (j : ℕ), StronglyMeasurable[𝒢 j] (x j) →
      Integrable (fun ω => ‖x j ω‖ ^ 2) μ →
      Integrable (fun ω => ‖gradient f (x j ω)‖ ^ 2) μ := fun j hxm hxi => by
    have hgm : AEStronglyMeasurable (fun ω => gradient f (x j ω)) μ :=
      (hgrad_cont.comp_stronglyMeasurable (hxm.mono (𝒢.le j))).aestronglyMeasurable
    refine ((hxi.const_mul (2 * L ^ 2)).add (integrable_const (2 * ‖gradient f 0‖ ^ 2))).mono'
      (hgm.norm.pow 2) (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have hlip := classF_grad_lip hm hmL hf (x j ω) 0
    rw [sub_zero] at hlip
    have htri : ‖gradient f (x j ω)‖ ≤ L * ‖x j ω‖ + ‖gradient f 0‖ := by
      have := norm_le_norm_sub_add (gradient f (x j ω)) (gradient f 0)
      linarith
    nlinarith [norm_nonneg (gradient f (x j ω)), norm_nonneg (x j ω), norm_nonneg (gradient f 0),
      sq_nonneg (L * ‖x j ω‖ - ‖gradient f 0‖)]
  have hg_int_of_x : ∀ (j : ℕ), 1 ≤ j → StronglyMeasurable[𝒢 j] (x j) →
      Integrable (fun ω => ‖x j ω‖ ^ 2) μ →
      Integrable (fun ω => ‖g j ω‖ ^ 2) μ := fun j hj hxm hxi => by
    have hgr := hgrad_int_of_x j hxm hxi
    have hgm : AEStronglyMeasurable (g j) μ :=
      ((hgrowth j hj).1.mono (𝒢.le (j + 1))).aestronglyMeasurable
    have hgradm : AEStronglyMeasurable (fun ω => gradient f (x j ω)) μ :=
      (hgrad_cont.comp_stronglyMeasurable (hxm.mono (𝒢.le j))).aestronglyMeasurable
    have hdiff_m : AEStronglyMeasurable (fun ω => g j ω - gradient f (x j ω)) μ := hgm.sub hgradm
    have hadd := integrable_norm_sq_add hdiff_m hgradm (hgrowth j hj).2.1 hgr
    convert hadd using 1
    funext ω; simp
  have hmain : ∀ n : ℕ, 1 ≤ n →
      (∀ i ∈ Finset.Icc 1 n, StronglyMeasurable[𝒢 i] (x i) ∧ Integrable (fun ω => ‖x i ω‖ ^ 2) μ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ j ih =>
      intro hj1
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · intro i hi
        have hi1 : i = 1 := by simp only [Finset.mem_Icc] at hi; omega
        subst hi1; exact ⟨hx1, hx1int⟩
      · have ihj := ih hj_pos
        intro i hi
        have hi_le : i ≤ j + 1 := (Finset.mem_Icc.mp hi).2
        have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rcases eq_or_lt_of_le hi_le with rfl | hlt
        · have hx_meas : ∀ l ∈ Finset.Icc 1 j, StronglyMeasurable[𝒢 (j + 1)] (x l) := fun l hl =>
            (ihj l hl).1.mono (𝒢.mono (by have := (Finset.mem_Icc.mp hl).2; omega))
          have hg_meas : ∀ l ∈ Finset.Icc 1 j, StronglyMeasurable[𝒢 (j + 1)] (g l) := fun l hl =>
            (hgrowth l (Finset.mem_Icc.mp hl).1).1.mono (𝒢.mono (by have := (Finset.mem_Icc.mp hl).2; omega))
          have hxj := ihj j (Finset.mem_Icc.mpr ⟨hj_pos, le_rfl⟩)
          have hgj_int := hg_int_of_x j hj_pos hxj.1 hxj.2
          have hy_eq : y (j + 1) = fun ω => x j ω + (-η j) • g j ω :=
            funext fun ω => by
              have h := (hrun ω j hj_pos).2.2; dsimp only at h; rw [h, neg_smul, sub_eq_add_neg]
          have hy_meas : StronglyMeasurable[𝒢 (j + 1)] (y (j + 1)) := by
            rw [hy_eq]
            exact (hx_meas j (Finset.mem_Icc.mpr ⟨hj_pos, le_rfl⟩)).add
              ((hg_meas j (Finset.mem_Icc.mpr ⟨hj_pos, le_rfl⟩)).const_smul (-η j))
          have hy_int : Integrable (fun ω => ‖y (j + 1) ω‖ ^ 2) μ := by
            rw [hy_eq]
            exact integrable_norm_sq_add (hxj.1.mono (𝒢.le j)).aestronglyMeasurable
              (((hgrowth j hj_pos).1.mono (𝒢.le (j + 1))).const_smul (-η j)).aestronglyMeasurable
              hxj.2 (integrable_norm_sq_smul (-η j) hgj_int)
          have hz_eq : z (j + 1) = fun ω => -(∑ l ∈ Finset.Icc 1 j, a l • g l ω) :=
            funext fun ω => z_eq_neg_sum hm ha (hrun ω) j
          have hz_meas : StronglyMeasurable[𝒢 (j + 1)] (z (j + 1)) := by
            rw [hz_eq]
            have hsum : StronglyMeasurable[𝒢 (j + 1)] (fun ω => ∑ l ∈ Finset.Icc 1 j, a l • g l ω) := by
              have : (fun ω => ∑ l ∈ Finset.Icc 1 j, a l • g l ω) =
                  ∑ l ∈ Finset.Icc 1 j, fun ω => a l • g l ω := funext fun ω => by simp
              rw [this]
              exact Finset.stronglyMeasurable_sum _ fun l hl => (hg_meas l hl).const_smul (a l)
            exact hsum.neg
          have hz_int : Integrable (fun ω => ‖z (j + 1) ω‖ ^ 2) μ := by
            have heq : (fun ω => ‖z (j + 1) ω‖ ^ 2) =
                fun ω => ‖∑ l ∈ Finset.Icc 1 j, a l • g l ω‖ ^ 2 :=
              funext fun ω => by rw [hz_eq]; simp
            rw [heq]
            refine integrable_norm_sq_finset_sum (Finset.Icc 1 j) (fun l ω => a l • g l ω)
              (fun l hl => ((hg_meas l hl).mono (𝒢.le (j + 1))).const_smul (a l) |>.aestronglyMeasurable)
              (fun l hl => integrable_norm_sq_smul (a l)
                (hg_int_of_x l (Finset.mem_Icc.mp hl).1 (ihj l hl).1 (ihj l hl).2))
          have hS_meas : StronglyMeasurable[𝒢 (j + 1)] (fun ω => ∑ l ∈ Finset.Icc 1 j, a l • x l ω) := by
            have : (fun ω => ∑ l ∈ Finset.Icc 1 j, a l • x l ω) =
                ∑ l ∈ Finset.Icc 1 j, fun ω => a l • x l ω := funext fun ω => by simp
            rw [this]
            exact Finset.stronglyMeasurable_sum _ fun l hl => (hx_meas l hl).const_smul (a l)
          have hS_int : Integrable (fun ω => ‖∑ l ∈ Finset.Icc 1 j, a l • x l ω‖ ^ 2) μ :=
            integrable_norm_sq_finset_sum (Finset.Icc 1 j) (fun l ω => a l • x l ω)
              (fun l hl => (((ihj l hl).1.mono (𝒢.le l)).const_smul (a l)).aestronglyMeasurable)
              (fun l hl => integrable_norm_sq_smul (a l) (ihj l hl).2)
          set c0 : ℝ := (1 - (a (j + 1) / cumWeight a (j + 1)) ^ 2)⁻¹
          set c1 : ℝ := cumWeight a j / cumWeight a (j + 1)
          set c2 : ℝ := a (j + 1) / cumWeight a (j + 1)
          set c3 : ℝ := 1 / (cumWeight a (j + 1) * m)
          have hx_eq : x (j + 1) = fun ω => c0 • (c1 • y (j + 1) ω +
              c2 • (c3 • (z (j + 1) ω + m • ∑ l ∈ Finset.Icc 1 j, a l • x l ω))) :=
            funext fun ω => x_succ_formula hm ha (hrun ω) j hj_pos
          have hzS_meas : StronglyMeasurable[𝒢 (j + 1)]
              (fun ω => z (j + 1) ω + m • ∑ l ∈ Finset.Icc 1 j, a l • x l ω) :=
            hz_meas.add (hS_meas.const_smul m)
          have hterm2_meas : StronglyMeasurable[𝒢 (j + 1)]
              (fun ω => c2 • (c3 • (z (j + 1) ω + m • ∑ l ∈ Finset.Icc 1 j, a l • x l ω))) :=
            (hzS_meas.const_smul c3).const_smul c2
          constructor
          · rw [hx_eq]
            exact ((hy_meas.const_smul c1).add hterm2_meas).const_smul c0
          · rw [hx_eq]
            refine integrable_norm_sq_smul c0 ?_
            refine integrable_norm_sq_add
              ((hy_meas.mono (𝒢.le (j + 1))).const_smul c1).aestronglyMeasurable
              (hterm2_meas.mono (𝒢.le (j + 1))).aestronglyMeasurable
              (integrable_norm_sq_smul c1 hy_int) ?_
            refine integrable_norm_sq_smul c2 (integrable_norm_sq_smul c3 ?_)
            exact integrable_norm_sq_add (hz_meas.mono (𝒢.le (j + 1))).aestronglyMeasurable
              ((hS_meas.mono (𝒢.le (j + 1))).const_smul m).aestronglyMeasurable
              hz_int (integrable_norm_sq_smul m hS_int)
        · exact ihj i (Finset.mem_Icc.mpr ⟨hi_ge, by omega⟩)
  have hall := hmain k hk
  have hxk := hall k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  have hgradk_int := hgrad_int_of_x k hxk.1 hxk.2
  have hgk_int := hg_int_of_x k hk hxk.1 hxk.2
  have hy_eq : y (k + 1) = fun ω => x k ω + (-η k) • g k ω :=
    funext fun ω => by
      have h := (hrun ω k hk).2.2; dsimp only at h; rw [h, neg_smul, sub_eq_add_neg]
  have hy_meas : AEStronglyMeasurable (y (k + 1)) μ := by
    rw [hy_eq]
    exact (hxk.1.mono (𝒢.le k)).aestronglyMeasurable.add
      (((hgrowth k hk).1.mono (𝒢.le (k + 1))).const_smul (-η k)).aestronglyMeasurable
  have hy_int : Integrable (fun ω => ‖y (k + 1) ω‖ ^ 2) μ := by
    rw [hy_eq]
    exact integrable_norm_sq_add (hxk.1.mono (𝒢.le k)).aestronglyMeasurable
      (((hgrowth k hk).1.mono (𝒢.le (k + 1))).const_smul (-η k)).aestronglyMeasurable
      hxk.2 (integrable_norm_sq_smul (-η k) hgk_int)
  have hz_eq : z (k + 1) = fun ω => -(∑ i ∈ Finset.Icc 1 k, a i • g i ω) :=
    funext fun ω => z_eq_neg_sum hm ha (hrun ω) k
  have hg_aem : ∀ i ∈ Finset.Icc 1 k, AEStronglyMeasurable (g i) μ := fun i hi =>
    ((hgrowth i (Finset.mem_Icc.mp hi).1).1.mono (𝒢.le (i + 1))).aestronglyMeasurable
  have hx_aem : ∀ i ∈ Finset.Icc 1 k, AEStronglyMeasurable (x i) μ := fun i hi =>
    ((hall i hi).1.mono (𝒢.le i)).aestronglyMeasurable
  have hz_aem : AEStronglyMeasurable (z (k + 1)) μ := by
    rw [hz_eq]
    have hsum : AEStronglyMeasurable (fun ω => ∑ i ∈ Finset.Icc 1 k, a i • g i ω) μ := by
      have : (fun ω => ∑ i ∈ Finset.Icc 1 k, a i • g i ω) =
          ∑ i ∈ Finset.Icc 1 k, fun ω => a i • g i ω := funext fun ω => by simp
      rw [this]; exact Finset.aestronglyMeasurable_sum _ fun i hi => (hg_aem i hi).const_smul (a i)
    exact hsum.neg
  have hz_int : Integrable (fun ω => ‖z (k + 1) ω‖ ^ 2) μ := by
    have heq : (fun ω => ‖z (k + 1) ω‖ ^ 2) =
        fun ω => ‖∑ i ∈ Finset.Icc 1 k, a i • g i ω‖ ^ 2 :=
      funext fun ω => by rw [hz_eq]; simp
    rw [heq]
    exact integrable_norm_sq_finset_sum (Finset.Icc 1 k) (fun i ω => a i • g i ω)
      (fun i hi => (hg_aem i hi).const_smul (a i))
      (fun i hi => integrable_norm_sq_smul (a i)
        (hg_int_of_x i (Finset.mem_Icc.mp hi).1 (hall i hi).1 (hall i hi).2))
  have hf_int_of_u : ∀ (u : Ω → EuclideanSpace ℝ (Fin d)),
      AEStronglyMeasurable u μ → Integrable (fun ω => ‖u ω‖ ^ 2) μ →
      Integrable (fun ω => f (u ω)) μ := fun u hum hui => by
    refine ((integrable_const (|f 0| + ‖gradient f 0‖)).add
      (hui.const_mul (‖gradient f 0‖ + L / 2))).mono'
      (hf_cont.comp_aestronglyMeasurable hum) (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]; exact classF_f_abs_bound hm hmL hf (u ω)
  have hfxk_int := hf_int_of_u (x k) (hxk.1.mono (𝒢.le k)).aestronglyMeasurable hxk.2
  have hfyk1_int := hf_int_of_u (y (k + 1)) hy_meas hy_int
  have hL_int : Integrable (fun ω => lowerL f m a (fun j => x j ω) (fun j => g j ω) xstar (k + 1)) μ := by
    have ha_all : ∀ i ∈ Finset.Icc 1 k, 0 < a i := fun i hi => ha i (Finset.mem_Icc.mp hi).1
    let u : Ω → EuclideanSpace ℝ (Fin d) := fun ω =>
      (1 / (cumWeight a k * m)) • (z (k + 1) ω + m • ∑ i ∈ Finset.Icc 1 k, a i • x i ω)
    have hS_aem : AEStronglyMeasurable (fun ω => ∑ i ∈ Finset.Icc 1 k, a i • x i ω) μ := by
      have : (fun ω => ∑ i ∈ Finset.Icc 1 k, a i • x i ω) =
          ∑ i ∈ Finset.Icc 1 k, fun ω => a i • x i ω := funext fun ω => by simp
      rw [this]; exact Finset.aestronglyMeasurable_sum _ fun i hi => (hx_aem i hi).const_smul (a i)
    have hS_int : Integrable (fun ω => ‖∑ i ∈ Finset.Icc 1 k, a i • x i ω‖ ^ 2) μ :=
      integrable_norm_sq_finset_sum (Finset.Icc 1 k) (fun i ω => a i • x i ω)
        (fun i hi => (hx_aem i hi).const_smul (a i))
        (fun i hi => integrable_norm_sq_smul (a i) (hall i hi).2)
    have hu_aem : AEStronglyMeasurable u μ :=
      (hz_aem.add (hS_aem.const_smul m)).const_smul (1 / (cumWeight a k * m))
    have hu_int : Integrable (fun ω => ‖u ω‖ ^ 2) μ :=
      integrable_norm_sq_smul _ (integrable_norm_sq_add hz_aem (hS_aem.const_smul m)
        hz_int (integrable_norm_sq_smul m hS_int))
    have hphiStar_eq : (fun ω => phiStar m a (fun j => x j ω) k
          (-(∑ i ∈ Finset.Icc 1 k, a i • g i ω))) =
        fun ω => inner ℝ (z (k + 1) ω) (u ω) -
          ∑ i ∈ Finset.Icc 1 k, a i * m / 2 * ‖u ω - x i ω‖ ^ 2 := by
      funext ω
      have hzk : -(∑ i ∈ Finset.Icc 1 k, a i • g i ω) = z (k + 1) ω :=
        (z_eq_neg_sum hm ha (hrun ω) k).symm
      rw [hzk]
      have hval := ((eq_4_7 hm a (fun j => x j ω) k hk ha_all).1 (z (k + 1) ω) (u ω) rfl).2.2.1
      rw [hval]; rfl
    have hphiStar_int : Integrable (fun ω => phiStar m a (fun j => x j ω) k
        (-(∑ i ∈ Finset.Icc 1 k, a i • g i ω))) μ := by
      rw [hphiStar_eq]
      refine (integrable_inner_of_norm_sq hz_aem hu_aem hz_int hu_int).sub ?_
      refine integrable_finsetSum _ fun i hi => ?_
      have hsub_int : Integrable (fun ω => ‖u ω - x i ω‖ ^ 2) μ := by
        have : (fun ω => ‖u ω - x i ω‖ ^ 2) = fun ω => ‖u ω + (-1 : ℝ) • x i ω‖ ^ 2 :=
          funext fun ω => by simp [sub_eq_add_neg]
        rw [this]
        exact integrable_norm_sq_add hu_aem ((hx_aem i hi).const_smul (-1 : ℝ)) hu_int
          (integrable_norm_sq_smul (-1 : ℝ) (hall i hi).2)
      exact hsub_int.const_mul (a i * m / 2)
    have hterm1 : Integrable (fun ω => ∑ i ∈ Finset.Icc 1 k,
        a i * (f (x i ω) - inner ℝ (g i ω - gradient f (x i ω)) (xstar - x i ω))) μ := by
      refine integrable_finsetSum _ fun i hi => ?_
      have hfxi := hf_int_of_u (x i) (hx_aem i hi) (hall i hi).2
      have hdiff_m : AEStronglyMeasurable (fun ω => g i ω - gradient f (x i ω)) μ :=
        (hg_aem i hi).sub (hgrad_cont.comp_aestronglyMeasurable (hx_aem i hi))
      have hxs_m : AEStronglyMeasurable (fun ω => xstar - x i ω) μ :=
        aestronglyMeasurable_const.sub (hx_aem i hi)
      have hxs_int : Integrable (fun ω => ‖xstar - x i ω‖ ^ 2) μ := by
        have : (fun ω => ‖xstar - x i ω‖ ^ 2) = fun ω => ‖xstar + (-1 : ℝ) • x i ω‖ ^ 2 :=
          funext fun ω => by simp [sub_eq_add_neg]
        rw [this]
        exact integrable_norm_sq_add aestronglyMeasurable_const
          ((hx_aem i hi).const_smul (-1 : ℝ)) (integrable_const _)
          (integrable_norm_sq_smul (-1 : ℝ) (hall i hi).2)
      have hin := integrable_inner_of_norm_sq hdiff_m hxs_m
        (hgrowth i (Finset.mem_Icc.mp hi).1).2.1 hxs_int
      exact (hfxi.sub hin).const_mul (a i)
    have hterm3 : Integrable (fun ω => ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i ω) (x i ω)) μ := by
      refine integrable_finsetSum _ fun i hi => ?_
      have hgi := hg_int_of_x i (Finset.mem_Icc.mp hi).1 (hall i hi).1 (hall i hi).2
      exact (integrable_inner_of_norm_sq (hg_aem i hi) (hx_aem i hi) hgi (hall i hi).2).const_mul (a i)
    unfold lowerL
    simp only [Nat.add_sub_cancel]
    exact ((hterm1.const_mul _).sub (hphiStar_int.const_mul _)).sub (hterm3.const_mul _)
  exact ⟨hxk.1, hxk.2, hgk_int, hy_int, hz_int, hfxk_int, hfyk1_int, hL_int, hgradk_int⟩

end AccelSGDGrowthMomInt

open MeasureTheory AccelSGDGrowth

theorem solution {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m L δ sig2 : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hδ : 0 ≤ δ) (hsig : 0 ≤ sig2)
    (hf : ClassF m L f) (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hrun : ∀ ω : Ω, IsDAMPlusRun m a η (fun k => x k ω) (fun k => y k ω) (fun k => z k ω)
      (fun k => g k ω))
    (hgrowth : GrowthCondition μ 𝒢 f x g δ sig2)
    (hx1 : StronglyMeasurable[𝒢 1] (x 1)) (hx1int : Integrable (fun ω => ‖x 1 ω‖ ^ 2) μ)
    (xstar : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 1 ≤ k) :
    StronglyMeasurable[𝒢 k] (x k) ∧
    Integrable (fun ω => ‖x k ω‖ ^ 2) μ ∧
    Integrable (fun ω => ‖g k ω‖ ^ 2) μ ∧
    Integrable (fun ω => ‖y (k + 1) ω‖ ^ 2) μ ∧
    Integrable (fun ω => ‖z (k + 1) ω‖ ^ 2) μ ∧
    Integrable (fun ω => f (x k ω)) μ ∧
    Integrable (fun ω => f (y (k + 1) ω)) μ ∧
    Integrable (fun ω => lowerL f m a (fun j => x j ω) (fun j => g j ω) xstar (k + 1)) μ ∧
    Integrable (fun ω => ‖gradient f (x k ω)‖ ^ 2) μ :=
  AccelSGDGrowthMomInt.moment_integrability_impl hm hmL hδ hsig hf a η ha x y z g hrun hgrowth
    hx1 hx1int xstar k hk
