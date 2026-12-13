-- Prove2me | solution 1 for MindUploadingTheory.rate_network_global_solution
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T02:08:21.403469+00:00
-- url     : https://prove2.me/submissions/e8306503-bd71-43b5-91e6-66b84015b7ba

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Definitions.hex_78.hex_41.Def_MUT_RateNetwork
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open MindUploadingTheory
open scoped BigOperators

private noncomputable def rateAct {n : ℕ} (W : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ) (σ : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  σ ((∑ j, W i j * x j) + b i)

private theorem rateAct_bound {n : ℕ} (L ρ : ℝ) (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (σ : ℝ → ℝ)
    (hLip : ∀ s t, |σ s - σ t| ≤ L * |s-t|)
    (hrows : ∀ i, L * (∑ j, |W i j|) ≤ ρ) (x y : Fin n → ℝ) :
    ‖rateAct W b σ x - rateAct W b σ y‖ ≤ ρ * ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hρ (norm_nonneg _))).mpr
  intro i
  have hdiff : ((∑ j, W i j * x j) + b i) - ((∑ j, W i j * y j) + b i) =
      ∑ j, W i j * (x j - y j) := by
    calc
      _ = (∑ j, W i j * x j) - (∑ j, W i j * y j) := by ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have h := hLip ((∑ j, W i j * x j) + b i) ((∑ j, W i j * y j) + b i)
  rw [hdiff] at h
  have hsum : |∑ j, W i j * (x j - y j)| ≤ (∑ j, |W i j|) * ‖x-y‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x-y) j
  rw [Real.norm_eq_abs, Pi.sub_apply]
  apply h.trans
  calc
    _ ≤ L * ((∑ j, |W i j|) * ‖x-y‖) := mul_le_mul_of_nonneg_left hsum hL
    _ = (L * (∑ j, |W i j|)) * ‖x-y‖ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hrows i) (norm_nonneg _)


open Set Filter Metric
open scoped NNReal Topology

private theorem bounded_global_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E → E) (K B : ℝ≥0) (hK : LipschitzWith K F)
    (hB : ∀ x, ‖F x‖ ≤ B) (x0 : E) :
    ∃ x : ℝ → E, x 0 = x0 ∧ ∀ t, HasDerivAt x (F (x t)) t := by
  classical
  let T (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1
  have hT (n : ℕ) : 0 < (T n : ℝ) := by
    change 0 < (n : ℝ) + 1
    positivity
  have hTmono {n m : ℕ} (hnm : n ≤ m) : (T n : ℝ) ≤ (T m : ℝ) := by
    change (n : ℝ) + 1 ≤ (m : ℝ) + 1
    have h : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    linarith
  have hloc (n : ℕ) :
      ∃ f : ℝ → E, f 0 = x0 ∧ ∀ t ∈ Ioo (-(T n : ℝ)) (T n), HasDerivAt f (F (f t)) t := by
    let t₀ : Set.Icc (-(T n : ℝ)) (T n) := ⟨0, ⟨by linarith [hT n], (hT n).le⟩⟩
    have hpl : IsPicardLindelof (fun _ => F) t₀ x0 (B*T n) 0 B K := by
      refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ x _ => hB x, ?_⟩
      change (B : ℝ) * max ((T n : ℝ) - 0) (0 - -(T n : ℝ)) ≤ ((B * T n : ℝ≥0) : ℝ) - 0
      simp
    obtain ⟨f, hf, hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨f, hf, fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose f hf hfd using hloc
  have hzero (n : ℕ) : (0 : ℝ) ∈ Ioo (-(T n : ℝ)) (T n) := ⟨by linarith [hT n], hT n⟩
  have hcons {n m : ℕ} (hnm : n ≤ m) :
      EqOn (f n) (f m) (Ioo (-(T n : ℝ)) (T n)) := by
    have hs : Ioo (-(T n : ℝ)) (T n) ⊆ Ioo (-(T m : ℝ)) (T m) := by
      intro t ht
      exact ⟨(neg_le_neg (hTmono hnm)).trans_lt ht.1, ht.2.trans_le (hTmono hnm)⟩
    exact ODE_solution_unique_of_mem_Ioo
      (v := fun _ => F) (s := fun _ => Set.univ)
      (fun _ _ => hK.lipschitzOnWith) (hzero n)
      (fun t ht => ⟨hfd n t ht, Set.mem_univ _⟩)
      (fun t ht => ⟨hfd m t (hs ht), Set.mem_univ _⟩) ((hf n).trans (hf m).symm)
  have hN (t : ℝ) : ∃ n : ℕ, |t| < (T n : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    refine ⟨n, ?_⟩
    change |t| < (n : ℝ) + 1
    linarith
  choose k hk using hN
  let x (t : ℝ) := f (k t) t
  have hkI (t : ℝ) : t ∈ Ioo (-(T (k t) : ℝ)) (T (k t)) := abs_lt.mp (hk t)
  have hlocal (n : ℕ) : EqOn x (f n) (Ioo (-(T n : ℝ)) (T n)) := by
    intro t ht
    change f (k t) t = f n t
    rcases le_total (k t) n with h | h
    · exact hcons h (hkI t)
    · exact (hcons h ht).symm
  refine ⟨x, hf (k 0), ?_⟩
  intro t
  have hv := hfd (k t) t (hkI t)
  have hug : x =ᶠ[𝓝 t] f (k t) := by
    filter_upwards [Ioo_mem_nhds (hkI t).1 (hkI t).2] with u hu
    exact hlocal (k t) hu
  exact hv.congr_of_eventuallyEq hug

private theorem scalar_nonnegative_forward (f g : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (g t) t)
    (hsgn : ∀ t, 0 ≤ t → f t < 0 → 0 ≤ g t) (h0 : 0 ≤ f 0) :
    ∀ t, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  by_contra! hneg
  let S : Set ℝ := Icc 0 t ∩ {s | f s = 0}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' ht hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f t) (f 0) from ⟨hneg.le,h0⟩)
  have hSnon : S.Nonempty := ⟨u, ⟨hu,hfu⟩⟩
  let a := sSup S
  have ha : a ∈ S := hs.sSup_mem hSnon
  have ha0 : 0 ≤ a := ha.1.1
  have hat : a ≤ t := ha.1.2
  have hfa : f a = 0 := ha.2
  have hbelow (v : ℝ) (hv : v ∈ interior (Icc a t)) : f v < 0 := by
    rw [interior_Icc] at hv
    by_contra! hp
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hv.2.le hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f t) (f v) from ⟨hneg.le,hp⟩)
    have hmem : w ∈ S := ⟨⟨ha0.trans (hv.1.le.trans hw.1), hw.2⟩, hfw⟩
    exact (not_le_of_gt (hv.1.trans_le hw.1)) (le_csSup hs.bddAbove hmem)
  have hm : MonotoneOn f (Icc a t) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc a t) hf.continuousOn
    (fun v hv => (hd v (ha0.trans (interior_subset hv).1)).hasDerivWithinAt)
    (fun v hv => hsgn v (ha0.trans (interior_subset hv).1) (hbelow v hv))
  exact (not_le_of_gt hneg) (hfa ▸ hm ⟨le_rfl,hat⟩ ⟨hat,le_rfl⟩ hat)

private def clamp (x : ℝ) : ℝ := min 1 (max 0 x)

private theorem clamp_range (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem clamp_lip (x y : ℝ) : |clamp x - clamp y| ≤ |x-y| := by
  have hmax (u v : ℝ) : |max 0 u - max 0 v| ≤ |u-v| := by
    have hu := le_abs_self (u-v)
    have hv := neg_le_abs (u-v)
    rcases le_total u 0 with h₁ | h₁ <;> rcases le_total v 0 with h₂ | h₂
    all_goals simp only [max_eq_left, max_eq_right, h₁, h₂, abs_le]
    all_goals constructor <;> linarith
  have hmin (u v : ℝ) : |min 1 u - min 1 v| ≤ |u-v| := by
    have hu := le_abs_self (u-v)
    have hv := neg_le_abs (u-v)
    rcases le_total u 1 with h₁ | h₁ <;> rcases le_total v 1 with h₂ | h₂
    all_goals simp only [min_eq_left, min_eq_right, h₁, h₂, abs_le]
    all_goals constructor <;> linarith
  exact (hmin (max 0 x) (max 0 y)).trans (hmax x y)

set_option linter.unusedVariables false in
theorem solution (n : ℕ)
    (tau L : ℝ) (htau : 0 < tau) (hL : 0 ≤ L)
    (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (sigma : ℝ → ℝ)
    (hsigma : ∀ s, 0 ≤ sigma s ∧ sigma s ≤ 1)
    (hLip : ∀ s t, |sigma s - sigma t| ≤ L * |s-t|)
    (x0 : Fin n → ℝ) (hx0 : InRateCube x0) :
    ∃ x : ℝ → Fin n → ℝ,
      IsRateTrajectory tau W b sigma x ∧ x 0 = x0 ∧
      (∀ t, 0 ≤ t → InRateCube (x t)) ∧
      (∀ y, IsRateTrajectory tau W b sigma y → y 0 = x0 →
        ∀ t, 0 ≤ t → y t = x t) := by
  let A := L * (∑ i, ∑ j, |W i j|)
  have hA : 0 ≤ A := mul_nonneg hL (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hrows (i : Fin n) : L * (∑ j, |W i j|) ≤ A :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (s := Finset.univ)
      (fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg (W j k))
      (Finset.mem_univ i)) hL
  let F (c : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) := (-c (x i) + rateAct W b sigma x i) / tau
  let K : ℝ≥0 := ⟨(1+A)/tau, div_nonneg (add_nonneg zero_le_one hA) htau.le⟩
  have hF (c : ℝ → ℝ) (hc : ∀ x y, |c x - c y| ≤ |x-y|) : LipschitzWith K (F c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))).mpr
    intro i
    have ha := (norm_le_pi_norm (rateAct W b sigma x - rateAct W b sigma y) i).trans
      (rateAct_bound L A hL hA W b sigma hLip hrows x y)
    simp only [Pi.sub_apply, Real.norm_eq_abs] at ha
    have hl := (hc (x i) (y i)).trans
      (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x-y) i)
    have heq : F c x i - F c y i =
        (-(c (x i) - c (y i)) + (rateAct W b sigma x i - rateAct W b sigma y i)) / tau := by
      dsimp [F]
      ring
    rw [Pi.sub_apply, Real.norm_eq_abs, heq, abs_div, abs_of_pos htau]
    apply (div_le_iff₀ htau).mpr
    rw [show (K : ℝ) * ‖x-y‖ * tau = ‖x-y‖ + A * ‖x-y‖ by
      change (1+A)/tau * ‖x-y‖ * tau = ‖x-y‖ + A * ‖x-y‖
      field_simp [htau.ne'] <;> ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hl ha)
  let B : ℝ≥0 := ⟨1/tau, div_nonneg zero_le_one htau.le⟩
  have hB (x : Fin n → ℝ) : ‖F clamp x‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg B.coe_nonneg).mpr
    intro i
    change ‖(-clamp (x i) + rateAct W b sigma x i) / tau‖ ≤ 1 / tau
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htau]
    apply div_le_div_of_nonneg_right _ htau.le
    apply abs_le.mpr
    have h := clamp_range (x i)
    have h' : 0 ≤ rateAct W b sigma x i ∧ rateAct W b sigma x i ≤ 1 := hsigma _
    exact ⟨by linarith [h.2,h'.1], by linarith [h.1,h'.2]⟩
  obtain ⟨x, hx, hdx⟩ := bounded_global_curve (F clamp) K B (hF clamp clamp_lip) hB x0
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hdx t).continuousAt
  have hcube (t : ℝ) (ht : 0 ≤ t) : InRateCube (x t) := by
    intro i
    have hdi (s : ℝ) := hasDerivAt_pi.mp (hdx s) i
    have hxz : 0 ≤ x 0 i := hx ▸ (hx0 i).1
    have hxu : 0 ≤ 1 - x 0 i := sub_nonneg.mpr (hx ▸ (hx0 i).2)
    have hc : Continuous (fun s => x s i) := (continuous_apply i).comp hxc
    have hu (s : ℝ) : 0 ≤ rateAct W b sigma (x s) i ∧ rateAct W b sigma (x s) i ≤ 1 := hsigma _
    have hlow := scalar_nonnegative_forward (fun s => x s i) (fun s => F clamp (x s) i) hc
      (fun s _ => hdi s) (fun s _ h => by
        have hcl : clamp (x s i) = 0 := by simp [clamp, max_eq_left h.le]
        change 0 ≤ (-clamp (x s i) + rateAct W b sigma (x s) i) / tau
        rw [hcl, neg_zero, zero_add]
        exact div_nonneg (hu s).1 htau.le) hxz t ht
    have hHigh := scalar_nonnegative_forward (fun s => 1 - x s i)
      (fun s => -F clamp (x s) i) (continuous_const.sub hc)
      (fun s _ => by
        convert ((hasDerivAt_const s (1 : ℝ)).sub (hdi s)) using 1 <;> first | rfl | simp)
      (fun s _ h => by
        have h' : 1 ≤ x s i := by linarith
        have hcl : clamp (x s i) = 1 := by
          unfold clamp
          exact min_eq_left (h'.trans (le_max_right _ _))
        change 0 ≤ -((-clamp (x s i) + rateAct W b sigma (x s) i) / tau)
        rw [hcl]
        exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [(hu s).2]) htau.le))
      hxu t ht
    exact ⟨hlow, sub_nonneg.mp hHigh⟩
  have hdx' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt x (F id (x t)) t := by
    have he : F clamp (x t) = F id (x t) := by
      funext i
      have h := hcube t ht i
      simp [F, clamp, max_eq_right h.1, min_eq_right h.2]
    rw [← he]
    exact hdx t
  refine ⟨x, ⟨hxc, fun t ht i => hasDerivAt_pi.mp (hdx' t ht) i⟩, hx, hcube, ?_⟩
  intro y hy hy0 t ht
  have hdy (s : ℝ) (hs : 0 ≤ s) : HasDerivAt y (F id (y s)) s :=
    hasDerivAt_pi.mpr (hy.2 s hs)
  have hh := ODE_solution_unique (v := fun _ => F id) (a := 0) (b := t)
    (fun _ => hF id (fun _ _ => le_rfl)) hy.1.continuousOn
    (fun s hs => (hdy s hs.1).hasDerivWithinAt) hxc.continuousOn
    (fun s hs => (hdx' s hs.1).hasDerivWithinAt) (hy0.trans hx.symm)
  exact hh ⟨ht, le_rfl⟩
