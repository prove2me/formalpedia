-- Prove2me | solution 1 for ParallelLpSCO.EpochDA.lemma_26
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:07:34.172551+00:00
-- url     : https://prove2.me/submissions/401cbd04-03d0-43e7-ac3f-aa945dca2eb8

import Mathlib
import Definitions.hex_22.hex_e3.Def_ParallelLpSCO_EpochDA_Basics

open MeasureTheory ParallelLpSCO.EpochDA

namespace L26

local notation "lp" => ParallelLpSCO.EpochDA.lpNorm

lemma lp_nonneg {d : ℕ} (p : ℝ) (x : Vec d) : 0 ≤ lp p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma lp_add {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : Vec d) : lp p (x + y) ≤ lp p x + lp p y := by
  unfold ParallelLpSCO.EpochDA.lpNorm
  simpa using Real.Lp_add_le Finset.univ x y hp

lemma lp_smul {d : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (x : Vec d) : lp p (c • x) = |c| * lp p x := by
  unfold ParallelLpSCO.EpochDA.lpNorm
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  simp_rw [Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one]

lemma lp_neg {d : ℕ} {p : ℝ} (x : Vec d) : lp p (-x) = lp p x := by
  unfold ParallelLpSCO.EpochDA.lpNorm; simp

lemma lp_sub_comm {d : ℕ} {p : ℝ} (x y : Vec d) : lp p (x - y) = lp p (y - x) := by
  rw [← neg_sub, lp_neg]

lemma abs_le_lp {d : ℕ} {p : ℝ} (hp : 0 < p) (x : Vec d) (i : Fin d) : |x i| ≤ lp p x := by
  unfold ParallelLpSCO.EpochDA.lpNorm
  calc |x i| = (|x i| ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ _ := by
        apply Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) _ (by positivity)
        exact Finset.single_le_sum (f := fun j => |x j| ^ p)
          (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)

lemma lp_continuous {d : ℕ} {p : ℝ} (hp : 0 < p) : Continuous (fun x : Vec d => lp p x) := by
  unfold ParallelLpSCO.EpochDA.lpNorm
  apply Continuous.rpow_const
  · exact continuous_finset_sum _ fun i _ =>
      (continuous_apply i).abs.rpow_const fun _ => Or.inr hp.le
  · intro _; right; positivity

lemma lp_sub_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : Vec d) : |lp p x - lp p y| ≤ lp p (x - y) := by
  rw [abs_sub_le_iff]; constructor
  · have := lp_add hp (x - y) y; simp at this; linarith
  · have := lp_add hp (y - x) x; simp at this; rw [lp_sub_comm]; linarith

lemma holder {d : ℕ} {p : ℝ} (hp : 1 < p) (v h : Vec d) :
    ∑ i, v i * h i ≤ lp (conjExp p) v * lp p h := by
  have hc : p.HolderConjugate (conjExp p) := by
    unfold conjExp; exact Real.HolderConjugate.conjExponent hp
  have := Real.inner_le_Lp_mul_Lq Finset.univ h v hc
  unfold ParallelLpSCO.EpochDA.lpNorm
  rw [mul_comm]; simpa [mul_comm] using this

lemma conj_gt {p : ℝ} (hp : 1 < p) : 1 < conjExp p := by
  unfold conjExp; rw [lt_div_iff₀ (by linarith)]; linarith

lemma convex_lp_sub {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (c : Vec d) :
    ConvexOn ℝ Set.univ (fun x : Vec d => lp p (x - c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have e : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    rw [smul_sub, smul_sub]
    have : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [this]
    abel
  simp only [smul_eq_mul]
  rw [e]
  refine (lp_add hp _ _).trans ?_
  rw [lp_smul (by linarith), lp_smul (by linarith), abs_of_nonneg ha, abs_of_nonneg hb]

lemma hc_of {p : ℝ} (hp : 1 < p) : p.HolderConjugate (conjExp p) := by
  unfold conjExp; exact Real.HolderConjugate.conjExponent hp

lemma rpow_le_one_add {a q : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ q) : a ≤ 1 + a ^ q := by
  rcases le_or_gt a 1 with h | h
  · have := Real.rpow_nonneg ha q; linarith
  · have := Real.self_le_rpow_of_one_le h.le hq; linarith

/-- integrability facts from a finite q-moment -/
lemma oracle_int {d : ℕ} {p L : ℝ} (hp : 1 < p) (hL : 0 < L) (g : unitInterval → Vec d)
    (hm : AEStronglyMeasurable g volume)
    (hq : ∫⁻ u, ENNReal.ofReal (lp (conjExp p) (g u) ^ conjExp p) ≤ ENNReal.ofReal (L ^ conjExp p)) :
    Integrable (fun u => lp (conjExp p) (g u) ^ conjExp p) ∧
    (∫ u, lp (conjExp p) (g u) ^ conjExp p) ≤ L ^ conjExp p ∧
    Integrable (fun u => lp (conjExp p) (g u)) ∧
    (∫ u, lp (conjExp p) (g u)) ≤ L ∧
    Integrable g := by
  set q := conjExp p with hqdef
  have hq1 : 1 < q := conj_gt hp
  have hc := hc_of hp
  have hNm : AEStronglyMeasurable (fun u => lp q (g u)) volume :=
    (lp_continuous (by linarith)).comp_aestronglyMeasurable hm
  have hNqm : AEStronglyMeasurable (fun u => lp q (g u) ^ q) volume :=
    (by
      have : Continuous (fun x : Vec d => lp q x ^ q) :=
        (lp_continuous (by linarith)).rpow_const fun _ => Or.inr (by linarith)
      exact this.comp_aestronglyMeasurable hm)
  have hI1 : Integrable (fun u => lp q (g u) ^ q) := by
    refine ⟨hNqm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun u =>
      Real.rpow_nonneg (lp_nonneg _ _) _)]
    exact lt_of_le_of_lt hq ENNReal.ofReal_lt_top
  have hI2 : (∫ u, lp q (g u) ^ q) ≤ L ^ q := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun u =>
      Real.rpow_nonneg (lp_nonneg _ _) _) hNqm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hq
  have hI3 : Integrable (fun u => lp q (g u)) := by
    refine Integrable.mono' ((integrable_const (1:ℝ)).add hI1) hNm
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (lp_nonneg _ _)]
    exact rpow_le_one_add (lp_nonneg _ _) hq1.le
  have hI4 : (∫ u, lp q (g u)) ≤ L := by
    have hy : ∀ u, lp q (g u) * L ^ (q - 1) ≤ lp q (g u) ^ q / q + (L ^ (q - 1)) ^ p / p :=
      fun u => Real.young_inequality_of_nonneg (lp_nonneg _ _) (by positivity) hc.symm
    have hLp : (L ^ (q - 1)) ^ p = L ^ q := by
      rw [← Real.rpow_mul hL.le]; congr 1
      have hp1 : p - 1 ≠ 0 := by linarith
      rw [hqdef]; unfold conjExp; field_simp; ring
    have := integral_mono (hI3.mul_const _) ((hI1.div_const q).add (integrable_const _)) hy
    simp only [Pi.add_apply] at this
    rw [integral_mul_const, integral_add (hI1.div_const q) (integrable_const _), integral_div,
      integral_const] at this
    simp only [probReal_univ, one_smul, hLp] at this
    have h2 : (∫ u, lp q (g u)) * L ^ (q - 1) ≤ L ^ q / q + L ^ q / p := by
      refine this.trans ?_
      gcongr
    have h3 : L ^ q / q + L ^ q / p = L ^ q := by
      calc L ^ q / q + L ^ q / p = L ^ q * (p⁻¹ + q⁻¹) := by ring
        _ = L ^ q := by rw [hqdef, hc.inv_add_inv_eq_one, mul_one]
    rw [h3] at h2
    have h4 : L ^ q = L * L ^ (q - 1) := by
      rw [← Real.rpow_one_add' hL.le (by linarith)]; norm_num
    rw [h4] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hI5 : Integrable g := by
    refine Integrable.mono' hI3 hm (Filter.Eventually.of_forall fun u => ?_)
    refine (pi_norm_le_iff_of_nonneg (lp_nonneg _ _)).2 fun i => ?_
    rw [Real.norm_eq_abs]; exact abs_le_lp (by linarith) _ _
  exact ⟨hI1, hI2, hI3, hI4, hI5⟩

lemma pair_le {d : ℕ} {p L : ℝ} (hp : 1 < p) (g : unitInterval → Vec d) (hg : Integrable g)
    (hN : Integrable (fun u => lp (conjExp p) (g u))) (hNL : (∫ u, lp (conjExp p) (g u)) ≤ L)
    (h : Vec d) : |∑ i, (∫ u, g u) i * h i| ≤ L * lp p h := by
  have hev := Integrable.eval hg
  simp_rw [eval_integral hev]
  · simp_rw [← integral_mul_const]
    rw [← integral_finset_sum _ fun i _ => (hev i).mul_const (h i)]
    refine (abs_integral_le_integral_abs).trans ?_
    have hb : ∀ u, |∑ i, g u i * h i| ≤ lp (conjExp p) (g u) * lp p h := by
      intro u
      rw [abs_le]; constructor
      · have := holder hp (-g u) h
        rw [lp_neg] at this
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at this
        linarith
      · exact holder hp (g u) h
    calc (∫ u, |∑ i, g u i * h i|) ≤ ∫ u, lp (conjExp p) (g u) * lp p h :=
          integral_mono (integrable_finset_sum _ fun i _ => (hev i).mul_const (h i)).abs
            (hN.mul_const _) hb
      _ = (∫ u, lp (conjExp p) (g u)) * lp p h := integral_mul_const _ _
      _ ≤ L * lp p h := mul_le_mul_of_nonneg_right hNL (lp_nonneg _ _)

lemma dual_le {d : ℕ} {p K : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (v : Vec d)
    (H : ∀ h : Vec d, ∑ i, v i * h i ≤ K * lp p h) : lp (conjExp p) v ≤ K := by
  set q := conjExp p with hqdef
  have hc := hc_of hp
  have hq1 : 1 < q := conj_gt hp
  set h : Vec d := fun i => if 0 ≤ v i then |v i| ^ (q - 1) else -|v i| ^ (q - 1) with hh
  set S := ∑ i, |v i| ^ q with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have pw : ∀ i, |v i| * |v i| ^ (q - 1) = |v i| ^ q := by
    intro i
    rw [mul_comm, ← Real.rpow_add_one' (abs_nonneg _) (by linarith)]; norm_num
  have e1 : ∑ i, v i * h i = S := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hh]
    split_ifs with hv
    · rw [← pw, abs_of_nonneg hv]
    · rw [← pw, abs_of_neg (lt_of_not_ge hv)]; ring
  have e2 : lp p h = S ^ (1 / p) := by
    unfold ParallelLpSCO.EpochDA.lpNorm
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : |h i| = |v i| ^ (q - 1) := by
      simp only [hh]; split_ifs
      · exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [abs_neg]; exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    rw [this, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    have hp1 : p - 1 ≠ 0 := by linarith
    rw [hqdef]; unfold conjExp; field_simp; ring
  have key := H h
  rw [e1, e2] at key
  show S ^ (1 / q) ≤ K
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by have := hc.symm.pos; positivity)]; exact hK
  · have hinv : 1 / q = 1 - 1 / p := by
      have := hc.inv_add_inv_eq_one; rw [hqdef]; simp only [one_div]; linarith
    rw [hinv, Real.rpow_sub hpos, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hpos _)]
    exact key

lemma add_rpow_le' {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have := NNReal.coe_le_coe.2 (NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hq)
  push_cast at this
  exact this

lemma lp_zero {d : ℕ} {p : ℝ} (hp : 0 < p) : lp p (0 : Vec d) = 0 := by
  have := lp_smul (d := d) hp 0 0
  simpa using this

end L26

open L26 in
theorem solution (p : ℝ) (hp : 2 ≤ p) (d : ℕ) (f : Vec d → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (L : ℝ) (hL : 0 < L) (g : Oracle d) (hg : IsGradOracle p L f g) (c : Vec d) (R : ℝ)
    (hR : 0 < R) :
    let pen : Vec d → ℝ := fun x => 2 * L * max (lpNorm p (x - c) - R) 0
    let F : Vec d → ℝ := fun x => f x + pen x
    (ConvexOn ℝ Set.univ F ∧ ∀ x y, |F x - F y| ≤ 3 * L * lpNorm p (x - y)) ∧
    (∀ y, R ≤ lpNorm p (y - c) →
      lpNorm p ((c + (R / lpNorm p (y - c)) • (y - c)) - c) = R ∧
      f (c + (R / lpNorm p (y - c)) • (y - c)) ≤ f y + pen y - L * (lpNorm p (y - c) - R)) ∧
    (∃ xstar, ∀ x, F xstar ≤ F x) ∧
    (∀ xstar, (∀ x, F xstar ≤ F x) →
      lpNorm p (xstar - c) ≤ R ∧ F xstar = f xstar ∧ ∀ x ∈ lpBall p c R, f xstar ≤ f x) ∧
    (∀ v : Vec d → Vec d, (∀ x, IsSubgrad pen x (v x)) →
      IsGradOracle p (4 * L) F (fun x u => g x u + v x)) := by
  intro pen F
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpge : 1 ≤ p := by linarith
  have hq1 : 1 < conjExp p := conj_gt hp1
  have hor := fun x => oracle_int hp1 hL (g x) (hg x).1 (hg x).2.2
  have hsub : ∀ x y, f x + ∑ i, (∫ u, g x u) i * (y - x) i ≤ f y := by
    intro x y
    have := (hg x).2.1.2 y (Set.mem_univ _)
    simpa [dotProduct] using this
  have hlip1 : ∀ x y, f x - f y ≤ L * lpNorm p (x - y) := by
    intro x y
    have h1 := hsub x y
    have h2 := pair_le hp1 (g x) (hor x).2.2.2.2 (hor x).2.2.1 (hor x).2.2.2.1 (y - x)
    rw [lp_sub_comm] at h2
    have := neg_abs_le (∑ i, (∫ u, g x u) i * (y - x) i)
    linarith
  have hflip : ∀ x y, |f x - f y| ≤ L * lpNorm p (x - y) := by
    intro x y
    rw [abs_le]; constructor
    · have := hlip1 y x; rw [lp_sub_comm] at this; linarith
    · exact hlip1 x y
  have hpenlip : ∀ x y, |pen x - pen y| ≤ 2 * L * lpNorm p (x - y) := by
    intro x y
    simp only [pen]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * L)]
    gcongr
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := lp_sub_le hpge (x - c) (y - c)
    simp only [sub_sub_sub_cancel_right] at this
    simpa using this
  have hpen0 : ∀ x, lpNorm p (x - c) ≤ R → pen x = 0 := by
    intro x hx; simp only [pen]; rw [max_eq_right (by linarith)]; ring
  have hpen_nn : ∀ x, 0 ≤ pen x := fun x => by simp only [pen]; positivity
  have hFlip : ∀ x y, |F x - F y| ≤ 3 * L * lpNorm p (x - y) := by
    intro x y
    have e : F x - F y = (f x - f y) + (pen x - pen y) := by simp only [F]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := hflip x y; have := hpenlip x y; linarith
  -- projection
  have hproj : ∀ y, R ≤ lpNorm p (y - c) →
      lpNorm p ((c + (R / lpNorm p (y - c)) • (y - c)) - c) = R ∧
      f (c + (R / lpNorm p (y - c)) • (y - c)) ≤ f y + pen y - L * (lpNorm p (y - c) - R) := by
    intro y hy
    set s := lpNorm p (y - c) with hs
    have spos : 0 < s := lt_of_lt_of_le hR hy
    have e1 : (c + (R / s) • (y - c)) - c = (R / s) • (y - c) := by abel
    have hRs : 0 ≤ R / s := by positivity
    refine ⟨?_, ?_⟩
    · rw [e1, lp_smul hp0, abs_of_nonneg hRs, ← hs]; field_simp
    · have e2 : (c + (R / s) • (y - c)) - y = (R / s - 1) • (y - c) := by
        rw [sub_smul, one_smul]; abel
      have h1 := hflip (c + (R / s) • (y - c)) y
      rw [e2, lp_smul hp0, ← hs] at h1
      have h3 : |R / s - 1| * s = s - R := by
        rw [abs_of_nonpos (by rw [sub_nonpos, div_le_one spos]; exact hy)]
        field_simp; ring
      rw [mul_comm |R / s - 1|, ← mul_assoc, mul_assoc] at h1
      have hpy : pen y = 2 * L * (s - R) := by
        simp only [pen]; rw [← hs, max_eq_left (by linarith)]
      rw [hpy]
      have := (abs_le.1 h1).2
      rw [mul_comm s] at this
      nlinarith [h3]
  -- convexity
  have hFconv : ConvexOn ℝ Set.univ F := by
    have h1 : ConvexOn ℝ Set.univ (fun x => max (lpNorm p (x - c) - R) 0) :=
      ((convex_lp_sub hpge c).sub (concaveOn_const R convex_univ)).sup
        (convexOn_const 0 convex_univ)
    have h2 := h1.smul (c := 2 * L) (by positivity)
    exact hf.add (by simpa [smul_eq_mul] using h2)
  -- continuity
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    have ht : Filter.Tendsto (fun y => lpNorm p (y - x)) (nhds x) (nhds 0) := by
      have hc' : Continuous (fun y : Vec d => lpNorm p (y - x)) :=
        (lp_continuous hp0).comp (continuous_id.sub continuous_const)
      have := hc'.tendsto x
      simpa [lp_zero hp0] using this
    have hlo : Filter.Tendsto (fun y => F x - 3 * L * lpNorm p (y - x)) (nhds x) (nhds (F x)) := by
      simpa using (tendsto_const_nhds.sub (ht.const_mul (3 * L)))
    have hhi : Filter.Tendsto (fun y => F x + 3 * L * lpNorm p (y - x)) (nhds x) (nhds (F x)) := by
      simpa using (tendsto_const_nhds.add (ht.const_mul (3 * L)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun y => ?_) (fun y => ?_)
    · have := hFlip y x; rw [abs_le] at this; simp only; linarith [this.1]
    · have := hFlip y x; rw [abs_le] at this; simp only; linarith [this.2]
  -- existence of a minimizer
  have hexist : ∃ xstar, ∀ x, F xstar ≤ F x := by
    set K := {x : Vec d | lpNorm p (x - c) ≤ R}
    have hKc : IsCompact K := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact isClosed_le ((lp_continuous hp0).comp (continuous_id.sub (continuous_const (y := c))))
          continuous_const
      · refine (Metric.isBounded_closedBall (x := c) (r := R)).subset fun x hx => ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg hR.le).2 fun i => ?_
        rw [Real.norm_eq_abs]
        exact (abs_le_lp hp0 (x - c) i).trans hx
    have hcK : c ∈ K := by
      show lpNorm p (c - c) ≤ R; rw [sub_self, lp_zero hp0]; exact hR.le
    obtain ⟨x0, hx0, hmin⟩ := hKc.exists_isMinOn ⟨c, hcK⟩ hFcont.continuousOn
    refine ⟨x0, fun y => ?_⟩
    by_cases hy : lpNorm p (y - c) ≤ R
    · exact hmin hy
    · have hy' : R ≤ lpNorm p (y - c) := (lt_of_not_ge hy).le
      obtain ⟨h1, h2⟩ := hproj y hy'
      set y' := c + (R / lpNorm p (y - c)) • (y - c)
      have hy'K : y' ∈ K := by show lpNorm p (y' - c) ≤ R; rw [h1]
      have := hmin hy'K
      simp only at this
      have hpy' : pen y' = 0 := hpen0 y' (by rw [h1])
      have : F y' ≤ F y := by
        simp only [F]; rw [hpy']; nlinarith [hL, hy']
      have h5 : F x0 ≤ F y' := hmin hy'K
      linarith
  refine ⟨⟨hFconv, hFlip⟩, hproj, hexist, ?_, ?_⟩
  · intro xstar hxs
    have hin : lpNorm p (xstar - c) ≤ R := by
      by_contra hcon
      have hlt : R < lpNorm p (xstar - c) := lt_of_not_ge hcon
      obtain ⟨h1, h2⟩ := hproj xstar hlt.le
      set y' := c + (R / lpNorm p (xstar - c)) • (xstar - c)
      have hpy' : pen y' = 0 := hpen0 y' (by rw [h1])
      have := hxs y'
      simp only [F] at this
      rw [hpy'] at this
      nlinarith
    refine ⟨hin, ?_, ?_⟩
    · simp only [F]; rw [hpen0 xstar hin, add_zero]
    · intro x hx
      have := hxs x
      simp only [F] at this
      rw [hpen0 xstar hin, hpen0 x hx] at this
      linarith
  · intro v hv x
    set q := conjExp p with hqdef
    obtain ⟨hI1, hI2, hI3, hI4, hI5⟩ := hor x
    have hvb : lpNorm q (v x) ≤ 2 * L := by
      refine dual_le hp1 (by positivity) (v x) fun h => ?_
      have h1 := (hv x).2 (x + h) (Set.mem_univ _)
      simp only [dotProduct, add_sub_cancel_left] at h1
      have h2 := hpenlip (x + h) x
      simp only [add_sub_cancel_left] at h2
      have := (abs_le.1 h2).2
      linarith
    refine ⟨(hg x).1.add aestronglyMeasurable_const, ⟨Set.mem_univ _, fun b _ => ?_⟩, ?_⟩
    · rw [integral_add hI5 (integrable_const _), integral_const]
      simp only [probReal_univ, one_smul, add_dotProduct]
      have h1 := hsub x b
      have h2 := (hv x).2 b (Set.mem_univ _)
      simp only [dotProduct] at h2 ⊢
      simp only [F]
      linarith
    · show ∫⁻ u, ENNReal.ofReal (lpNorm q (g x u + v x) ^ q) ≤ ENNReal.ofReal ((4 * L) ^ q)
      have hpt : ∀ u, lpNorm q (g x u + v x) ^ q ≤
          2 ^ (q - 1) * (lpNorm q (g x u) ^ q + (2 * L) ^ q) := by
        intro u
        refine le_trans ?_ (add_rpow_le' (lp_nonneg _ _) (by positivity) hq1.le)
        apply Real.rpow_le_rpow (lp_nonneg _ _) _ (by linarith)
        exact (lp_add hq1.le _ _).trans (by linarith)
      have hint : Integrable (fun u => 2 ^ (q - 1) * (lpNorm q (g x u) ^ q + (2 * L) ^ q)) :=
        (hI1.add (integrable_const _)).const_mul _
      calc ∫⁻ u, ENNReal.ofReal (lpNorm q (g x u + v x) ^ q)
          ≤ ∫⁻ u, ENNReal.ofReal (2 ^ (q - 1) * (lpNorm q (g x u) ^ q + (2 * L) ^ q)) :=
            lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hpt u)
        _ = ENNReal.ofReal (∫ u, 2 ^ (q - 1) * (lpNorm q (g x u) ^ q + (2 * L) ^ q)) :=
            (ofReal_integral_eq_lintegral_ofReal hint
              (Filter.Eventually.of_forall fun u => by
                have := Real.rpow_nonneg (lp_nonneg q (g x u)) q
                simp only [Pi.zero_apply]; positivity)).symm
        _ ≤ ENNReal.ofReal ((4 * L) ^ q) := by
            apply ENNReal.ofReal_le_ofReal
            rw [integral_const_mul, integral_add hI1 (integrable_const _), integral_const]
            simp only [probReal_univ, one_smul]
            have hA : (0:ℝ) < 2 ^ (q - 1) := by positivity
            have e2 : (2 * L) ^ q = 2 ^ (q - 1) * 2 * L ^ q := by
              rw [Real.mul_rpow (by norm_num) hL.le, Real.rpow_sub_one (by norm_num)]
              field_simp
            have e4 : (4 * L) ^ q = (2 ^ (q - 1) * 2) * (2 ^ (q - 1) * 2) * L ^ q := by
              rw [Real.mul_rpow (by norm_num) hL.le, Real.rpow_sub_one (by norm_num)]
              rw [show (4:ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
              field_simp
            have h2q : (1:ℝ) ≤ 2 ^ (q - 1) * 2 := by
              have : (1:ℝ) ≤ 2 ^ (q - 1) := Real.one_le_rpow (by norm_num) (by linarith)
              linarith
            rw [e2, e4]
            have hLq : 0 < L ^ q := by positivity
            have k1 := mul_le_mul_of_nonneg_left hI2 hA.le
            have k2 := mul_le_mul_of_nonneg_right h2q (le_of_lt (mul_pos hA hLq))
            nlinarith
