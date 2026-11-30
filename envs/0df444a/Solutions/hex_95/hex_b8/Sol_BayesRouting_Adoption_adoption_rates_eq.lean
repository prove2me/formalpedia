-- Prove2me | solution 1 for BayesRouting.Adoption.adoption_rates_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:33:48.196662+00:00
-- url     : https://prove2.me/submissions/81331cfe-9e49-4f72-8dd9-678c5d6abed5

import Mathlib
import Definitions.hex_f5.hex_5d.Def_BayesRouting_Adoption_Game
import Definitions.hex_28.hex_63.Def_BayesRouting_Adoption_Potential
import Definitions.hex_ec.hex_32.Def_BayesRouting_Adoption_Flows
import Definitions.hex_ef.hex_8f.Def_BayesRouting_Adoption_SizeSets

set_option linter.unusedSectionVars false

open Finset Filter Topology

lemma vsi_support {c : ℝ → ℝ} (hc : Monotone c) (hcc : Continuous c) (x y : ℝ) :
    c x * (y - x) ≤ (∫ z in (0:ℝ)..y, c z) - ∫ z in (0:ℝ)..x, c z := by
  rw [intervalIntegral.integral_interval_sub_left
    (hcc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (hcc.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
  rcases le_total x y with hxy | hxy
  · have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hxy (continuous_const.intervalIntegrable x y)
      (hcc.intervalIntegrable x y) (fun z hz => hc hz.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · rw [intervalIntegral.integral_symm]
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hxy (hcc.intervalIntegrable y x)
      (continuous_const.intervalIntegrable y x) (fun z hz => hc hz.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    nlinarith

lemma vsi_nonneg {c : ℝ → ℝ} (hpos : ∀ z, 0 ≤ z → 0 < c z) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∫ z in (0:ℝ)..x, c z :=
  intervalIntegral.integral_nonneg hx (fun u hu => (hpos u hu.1).le)


namespace BayesRouting.Adoption

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (T i)] {S E R : Type} [Fintype S] [Fintype E] [DecidableEq E] [Fintype R]

lemma vg_cont (G : Game I T S E R) (s : S) (e : E) : Continuous (G.cost s e) :=
  (G.cost_diff s e).continuous

lemma vg_mono (G : Game I T S E R) (s : S) (e : E) : Monotone (G.cost s e) :=
  (G.cost_strictMono s e).monotone

lemma vg_load_add (G : Game I T S E R) (q p : (k : I) → T k → R → ℝ) (ε : ℝ) (e : E)
    (t : (k : I) → T k) : edgeLoad G (q + ε • p) e t = edgeLoad G q e t + ε * edgeLoad G p e t := by
  simp only [edgeLoad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

lemma vg_load_comb (G : Game I T S E R) (q p : (k : I) → T k → R → ℝ) (a b : ℝ) (e : E)
    (t : (k : I) → T k) :
    edgeLoad G (a • q + b • p) e t = a * edgeLoad G q e t + b * edgeLoad G p e t := by
  simp only [edgeLoad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

lemma vg_load_sub (G : Game I T S E R) (q p : (k : I) → T k → R → ℝ) (e : E)
    (t : (k : I) → T k) : edgeLoad G (q - p) e t = edgeLoad G q e t - edgeLoad G p e t := by
  simp only [edgeLoad, Pi.sub_apply, Finset.sum_sub_distrib]

lemma vg_load_nonneg (G : Game I T S E R) {lam : I → ℝ} {q : (k : I) → T k → R → ℝ}
    (hq : q ∈ feasibleStrategies G lam) (e : E) (t : (k : I) → T k) : 0 ≤ edgeLoad G q e t :=
  Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun k _ => hq.2 k (t k) r))

lemma vg_load_le (G : Game I T S E R) {lam : I → ℝ} (hlam : lam ∈ stdSimplex ℝ I)
    {q : (k : I) → T k → R → ℝ} (hq : q ∈ feasibleStrategies G lam) (e : E)
    (t : (k : I) → T k) : edgeLoad G q e t ≤ G.D := by
  unfold edgeLoad
  calc ∑ r ∈ univ.filter (fun r => e ∈ G.route r), ∑ k, q k (t k) r
      ≤ ∑ r, ∑ k, q k (t k) r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun r _ _ => Finset.sum_nonneg (fun k _ => hq.2 k (t k) r))
    _ = ∑ k, lam k * G.D := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun k _ => hq.1 k (t k))
    _ = G.D := by rw [← Finset.sum_mul, hlam.2, one_mul]

lemma vg_pot_nonneg (G : Game I T S E R) {lam : I → ℝ} {q : (k : I) → T k → R → ℝ}
    (hq : q ∈ feasibleStrategies G lam) : 0 ≤ potential G q :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (G.prior_nonneg s t) (vsi_nonneg (G.cost_pos s e) (vg_load_nonneg G hq e t))

lemma vg_bdd (G : Game I T S E R) (lam : I → ℝ) :
    BddBelow (potential G '' feasibleStrategies G lam) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact vg_pot_nonneg G hq⟩

lemma vg_nonempty [Nonempty R] (G : Game I T S E R) {lam : I → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    (feasibleStrategies G lam).Nonempty := by
  refine ⟨fun k _ _ => lam k * G.D / (Fintype.card R : ℝ), fun k _ => ?_, fun k _ _ => ?_⟩
  · have : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · exact div_nonneg (mul_nonneg (hlam k) G.D_pos.le) (Nat.cast_nonneg _)

lemma vg_le (G : Game I T S E R) {lam : I → ℝ} {q : (k : I) → T k → R → ℝ}
    (hq : q ∈ feasibleStrategies G lam) : eqPotential G lam ≤ potential G q :=
  csInf_le (vg_bdd G lam) ⟨q, hq, rfl⟩

lemma vg_inf_bound {X : Type} {s : Set X} (hs : s.Nonempty) (f : X → ℝ) {b K : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ s, K ≤ b * f x) : K ≤ b * sInf (f '' s) := by
  rcases hb.lt_or_eq with hb | hb
  · have : K / b ≤ sInf (f '' s) := by
      apply le_csInf (hs.image f)
      rintro _ ⟨x, hx, rfl⟩
      rw [div_le_iff₀ hb]; linarith [h x hx]
    rw [div_le_iff₀ hb] at this; linarith
  · obtain ⟨x, hx⟩ := hs
    have := h x hx; rw [← hb] at this ⊢; simpa using this

lemma vg_typeProb_pos [∀ i, Nonempty (T i)] (G : Game I T S E R) (k : I) (tk : T k) :
    0 < typeProb G k tk := by
  unfold typeProb
  rw [Finset.sum_comm]
  set t0 : (k' : I) → T k' := Function.update (fun k' => Classical.arbitrary (T k')) k tk
  have hmem : t0 ∈ univ.filter (fun t : (k' : I) → T k' => t k = tk) := by
    simp [t0]
  calc (0:ℝ) < ∑ s, G.prior s t0 := G.prior_full_support t0
    _ ≤ _ := Finset.single_le_sum (f := fun t => ∑ s, G.prior s t)
        (fun t _ => Finset.sum_nonneg (fun s _ => G.prior_nonneg s t)) hmem

lemma vg_lin [∀ i, Nonempty (T i)] (G : Game I T S E R) (q p : (k : I) → T k → R → ℝ) :
    ∑ s, ∑ e, ∑ t, G.prior s t * (G.cost s e (edgeLoad G q e t) * edgeLoad G p e t) =
      ∑ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * p k tk r := by
  set F : I → R → S → ((k : I) → T k) → E → ℝ := fun k r s t e =>
    if e ∈ G.route r then G.prior s t * (G.cost s e (edgeLoad G q e t) * p k (t k) r) else 0
    with hF
  have hL : ∑ s, ∑ e, ∑ t, G.prior s t * (G.cost s e (edgeLoad G q e t) * edgeLoad G p e t) =
      ∑ s, ∑ e, ∑ t, ∑ r, ∑ k, F k r s t e := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun t _ => ?_
    have hp : edgeLoad G p e t = ∑ r, if e ∈ G.route r then ∑ k, p k (t k) r else 0 := by
      simp only [edgeLoad, Finset.sum_filter]
    rw [hp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hF]
    split_ifs <;> simp [Finset.mul_sum]
  have hswap : ∑ s, ∑ e, ∑ t, ∑ r, ∑ k, F k r s t e = ∑ k, ∑ r, ∑ s, ∑ t, ∑ e, F k r s t e := by
    calc _ = ∑ s, ∑ e, ∑ t, ∑ k, ∑ r, F k r s t e :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ =>
            Finset.sum_congr rfl fun t _ => Finset.sum_comm
      _ = ∑ s, ∑ e, ∑ k, ∑ t, ∑ r, F k r s t e :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ s, ∑ k, ∑ e, ∑ t, ∑ r, F k r s t e :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ k, ∑ s, ∑ e, ∑ t, ∑ r, F k r s t e := Finset.sum_comm
      _ = ∑ k, ∑ s, ∑ e, ∑ r, ∑ t, F k r s t e :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ k, ∑ s, ∑ r, ∑ e, ∑ t, F k r s t e :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ k, ∑ r, ∑ s, ∑ e, ∑ t, F k r s t e :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k, ∑ r, ∑ s, ∑ t, ∑ e, F k r s t e :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun s _ => Finset.sum_comm
  have hR : ∀ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * p k tk r =
      ∑ r, ∑ s, ∑ t, ∑ e, F k r s t e := by
    intro k
    have step1 : ∀ tk, typeProb G k tk * ∑ r, expCost G q k tk r * p k tk r =
        ∑ r, ∑ s, ∑ t ∈ univ.filter (fun t : (k' : I) → T k' => t k = tk), ∑ e, F k r s t e := by
      intro tk
      have hne := (vg_typeProb_pos G k tk).ne'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold expCost belief
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t k = tk := (Finset.mem_filter.mp ht).2
      have he : ∑ e, F k r s t e =
          ∑ e ∈ G.route r, G.prior s t * (G.cost s e (edgeLoad G q e t) * p k (t k) r) := by
        simp only [hF]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [he, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [htk]
      field_simp
    rw [Finset.sum_congr rfl fun tk _ => step1 tk, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact Finset.sum_fiberwise univ (fun t : (k' : I) → T k' => t k) (fun t => ∑ e, F k r s t e)
  rw [hL, hswap]
  exact Finset.sum_congr rfl fun k _ => (hR k).symm

lemma vg_bwe_sum [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) {lam : I → ℝ}
    {q : (k : I) → T k → R → ℝ} (hq : IsBWE G lam q) (k : I) (tk : T k) :
    ∑ r, expCost G q k tk r * q k tk r =
      univ.inf' univ_nonempty (fun r => expCost G q k tk r) * (lam k * G.D) := by
  rw [← hq.1.1 k tk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases (hq.1.2 k tk r).lt_or_eq with h | h
  · have : expCost G q k tk r = univ.inf' univ_nonempty (fun r => expCost G q k tk r) :=
      le_antisymm (Finset.le_inf' _ _ fun r' _ => hq.2 k tk r h r')
        (Finset.inf'_le _ (mem_univ r))
    rw [this]
  · rw [← h]; ring

lemma vg_ge_min [Nonempty R] (G : Game I T S E R) {lam' : I → ℝ}
    {q' : (k : I) → T k → R → ℝ} (hq' : q' ∈ feasibleStrategies G lam')
    (q : (k : I) → T k → R → ℝ) (k : I) (tk : T k) :
    univ.inf' univ_nonempty (fun r => expCost G q k tk r) * (lam' k * G.D) ≤
      ∑ r, expCost G q k tk r * q' k tk r := by
  rw [← hq'.1 k tk, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (mem_univ r)) (hq'.2 k tk r)

lemma vg_pot_support (G : Game I T S E R) (q q' : (k : I) → T k → R → ℝ) :
    ∑ s, ∑ e, ∑ t, G.prior s t * (G.cost s e (edgeLoad G q e t) * edgeLoad G (q' - q) e t) ≤
      potential G q' - potential G q := by
  unfold potential
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun e _ =>
    Finset.sum_le_sum fun t _ => ?_
  rw [vg_load_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (vsi_support (vg_mono G s e) (vg_cont G s e) _ _)
    (G.prior_nonneg s t)

lemma vg_lower [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) {lam : I → ℝ}
    {q : (k : I) → T k → R → ℝ} (hq : IsBWE G lam q) {lam' : I → ℝ}
    {q' : (k : I) → T k → R → ℝ} (hq' : q' ∈ feasibleStrategies G lam') :
    potential G q + G.D * ∑ k, (lam' k - lam k) * popCost G q k ≤ potential G q' := by
  have h1 := vg_pot_support G q q'
  rw [vg_lin] at h1
  suffices G.D * ∑ k, (lam' k - lam k) * popCost G q k ≤
      ∑ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * (q' - q) k tk r by linarith
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold popCost
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun tk _ => ?_
  have e1 := vg_bwe_sum G hq k tk
  have e2 := vg_ge_min G hq' q k tk
  have hsub : ∑ r, expCost G q k tk r * (q' - q) k tk r =
      ∑ r, expCost G q k tk r * q' k tk r - ∑ r, expCost G q k tk r * q k tk r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Pi.sub_apply]; ring
  rw [hsub, e1]
  have hp := (vg_typeProb_pos G k tk).le
  set m := univ.inf' univ_nonempty (fun r => expCost G q k tk r)
  calc G.D * ((lam' k - lam k) * (typeProb G k tk * m))
      = typeProb G k tk * (m * (lam' k * G.D) - m * (lam k * G.D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hp

lemma vg_hasDeriv (G : Game I T S E R) (q p : (k : I) → T k → R → ℝ) :
    HasDerivAt (fun ε : ℝ => potential G (q + ε • p))
      (∑ s, ∑ e, ∑ t, G.prior s t * (G.cost s e (edgeLoad G q e t) * edgeLoad G p e t)) 0 := by
  have hfun : (fun ε : ℝ => potential G (q + ε • p)) = fun ε => ∑ s, ∑ e, ∑ t,
      G.prior s t * ∫ z in (0:ℝ)..(edgeLoad G q e t + ε * edgeLoad G p e t), G.cost s e z := by
    funext ε; unfold potential; simp only [vg_load_add]
  rw [hfun]
  apply HasDerivAt.fun_sum; intro s _
  apply HasDerivAt.fun_sum; intro e _
  apply HasDerivAt.fun_sum; intro t _
  apply HasDerivAt.const_mul
  have h1 : HasDerivAt (fun ε : ℝ => edgeLoad G q e t + ε * edgeLoad G p e t)
      (edgeLoad G p e t) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (edgeLoad G p e t)).const_add
      (edgeLoad G q e t)
  have h2 := ((vg_cont G s e).integral_hasStrictDerivAt 0
    (edgeLoad G q e t + 0 * edgeLoad G p e t)).hasDerivAt
  have h3 := h2.comp (0:ℝ) h1
  rw [zero_mul, add_zero] at h3
  exact h3


end BayesRouting.Adoption


namespace BayesRouting.Adoption

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (T i)] {S E R : Type} [Fintype S] [Fintype E] [DecidableEq E] [Fintype R]

lemma ad_pot_eq (G : Game I T S E R) (q : (k : I) → T k → R → ℝ) :
    potential G q = flowPotential G (routeFlow q) := rfl

lemma ad_sum_update (q : (k : I) → T k → R → ℝ) (t : (k : I) → T k) (i : I) (ti : T i)
    (r : R) :
    ∑ k, q k (Function.update t i ti k) r = q i ti r + ∑ k ∈ univ.erase i, q k (t k) r := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

lemma ad_routeFlow_mem (G : Game I T S E R) {lam : I → ℝ} (hsum : ∑ k, lam k = 1)
    {q : (k : I) → T k → R → ℝ} (hq : q ∈ feasibleStrategies G lam) :
    routeFlow q ∈ flowBase G := by
  refine ⟨fun r i ti ti' t t' => ?_, fun t => ?_, fun r t => ?_⟩
  · simp only [routeFlow, ad_sum_update]; ring
  · simp only [routeFlow]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun k _ => hq.1 k (t k), ← Finset.sum_mul, hsum, one_mul]
  · exact Finset.sum_nonneg fun k _ => hq.2 k (t k) r

lemma ad_impact_le [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) {lam : I → ℝ}
    (hsum : ∑ k, lam k = 1) {q : (k : I) → T k → R → ℝ} (hq : q ∈ feasibleStrategies G lam)
    (i : I) : impact G i (routeFlow q) ≤ lam i * G.D := by
  unfold impact
  refine Finset.sup'_le _ _ fun t _ => ?_
  have h1 : ∀ r, ∑ k ∈ univ.erase i, q k (t k) r ≤
      univ.inf' univ_nonempty (fun ti : T i => routeFlow q r (Function.update t i ti)) := by
    intro r
    refine Finset.le_inf' _ _ fun ti _ => ?_
    simp only [routeFlow, ad_sum_update]
    linarith [hq.2 i ti r]
  have h2 : ∑ r, ∑ k ∈ univ.erase i, q k (t k) r = (1 - lam i) * G.D := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => hq.1 k (t k), ← Finset.sum_mul]
    congr 1
    rw [← hsum, ← Finset.add_sum_erase _ _ (mem_univ i)]; ring
  have := Finset.sum_le_sum fun r (_ : r ∈ univ) => h1 r
  linarith

/-- Separability: a route flow satisfying (14a) is determined by its one-coordinate deviations
from a reference profile. -/
lemma ad_separable (G : Game I T S E R) {f : R → ((k : I) → T k) → ℝ} (hf : f ∈ flowBase G)
    (th : (k : I) → T k) (r : R) (t : (k : I) → T k) :
    f r t = f r th + ∑ i, (f r (Function.update th i (t i)) - f r th) := by
  have key : ∀ A : Finset I, f r (fun k => if k ∈ A then t k else th k) =
      f r th + ∑ i ∈ A, (f r (Function.update th i (t i)) - f r th) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      set tA : (k : I) → T k := fun k => if k ∈ A then t k else th k with htA
      have e1 : (fun k => if k ∈ insert a A then t k else th k) = Function.update tA a (t a) := by
        funext k
        by_cases hk : k = a
        · subst hk; simp
        · simp [hk, htA]
      have e2 : tA = Function.update tA a (th a) := by
        have : tA a = th a := by simp [htA, ha]
        rw [← this, Function.update_eq_self]
      have h14 := hf.1 r a (t a) (th a) tA th
      rw [Function.update_eq_self] at h14
      have e3 : f r (Function.update tA a (th a)) = f r tA := by rw [← e2]
      rw [e1, Finset.sum_insert ha]
      linarith
  have := key univ
  simpa using this

lemma ad_decomp [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R)
    {f : R → ((k : I) → T k) → ℝ} (hf : f ∈ flowBase G) :
    ∃ J : I → ℝ, (∀ i, 0 ≤ J i) ∧ (∑ i, J i ≤ G.D) ∧ (∀ i, J i ≤ impact G i f) ∧
      ∀ lam : I → ℝ, ∑ k, lam k = 1 → (∀ i, J i ≤ lam i * G.D) →
        ∃ q ∈ feasibleStrategies G lam, routeFlow q = f := by
  set th : (k : I) → T k := fun k => Classical.arbitrary (T k)
  set mn : I → R → ℝ := fun i r =>
    univ.inf' univ_nonempty (fun ti : T i => f r (Function.update th i ti)) with hmn
  set g : (i : I) → T i → R → ℝ := fun i ti r => f r (Function.update th i ti) - mn i r with hg
  set c : R → ℝ := fun r => f r th + ∑ i, (mn i r - f r th) with hc
  set J : I → ℝ := fun i => G.D - ∑ r, mn i r with hJ
  have hg0 : ∀ i ti r, 0 ≤ g i ti r := fun i ti r => by
    simp only [hg, sub_nonneg, hmn]; exact Finset.inf'_le _ (mem_univ ti)
  have hfg : ∀ r t, f r t = ∑ i, g i (t i) r + c r := by
    intro r t
    rw [ad_separable G hf th r t]
    simp only [hg, hc, Finset.sum_sub_distrib]; ring
  have hc0 : ∀ r, 0 ≤ c r := by
    intro r
    have hex : ∀ i, ∃ ti : T i, f r (Function.update th i ti) = mn i r := fun i => by
      obtain ⟨ti, -, h⟩ := Finset.exists_mem_eq_inf' univ_nonempty
        (fun ti : T i => f r (Function.update th i ti))
      exact ⟨ti, h.symm⟩
    choose ts hts using hex
    have := hfg r ts
    have hz : ∑ i, g i (ts i) r = 0 := Finset.sum_eq_zero fun i _ => by simp [hg, hts]
    rw [hz, zero_add] at this
    rw [← this]; exact hf.2.2 r ts
  have hgJ : ∀ i ti, ∑ r, g i ti r = J i := by
    intro i ti
    simp only [hg, hJ, Finset.sum_sub_distrib, hf.2.1]
  have hJ0 : ∀ i, 0 ≤ J i := fun i => by
    rw [← hgJ i (th i)]; exact Finset.sum_nonneg fun r _ => hg0 i _ r
  have hcs : ∑ r, c r = G.D - ∑ i, J i := by
    have h := hf.2.1 th
    simp only [hfg] at h
    rw [Finset.sum_add_distrib, Finset.sum_comm] at h
    simp only [hgJ] at h
    linarith
  have hJs : ∑ i, J i ≤ G.D := by
    have := Finset.sum_nonneg fun r (_ : r ∈ univ) => hc0 r
    linarith
  refine ⟨J, hJ0, hJs, fun i => ?_, fun lam hsum hlam => ?_⟩
  · unfold impact
    refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (mem_univ th))
    rfl
  set den := G.D - ∑ i, J i with hden
  set α : I → ℝ := fun i => (lam i * G.D - J i) / den with hα
  have hnum : ∑ i, (lam i * G.D - J i) = den := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hden0 : 0 ≤ den := by linarith
  refine ⟨fun i ti r => g i ti r + α i * c r, ⟨fun i ti => ?_, fun i ti r => ?_⟩, ?_⟩
  · rw [Finset.sum_add_distrib, hgJ, ← Finset.mul_sum, hcs]
    rcases hden0.lt_or_eq with hd | hd
    · simp only [hα]; rw [div_mul_cancel₀ _ hd.ne']; ring
    · rw [← hd, mul_zero, add_zero]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ univ) =>
        sub_nonneg.2 (hlam k))).1 (by rw [hnum, ← hd])
      linarith [hz i (mem_univ i)]
  · exact add_nonneg (hg0 i ti r) (mul_nonneg (div_nonneg (sub_nonneg.2 (hlam i)) hden0) (hc0 r))
  · funext r t
    simp only [routeFlow]
    rw [hfg r t, Finset.sum_add_distrib, ← Finset.sum_mul]
    rcases hden0.lt_or_eq with hd | hd
    · have : ∑ i, α i = 1 := by
        simp only [hα]; rw [← Finset.sum_div, hnum, div_self hd.ne']
      rw [this, one_mul]
    · have hcz := (Finset.sum_eq_zero_iff_of_nonneg (fun r (_ : r ∈ univ) => hc0 r)).1
        (by rw [hcs, ← hd])
      rw [hcz r (mem_univ r), mul_zero]

lemma ad_exists_simplex [∀ i, Nonempty (T i)] [Nonempty I] [Nonempty R] (G : Game I T S E R)
    {f : R → ((k : I) → T k) → ℝ} (hf : f ∈ flowBase G) :
    ∃ lam ∈ stdSimplex ℝ I, ∃ q ∈ feasibleStrategies G lam, routeFlow q = f := by
  obtain ⟨J, hJ0, hJs, -, hdec⟩ := ad_decomp G hf
  set n : ℝ := (Fintype.card I : ℝ) with hn'
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hD := G.D_pos
  have hsl : 0 ≤ (G.D - ∑ k, J k) / n := div_nonneg (by linarith) hn.le
  set lam : I → ℝ := fun i => (J i + (G.D - ∑ k, J k) / n) / G.D with hl
  have hlam : lam ∈ stdSimplex ℝ I := by
    refine ⟨fun i => div_nonneg (add_nonneg (hJ0 i) hsl) hD.le, ?_⟩
    simp only [hl, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← hn']
    field_simp
    ring
  refine ⟨lam, hlam, hdec lam hlam.2 fun i => ?_⟩
  simp only [hl]; rw [div_mul_cancel₀ _ hD.ne']; linarith

lemma ad_deriv_nonneg {φ : ℝ → ℝ} {L δ : ℝ} (hφ : HasDerivAt φ L 0) (hδ : 0 < δ)
    (h : ∀ ε, 0 < ε → ε < δ → φ 0 ≤ φ ε) : 0 ≤ L := by
  have ht := hφ.tendsto_slope_zero_right
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 hε.1.le) (by linarith [h ε hε.1 hε.2])

lemma ad_sum_single [∀ i, Nonempty (T i)] (G : Game I T S E R) (q : (k : I) → T k → R → ℝ)
    (i : I) (a : T i → R → ℝ) :
    ∑ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * (Pi.single i a : (k : I) → T k → R → ℝ) k tk r =
      ∑ ti, typeProb G i ti * ∑ r, expCost G q i ti r * a ti r := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

lemma ad_cost_le [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) {lam : I → ℝ}
    (hlam : lam ∈ stdSimplex ℝ I) {q : (k : I) → T k → R → ℝ} (hq : IsBWE G lam q)
    (hglob : ∀ lam' : I → ℝ, ∑ k, lam' k = 1 → ∀ q' ∈ feasibleStrategies G lam',
      potential G q ≤ potential G q')
    {i : I} (hi : 0 < lam i) (j : I) : popCost G q i ≤ popCost G q j := by
  classical
  by_cases hij : i = j
  · rw [hij]
  have hr : ∀ tj : T j, ∃ r, expCost G q j tj r =
      univ.inf' univ_nonempty (fun r => expCost G q j tj r) := fun tj => by
    obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun r => expCost G q j tj r)
    exact ⟨r, hr.symm⟩
  choose rj hrj using hr
  set a1 : T i → R → ℝ := fun ti r => -(q i ti r / lam i) with ha1
  set a2 : T j → R → ℝ := fun tj r => if r = rj tj then G.D else 0 with ha2
  set v : (k : I) → T k → R → ℝ :=
    (Pi.single i a1 : (k : I) → T k → R → ℝ) + (Pi.single j a2 : (k : I) → T k → R → ℝ) with hv
  have hd := vg_hasDeriv G q v
  rw [vg_lin] at hd
  have hL : 0 ≤ ∑ k, ∑ tk, typeProb G k tk * ∑ r, expCost G q k tk r * v k tk r := by
    refine ad_deriv_nonneg hd hi fun ε hε hεi => ?_
    show potential G (q + (0:ℝ) • v) ≤ potential G (q + ε • v)
    rw [zero_smul, add_zero]
    refine hglob (lam + ε • pairDir j i) ?_ _ ⟨fun k tk => ?_, fun k tk r => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hlam.2, pairDir, Pi.sub_apply, Finset.sum_sub_distrib]
      simp
    · by_cases hki : k = i
      · subst hki
        have e := hq.1.1 k tk
        simp only [hv, ha1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hij, Pi.zero_apply, add_zero, pairDir, Pi.sub_apply]
        simp only [Pi.single_eq_of_ne hij, Pi.single_eq_same, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div, e]
        field_simp
        ring
      · by_cases hkj : k = j
        · subst hkj
          have e := hq.1.1 k tk
          simp only [hv, ha2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne hki, Pi.zero_apply, zero_add, pairDir, Pi.sub_apply]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e, Finset.sum_ite_eq',
            Finset.mem_univ, if_true, Pi.single_eq_same, Pi.single_eq_of_ne hki]
          ring
        · have e := hq.1.1 k tk
          simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hki,
            Pi.single_eq_of_ne hkj, Pi.zero_apply, add_zero, mul_zero, pairDir, Pi.sub_apply,
            sub_zero, e]
    · by_cases hki : k = i
      · subst hki
        have h0 := hq.1.2 k tk r
        simp only [hv, ha1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hij, Pi.zero_apply, add_zero]
        have : ε * (q k tk r / lam k) ≤ q k tk r := by
          rw [mul_div_assoc', div_le_iff₀ hi]; nlinarith
        linarith
      · by_cases hkj : k = j
        · subst hkj
          have h0 := hq.1.2 k tk r
          simp only [hv, ha2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne hki, Pi.zero_apply, zero_add]
          have : 0 ≤ (if r = rj tk then G.D else 0) := by split_ifs <;> linarith [G.D_pos]
          nlinarith
        · simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hki,
            Pi.single_eq_of_ne hkj, Pi.zero_apply, add_zero, mul_zero]
          exact hq.1.2 k tk r
  have hsplit : ∀ k tk r, v k tk r = (Pi.single i a1 : (k : I) → T k → R → ℝ) k tk r +
      (Pi.single j a2 : (k : I) → T k → R → ℝ) k tk r := fun _ _ _ => rfl
  simp only [hsplit, mul_add, Finset.sum_add_distrib, ad_sum_single] at hL
  have p1 : ∑ ti, typeProb G i ti * ∑ r, expCost G q i ti r * a1 ti r = -(G.D * popCost G q i) := by
    unfold popCost
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ti _ => ?_
    have e := vg_bwe_sum G hq i ti
    have : ∑ r, expCost G q i ti r * a1 ti r = -(1 / lam i) * ∑ r, expCost G q i ti r * q i ti r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; simp only [ha1]; ring
    rw [this, e]; field_simp
  have p2 : ∑ tj, typeProb G j tj * ∑ r, expCost G q j tj r * a2 tj r = G.D * popCost G q j := by
    unfold popCost
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun tj _ => ?_
    simp only [ha2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hrj]; ring
  rw [p1, p2] at hL
  have h' : 0 ≤ G.D * (popCost G q j - popCost G q i) := by linarith
  have := (mul_nonneg_iff_of_pos_left G.D_pos).1 h'
  linarith

theorem ad_main [Nonempty I] [∀ i, Nonempty (T i)] [Nonempty R] (G : Game I T S E R) :
    ∀ lam ∈ stdSimplex ℝ I, ∀ q, IsBWE G lam q →
      (IsAdoptionEq G lam q ↔ lam ∈ sizeIndepSet G) := by
  intro lam hlam q hq
  constructor
  · intro hadopt
    refine ⟨hlam, routeFlow q, ⟨ad_routeFlow_mem G hlam.2 hq.1, fun g hg => ?_⟩,
      ad_impact_le G hlam.2 hq.1⟩
    obtain ⟨lam', hlam', q', hq', rfl⟩ := ad_exists_simplex G hg
    show potential G q ≤ potential G q'
    have hlow := vg_lower G hq hq'
    suffices 0 ≤ ∑ k, (lam' k - lam k) * popCost G q k by nlinarith [G.D_pos]
    set m := univ.inf' univ_nonempty (fun j => popCost G q j)
    have h1 : ∀ k, lam' k * m - lam k * m ≤ (lam' k - lam k) * popCost G q k := by
      intro k
      have hm : m ≤ popCost G q k := Finset.inf'_le _ (mem_univ k)
      rcases (hlam.1 k).lt_or_eq with hk | hk
      · rw [hadopt k hk]; exact le_of_eq (by ring)
      · rw [← hk]; nlinarith [mul_le_mul_of_nonneg_left hm (hlam'.1 k)]
    have h2 : ∑ k, (lam' k * m - lam k * m) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hlam'.2, hlam.2]; ring
    linarith [Finset.sum_le_sum fun k (_ : k ∈ univ) => h1 k]
  · rintro ⟨-, f, ⟨hfB, hfmin⟩, himp⟩
    obtain ⟨J, -, -, hJimp, hdec⟩ := ad_decomp G hfB
    obtain ⟨qd, hqd, rfl⟩ := hdec lam hlam.2 fun i => (hJimp i).trans (himp i)
    have hq_le : potential G q ≤ potential G qd := by
      have := vg_lower G hq hqd; simpa using this
    have hglob : ∀ lam' : I → ℝ, ∑ k, lam' k = 1 → ∀ q' ∈ feasibleStrategies G lam',
        potential G q ≤ potential G q' :=
      fun lam' h q' hq' => hq_le.trans (hfmin _ (ad_routeFlow_mem G h hq'))
    intro i hi
    exact le_antisymm (Finset.le_inf' _ _ fun j _ => ad_cost_le G hlam hq hglob hi j)
      (Finset.inf'_le _ (mem_univ i))

end BayesRouting.Adoption

open BayesRouting.Adoption in
theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : I → Type}
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] {S E R : Type}
    [Fintype S] [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R]
    (G : Game I T S E R) :
    ∀ lam ∈ stdSimplex ℝ I, ∀ q, IsBWE G lam q →
      (IsAdoptionEq G lam q ↔ lam ∈ sizeIndepSet G) :=
  ad_main G
