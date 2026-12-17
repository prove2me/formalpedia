-- Prove2me | solution 1 for BKMultiUnit.asymptotic_threshold_suffices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:18:35.684089+00:00
-- url     : https://prove2.me/submissions/43077293-3d2a-4145-a5e8-8c8ee7546300

import Theorems.hex_7a.hex_f1.Thm_BayesProphet_MultiSec_binomial_chernoff_hoeffding
import Theorems.hex_9c.hex_f5.Thm_BKMultiUnit_endpoint_revenue_bounds
import Theorems.hex_65.hex_a3.Thm_BKMultiUnit_extremal_fixed_supply_test
import Theorems.hex_51.hex_f4.Thm_BKMultiUnit_endpoint_high_supply_guarantee
import Theorems.hex_64.hex_9b.Thm_BKMultiUnit_truncExp_model
import Theorems.hex_c3.hex_01.Thm_BKMultiUnit_truncGP_model

open MeasureTheory Set Filter MatrixCompletion BKMultiUnit Finset
open scoped ENNReal Topology

private lemma mass_nonneg (n j : ℕ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ binomialCardinalityProb n j p := by
  have := hp.1; have := sub_nonneg.mpr hp.2; unfold binomialCardinalityProb; positivity

private lemma mass_sum (n : ℕ) (p : ℝ) : ∑ j ∈ range (n+1), binomialCardinalityProb n j p = 1 := by
  have H := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring,one_pow] at H
  rw [H]
  exact sum_congr rfl fun j _ => by unfold binomialCardinalityProb; ring

private lemma mass_mean (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n+1), (j:ℝ)*binomialCardinalityProb n j p = n*p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have H (j : ℕ) : ((j+1:ℕ):ℝ)*binomialCardinalityProb (n+1) (j+1) p =
        (((n+1:ℕ):ℝ)*p)*binomialCardinalityProb n j p := by
      have h : ((n+1:ℕ):ℝ)*(n.choose j:ℝ) = ((n+1).choose (j+1):ℝ)*((j+1:ℕ):ℝ) := by exact_mod_cast Nat.add_one_mul_choose_eq n j
      simp only [binomialCardinalityProb,Nat.add_sub_add_right,pow_succ]
      linear_combination (norm := ring_nf) -(p^j*p*(1-p)^(n-j))*h
    simp_rw [H,← mul_sum,mass_sum,mul_one]

private lemma sum_cdf (N s : ℕ) (hs : s ≤ N) (p : ℝ) :
    binomialLowerTailProb N s p = ∑ j ∈ (range (N+1)).filter (fun j => j ≤ s), binomialCardinalityProb N j p := by
  unfold binomialLowerTailProb
  congr 1; ext j; simp; omega

private lemma low_chernoff {N s : ℕ} {p δ : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hs : (s:ℝ) ≤ (p-δ)*N) (hsN : s ≤ N) :
    binomialLowerTailProb N s p ≤ Real.exp (-2*δ^2*N) := by
  rw [sum_cdf _ _ hsN]
  refine le_trans ?_ (BayesProphet.MultiSec.binomial_chernoff_hoeffding N p δ hp.1 hp.2 hδ.le).1
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj; obtain ⟨hj,hjs⟩ := mem_filter.mp hj
    apply mem_filter.mpr; refine ⟨hj,?_⟩
    have h : (j:ℝ) ≤ s := by exact_mod_cast hjs
    linarith
  · intro i _ _; exact mass_nonneg N i hp

private lemma high_chernoff {N s : ℕ} {p δ : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hs : (p+δ)*N ≤ (s:ℝ)) (hsN : s ≤ N) :
    1-binomialLowerTailProb N s p ≤ Real.exp (-2*δ^2*N) := by
  rw [← mass_sum N p,sum_cdf _ _ hsN]
  have he := sum_filter_add_sum_filter_not (range (N+1)) (fun j => j ≤ s) (fun j => binomialCardinalityProb N j p)
  rw [← he,add_sub_cancel_left]
  refine le_trans ?_ (BayesProphet.MultiSec.binomial_chernoff_hoeffding N p δ hp.1 hp.2 hδ.le).2
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj; obtain ⟨hj,hjs⟩ := mem_filter.mp hj
    apply mem_filter.mpr; refine ⟨hj,?_⟩
    have h : (s:ℝ) < j := by exact_mod_cast (lt_of_not_ge hjs)
    linarith
  · intro i _ _; exact mass_nonneg N i hp

private lemma small_exp {δ : ℝ} (hδ : 0 < δ) (k : ℕ → ℕ) :
    Tendsto (fun n : ℕ => Real.exp (-2*δ^2*(n+k n:ℕ))) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  apply Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith [sq_pos_of_pos hδ] : -2*δ^2 < 0)
  exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n (k n)) tendsto_id)

private lemma model_base (l a : ℝ) (hl : l ∈ Icc (0:ℝ) 1) (ha : 1 ≤ a)
    (he : l=0 → a ≤ Real.exp 1) (hg : 0<l → l<1 → a ≤ (1-l)^(-1/l)) :
    let T := if l=0 then truncExp a else truncGP l a
    IsProbabilityMeasure T ∧ (∀ᵐ v ∂T, v ≤ a) ∧ T.real (Ici a) = 1/a := by
  have ha0 : 0 < a := by linarith
  have supp (T : Measure ℝ) (h : ∀ v, a < v → T (Ici v) = 0) : ∀ᵐ x ∂T, x ≤ a :=
    (ae_le_const_iff_forall_gt_measure_zero id a).mpr h
  by_cases hl0 : l=0
  · subst l; simp only [if_true]
    obtain ⟨hv,_,h⟩ := truncExp_model a ⟨ha,he rfl⟩
    refine ⟨hv.1.1,supp _ (fun v hh => by rw [h v (ha0.trans hh).le,if_neg hh.not_ge]),?_⟩
    rw [measureReal_def,h a ha0.le,if_pos le_rfl,neg_mul,div_mul_cancel₀ _ ha0.ne',Real.exp_neg,Real.exp_log ha0,ENNReal.toReal_ofReal (inv_nonneg.mpr ha0.le),one_div]
  · simp only [if_neg hl0]
    have hlp := lt_of_le_of_ne hl.1 (Ne.symm hl0)
    obtain ⟨hv,_,h⟩ := truncGP_model l a ⟨hlp,hl.2⟩ ha (hg hlp)
    refine ⟨hv.1.1,supp _ (fun v hh => by rw [h v (ha0.trans hh).le,if_neg hh.not_ge]),?_⟩
    rw [measureReal_def,h a ha0.le,if_pos le_rfl,div_mul_cancel₀ _ ha0.ne',sub_add_cancel,← Real.rpow_mul ha0.le,
      show l*(-1/l)=-1 by field_simp [hlp.ne'],Real.rpow_neg_one,ENNReal.toReal_ofReal (inv_nonneg.mpr ha0.le),one_div]

private lemma ratio_bidders {x : ℝ} {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => ((n+k n:ℕ):ℝ)/n) atTop (𝓝 (1+x)) := by
  apply ((tendsto_const_nhds (x := (1:ℝ))).add hk).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  push_cast; field_simp [show (n:ℝ) ≠ 0 by positivity]

private lemma ratio_supply {σ x : ℝ} {s k : ℕ → ℕ} (hx : 0 ≤ x)
    (hs : Tendsto (fun n : ℕ => (s n:ℝ)/n) atTop (𝓝 σ))
    (hk : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (s n:ℝ)/(n+k n:ℕ)) atTop (𝓝 (σ/(1+x))) := by
  apply (hs.div (ratio_bidders hk) (by linarith)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (s n:ℝ)/n/(((n+k n:ℕ):ℝ)/n) = _
  field_simp [show (n:ℝ) ≠ 0 by positivity,show ((n+k n:ℕ):ℝ) ≠ 0 by positivity]

open Classical in
private noncomputable def success {N : ℕ} (A : Set ℝ) (v : Fin N → ℝ) : Finset (Fin N) := Finset.univ.filter fun i => v i ∈ A

private lemma success_fiber {N : ℕ} (A : Set ℝ) (S : Finset (Fin N)) :
    success A ⁻¹' {S} = univ.pi (fun i => if i ∈ S then A else Aᶜ) := by
  classical
  ext v
  simp only [Set.mem_preimage,Set.mem_singleton_iff,mem_univ_pi,success,Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> intro h i <;> specialize h i <;> by_cases hi : i ∈ S <;> simpa [hi] using h

private lemma meas_fiber {N : ℕ} {A : Set ℝ} (hA : MeasurableSet A) (S : Finset (Fin N)) :
    MeasurableSet (success A ⁻¹' {S}) := by
  rw [success_fiber]
  exact MeasurableSet.univ_pi fun i => by split <;> simp_all

private lemma kth_finite {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : kthHighest k v ≠ ⊤ := by
  unfold kthHighest
  exact Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < ⊤) |>.mpr (fun _ _ => ENNReal.ofReal_lt_top) |>.ne

private lemma kth_ge_iff {N : ℕ} {k : ℕ} (hk : 0 < k) (v : Fin N → ℝ) {x : ℝ} (hx : 0 < x) :
    x ≤ (kthHighest k v).toReal ↔ k ≤ (success (Ici x) v).card := by
  classical
  rw [← ENNReal.ofReal_le_iff_le_toReal (kth_finite k v),kthHighest,Finset.le_sup_iff (ENNReal.ofReal_pos.mpr hx)]
  constructor
  · rintro ⟨i,hi,hh⟩
    have hv : x ≤ v i := (ENNReal.ofReal_le_ofReal_iff'.mp hh).resolve_right hx.not_ge
    refine (Finset.mem_filter.mp hi).2.trans (Finset.card_le_card ?_)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.trans (Finset.mem_filter.mp hj).2⟩
  · intro H
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (success (Ici x) v) v
      (Finset.card_pos.mp (hk.trans_le H))
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.trans (Finset.card_le_card ?_)⟩,?_⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmin j hj⟩
    · exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hi).2

private lemma kth_meas {N k : ℕ} (hk : 0 < k) : Measurable (fun v : Fin N → ℝ => (kthHighest k v).toReal) := by
  classical
  apply measurable_of_Ici
  intro x
  by_cases hx : 0 < x
  · have he : (fun v : Fin N → ℝ => (kthHighest k v).toReal) ⁻¹' Ici x =
        ⋃ s ∈ (Finset.univ.filter fun s : Finset (Fin N) => k ≤ s.card), success (Ici x) ⁻¹' {s} := by
      ext v
      simp [kth_ge_iff hk v hx]
    rw [he]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => meas_fiber measurableSet_Ici s)
  · have : (fun v : Fin N → ℝ => (kthHighest k v).toReal) ⁻¹' Ici x = univ :=
      eq_univ_iff_forall.mpr fun _ => (le_of_not_gt hx).trans ENNReal.toReal_nonneg
    rw [this]; exact MeasurableSet.univ


private lemma vcg_mono (m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (fun N => revVCG m N μ) := by
  classical
  apply monotone_nat_of_le_succ
  intro N
  let i := Fin.last N
  let π (v : Fin (N+1) → ℝ) (j : Fin N) := v (i.succAbove j)
  have hπ : MeasurePreserving π (Measure.pi fun _ : Fin (N+1) => μ) (Measure.pi fun _ : Fin N => μ) :=
    (measurePreserving_snd (μ := μ) (ν := Measure.pi fun _ : Fin N => μ)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => μ) i)
  have hmeas : Measurable fun v : Fin N → ℝ => (m:ℝ≥0∞)*kthHighest (m+1) v := by
    have H := ENNReal.measurable_ofReal.comp (kth_meas (N := N) (Nat.succ_pos m))
    have H' : Measurable fun v : Fin N → ℝ => kthHighest (m+1) v := by
      simpa only [Function.comp_def,ENNReal.ofReal_toReal (kth_finite _ _)] using H
    exact measurable_const.mul H'
  rw [revVCG,revVCG,← hπ.lintegral_comp hmeas]
  apply lintegral_mono
  intro v
  apply mul_le_mul_of_nonneg_left _ zero_le
  change kthHighest (m+1) (π v) ≤ kthHighest (m+1) v
  unfold kthHighest
  apply Finset.sup_le
  intro j hj
  apply Finset.le_sup (f := fun k => ENNReal.ofReal (v k)) (b := i.succAbove j)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans ?_⟩
  apply Finset.card_le_card_of_injOn i.succAbove
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩
  · exact i.succAbove_right_injective.injOn

private lemma highprob {b σ x : ℝ} {s k : ℕ → ℕ} (hx : 0 ≤ x) (hb : σ/(1+x)<b)
    (hs : Tendsto (fun n : ℕ => (s n:ℝ)/n) atTop (𝓝 σ))
    (hk : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 x))
    (hN : ∀ᶠ n in atTop, s n ≤ n + k n) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ p ∈ Icc b 1, 0 ≤ p →
      binomialLowerTailProb (n+k n) (s n) p ≤ e n := by
  let δ := (b-σ/(1+x))/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨_,small_exp hδ k,?_⟩
  filter_upwards [hN,(ratio_supply hx hs hk).eventually_lt_const (by dsimp [δ]; linarith : σ/(1+x)<b-δ),eventually_gt_atTop (0:ℕ)] with n hN' hr hn
  intro p hp hp0
  apply low_chernoff ⟨hp0,hp.2⟩ hδ _ hN'
  have hb' := (div_lt_iff₀ (by positivity : 0 < ((n+k n:ℕ):ℝ))).mp hr
  exact hb'.le.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hp.1 _) (Nat.cast_nonneg _))

private lemma alloc_bounds (m n : ℕ) (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    (∑ j ∈ range (n+1), (min m j:ℕ)*binomialCardinalityProb n j p) ≤ min (m:ℝ) (n*p) := by
  apply le_min
  · calc
      _ ≤ ∑ j ∈ range (n+1), (m:ℝ)*binomialCardinalityProb n j p :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left m j) (mass_nonneg n j hp)
      _ = _ := by rw [← mul_sum,mass_sum,mul_one]
  · rw [← mass_mean n p]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right m j) (mass_nonneg n j hp)

theorem solution (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) {α σ Γ x p₀ b z : ℝ} (hΓ : Γ ∈ Ioc (0:ℝ) 1)
    (hσ : 0 < σ) (hx : 0 ≤ x) (hp₁ : p₀ ≤ 1) (hp₀ : σ/(1+x) < p₀)
    (hroom : Γ*α < σ ∨ (σ < α ∧ σ < p₀)) (hb : σ/(1+x) < b)
    (hz : 0 < z) (hz' : Γ < σ*z) (m s k : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 α))
    (hs : Tendsto (fun n : ℕ => (s n:ℝ)/n) atTop (𝓝 σ))
    (hk : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 x))
    (hn : ∀ᶠ n in atTop, s n ≤ m n ∧ m n ≤ n ∧ Γ*(m n:ℝ) ≤ s n)
    (hfamily : ∀ a : ℝ, 1 ≤ a → (l = 0 → a ≤ Real.exp 1) → (0 < l → l < 1 → a ≤ (1-l)^(-1/l)) →
      p₀ ≤ 1/a ∨ b ≤ (if l=0 then truncExp a else truncGP l a).real (Ici z)) :
    ∀ᶠ n in atTop, ∀ μ ∈ lambdaRegClass l, ENNReal.ofReal Γ * revOPT (m n) n μ ≤ revVCG (s n) (n+k n) μ := by
  have hN := hn.mono fun n h => h.1.trans (h.2.1.trans (Nat.le_add_right n (k n)))
  obtain ⟨e,he,hprob⟩ := highprob hx hb hs hk hN
  have hzc : Tendsto (fun n : ℕ => (s n:ℝ)/n*z*(1-e n)) atTop (𝓝 (σ*z)) := by
    simpa using (hs.mul_const z).mul (tendsto_const_nhds.sub he : Tendsto (fun n => 1-e n) atTop (𝓝 (1-0)))
  have hlarge : ∀ᶠ n in atTop, ∀ p ∈ Icc p₀ 1, 0 ≤ p →
      Γ*(∑ j ∈ range (n+1), (min (m n) j:ℕ)*binomialCardinalityProb n j p) ≤
      (s n:ℝ)*(1-binomialLowerTailProb (if Γ*α<σ then n+k n else n) (s n) p) := by
    by_cases hc : Γ*α < σ
    · obtain ⟨e',he',hprob'⟩ := highprob hx hp₀ hs hk hN
      have hs' : Tendsto (fun n : ℕ => (s n:ℝ)/n*(1-e' n)) atTop (𝓝 σ) := by
        simpa using hs.mul (tendsto_const_nhds.sub he' : Tendsto (fun n => 1-e' n) atTop (𝓝 (1-0)))
      filter_upwards [hprob',((hm.const_mul Γ).eventually_lt hs' hc),eventually_gt_atTop (0:ℕ)] with n hh hn' hn0
      intro p hp hp0
      rw [if_pos hc]
      have hg := mul_lt_mul_of_pos_right hn' (show 0 < (n:ℝ) by exact_mod_cast hn0)
      change Γ*((m n:ℝ)/n)*n < (s n:ℝ)/n*(1-e' n)*n at hg
      field_simp [show (n:ℝ) ≠ 0 by positivity] at hg
      have h := (alloc_bounds (m n) n p ⟨hp0,hp.2⟩).trans (min_le_left ..)
      nlinarith only [mul_le_mul_of_nonneg_left h hΓ.1.le,hg,mul_le_mul_of_nonneg_left (hh p hp hp0) (Nat.cast_nonneg (s n):0 ≤ (s n:ℝ))]
    · obtain ⟨hsa,hsp⟩ := hroom.resolve_left hc
      filter_upwards [endpoint_high_supply_guarantee hσ hsa hsp hp₁ hΓ.1.le m s hm hs (hn.mono fun n h => h.2)] with n hh
      intro p hp _; simpa [hc] using hh p hp
  filter_upwards [hlarge,hn,hprob,hzc.eventually_const_lt hz',eventually_gt_atTop (0:ℕ)] with n hhigh hn' hprob' hzc' hn0
  apply (extremal_fixed_supply_test l hl (s n) (m n) n (k n) hn'.1 hn'.2.1 Γ hΓ).mpr
  intro a ha h1 h2
  let T := if l=0 then truncExp a else truncGP l a
  obtain ⟨hT,hsupp,htail⟩ := model_base l a hl ha h1 h2
  letI : IsProbabilityMeasure T := hT
  have ha0 : 0 < a := by linarith
  have hp : 1/a ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one ha0).mpr ha⟩
  have both (N : ℕ) := endpoint_revenue_bounds T a ha0.le hsupp (m n) n (s n) N
  let A := ∑ j ∈ range (n+1), (min (m n) j:ℕ)*binomialCardinalityProb n j (1/a)
  have hopt : revOPTWith (m n) n T a = ENNReal.ofReal (a*A) := by
    rw [(both n).1,show T.real (Ici a) = 1/a from htail]
  change ENNReal.ofReal Γ * revOPTWith (m n) n T a ≤ _
  rw [hopt,← ENNReal.ofReal_mul hΓ.1.le]
  rcases hfamily a ha h1 h2 with hh|hh
  · let N := if Γ*α < σ then n+k n else n
    have hN' : N ≤ n+k n := by dsimp [N]; split <;> omega
    apply le_trans _ (vcg_mono (s n) T hN')
    apply le_trans _ ((both N).2 a ha0).1
    rw [show T.real (Ici a) = 1/a from htail]
    apply ENNReal.ofReal_le_ofReal
    have H := hhigh _ ⟨hh,hp.2⟩ hp.1
    change Γ*A ≤ (s n:ℝ)*(1-binomialLowerTailProb N (s n) (1/a)) at H
    nlinarith only [mul_le_mul_of_nonneg_left H ha0.le]
  · apply le_trans _ ((both (n+k n)).2 z hz).1
    apply ENNReal.ofReal_le_ofReal
    have hA := (alloc_bounds (m n) n (1/a) hp).trans (min_le_right ..)
    change A ≤ (n:ℝ)*(1/a) at hA
    have hAn : a*A ≤ n := by
      have HH := mul_le_mul_of_nonneg_left hA ha0.le
      calc
        _ ≤ a*((n:ℝ)*(1/a)) := HH
        _ = n := by field_simp
    have htail' := hprob' (T.real (Ici z)) ⟨hh,ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := T) (s := Ici z))⟩ ENNReal.toReal_nonneg
    have H := mul_lt_mul_of_pos_right hzc' (show 0 < (n:ℝ) by exact_mod_cast hn0)
    change Γ*n < (s n:ℝ)/n*z*(1-e n)*n at H
    field_simp [show (n:ℝ) ≠ 0 by positivity] at H
    nlinarith only [mul_le_mul_of_nonneg_left hAn hΓ.1.le,H,mul_le_mul_of_nonneg_left htail' (mul_nonneg (Nat.cast_nonneg (s n):0 ≤ (s n:ℝ)) hz.le)]
