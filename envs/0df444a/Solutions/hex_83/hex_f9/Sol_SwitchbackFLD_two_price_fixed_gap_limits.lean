-- Prove2me | solution 1 for SwitchbackFLD.two_price_fixed_gap_limits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:20:01.373627+00:00
-- url     : https://prove2.me/submissions/baecc17a-cab1-4812-8fe3-d81c284b1799

import Theorems.hex_b9.hex_bc.Thm_SwitchbackFLD_lemma_2
import Theorems.hex_f7.hex_b2.Thm_SwitchbackFLD_same_day_fixed_price_mean
import Theorems.hex_c1.hex_64.Thm_SwitchbackFLD_geometric_horizon_limit
import Theorems.hex_83.hex_d2.Thm_SwitchbackFLD_two_price_cumulative_sandwich
import Theorems.hex_50.hex_48.Thm_SwitchbackFLD_expected_trailing_high_count
import Theorems.hex_0b.hex_5a.Thm_SwitchbackFLD_expected_price_normalized_average
open SwitchbackFLD MeasureTheory Filter Topology
private noncomputable def av {T} (Q : Fin 2 → ℝ) (f : (Fin T → Fin 2) → ℝ) :=
  ∑ j, (∏ k, Q (j k)) * f j
private theorem av_const {T} {Q : Fin 2 → ℝ} (hs : ∑ i, Q i = 1) (c : ℝ) : av (T:=T) Q (fun _ => c) = c := by
  unfold av
  rw [← Finset.sum_mul]
  have h := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset (Fin 2))) (fun _ i => Q i)
  simpa [hs] using congrArg (· * c) h.symm
private theorem av_mono {T} {Q : Fin 2 → ℝ} (hQ : ∀ i, 0 < Q i) {f g : (Fin T → Fin 2) → ℝ}
    (h : ∀ j, f j ≤ g j) : av Q f ≤ av Q g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (Finset.prod_nonneg fun _ _ => (hQ _).le)
private theorem cond_bound (S Q : Fin 2 → ℝ) (d V : ℝ) (P : Population)
    (hP : IsModel V P) (hm : SalesMeasurable S Q d P) (hq : ∀ i, 0 < Q i) (hs : ∑ i, Q i = 1)
    (T : ℕ) (lo hi r : ℝ) (hr : 0 < r) (hgap : lo+r ≤ hi-r)
    (policy : ∀ (ι : ℕ → Fin 2) t, 1 ≤ t → ∀ ω, let z := if ι (t-1) = 0 then hi else lo
      (z+r ≤ P.val ω → BuysAt S Q d P ι ω t) ∧ (BuysAt S Q d P ι ω t → z-r ≤ P.val ω)) :
    let A := fun z => cesaro (fun t => staticDemand P t z) T
    let HC := av Q (fun j : Fin T → Fin 2 => Cagg S Q d P T (extendPath j) 0)
    let TC := av Q (fun j : Fin T → Fin 2 => cesaro (totalSales S Q d P (extendPath j)) T)
    A (hi+r) ≤ HC ∧ HC ≤ A (hi-r) ∧ A (lo+r) - (1 / (1-Q 0)) / T ≤ TC ∧ TC ≤ A (lo-r) := by
  classical
  intro A HC TC
  let I := Finset.Icc 1 T
  let H (j : Fin T → Fin 2) := I.filter (fun t => extendPath j (t-1) = 0)
  let ok (j : Fin T → Fin 2) (t : ℕ) := ∃ u ∈ Finset.Icc t T, extendPath j (u-1) ≠ 0
  let R (j : Fin T → Fin 2) := ∑ t ∈ I, if ok j t then (0:ℝ) else 1
  have stat (t) (ht : t ∈ I) (z) : staticDemand P t z ≤ 1 := by
    have ha := hP.2.2.2.2.2.1 _ (Finset.mem_Icc.mp ht).1
    have h := ENNReal.toReal_mono (ne_of_eq_of_ne ha ENNReal.one_ne_top) (measure_mono
      (show {ω | P.arr ω=t ∧ z ≤ P.val ω} ⊆ {ω | P.arr ω=t} from fun _ h => h.1))
    simpa [staticDemand,ha] using h
  have hpath (j : Fin T → Fin 2) := two_price_cumulative_sandwich S Q d V P hP hm T (extendPath j) lo hi r hr hgap (policy (extendPath j))
  have form (j : Fin T → Fin 2) (a : ℕ → ℝ) :
      agg Q a (extendPath j) T 0 = 1/(Q 0*T) * ∑ t ∈ H j, a t := by
    unfold agg H I; simp [Finset.sum_filter]
  have pos : 0 ≤ 1/(Q 0 * T) := by have := hq 0; positivity
  have ah z : av Q (fun j => agg Q (fun t => staticDemand P t z) (extendPath j) T 0) = A z :=
    expected_price_normalized_average Q hs 0 (hq 0).ne' _
  refine ⟨?_,?_,?_,?_⟩
  · rw [← ah]; apply av_mono hq
    intro j; dsimp only [Cagg]; rw [form,form]
    exact mul_le_mul_of_nonneg_left (hpath j).1 pos
  · rw [← ah]; apply av_mono hq
    intro j; dsimp only [Cagg]; rw [form,form]
    exact mul_le_mul_of_nonneg_left (hpath j).2.1 pos
  · have hpj (j : Fin T → Fin 2) : A (lo+r) - R j / T ≤ cesaro (totalSales S Q d P (extendPath j)) T := by
      have err : (∑ t ∈ I, staticDemand P t (lo+r)) - R j ≤ ∑ t ∈ I.filter (ok j), staticDemand P t (lo+r) := by
        unfold R; rw [← Finset.sum_sub_distrib,Finset.sum_filter]
        apply Finset.sum_le_sum
        intro t ht; split_ifs <;> linarith [stat t ht (lo+r)]
      have h := mul_le_mul_of_nonneg_left (err.trans (hpath j).2.2.1) (show 0 ≤ 1/(T:ℝ) by positivity)
      dsimp [A,cesaro]; simpa only [mul_sub,one_div,div_eq_inv_mul,mul_one,I] using h
    have hrb : av Q R ≤ 1/(1-Q 0) := expected_trailing_high_count Q hq hs T
    have hav := av_mono hq hpj
    have eq : av Q (fun j => A (lo+r) - R j / T) = A (lo+r) - av Q R / T := by
      unfold av
      simp only [mul_sub, ← mul_div_assoc,Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [show (∑ j : Fin T → Fin 2, (∏ k, Q (j k))*A (lo+r)) = _ from av_const hs (A (lo+r))]
    rw [eq] at hav
    exact (sub_le_sub_left (div_le_div_of_nonneg_right hrb (Nat.cast_nonneg T)) _).trans hav
  · rw [← av_const (T:=T) hs (A (lo-r))]
    exact av_mono hq fun j => mul_le_mul_of_nonneg_left (hpath j).2.2.2 (by positivity)


private theorem geosum_bound (d : ℝ) (hd : 0 < d) (hd' : d < 1) {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ k, |f k| ≤ M) : Summable (fun k => d*(1-d)^k * f k) :=
  Summable.of_norm_bounded (((summable_geometric_of_lt_one (sub_nonneg.mpr hd'.le) (sub_lt_self 1 hd)).mul_left d).mul_right M)
    (fun k => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _))]
                 exact mul_le_mul_of_nonneg_left (hf k) (mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _)))

private theorem squeeze_param {f : ℝ → ℝ} {L : ℝ} {g h : ℝ → ℝ → ℝ} {l u : ℝ → ℝ}
    (lo : Tendsto l (𝓝[>] 0) (𝓝 L)) (hi : Tendsto u (𝓝[>] 0) (𝓝 L))
    (hl : ∀ r > 0, Tendsto (g r) (𝓝[>] 0) (𝓝 (l r)))
    (hu : ∀ r > 0, Tendsto (h r) (𝓝[>] 0) (𝓝 (u r)))
    (hb : ∀ r > 0, ∀ᶠ d in 𝓝[>] 0, g r d ≤ f d ∧ f d ≤ h r d) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (lo.eventually_const_lt ha)).exists
    filter_upwards [(hl r hr).eventually_const_lt hr', hb r hr] with d hd hb'
    exact hd.trans_le hb'.1
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (hi.eventually_lt_const ha)).exists
    filter_upwards [(hu r hr).eventually_lt_const hr', hb r hr] with d hd hb'
    exact hb'.2.trans_lt hd


private theorem sales_bound {K : ℕ} (S q : Fin (K+1) → ℝ) (δ V : ℝ) (P : Population)
    (hP : IsModel V P) (hm : SalesMeasurable S q δ P) (T : ℕ) (ι : ℕ → Fin (K+1)) :
    ∑ t ∈ Finset.Icc 1 T, totalSales S q δ P ι t ≤ (T : ℝ) := by
  classical
  let A := fun t => {ω | FirstBuyAt S q δ P ι ω t}
  let B := fun t => {ω | P.arr ω = t}
  let s := Finset.Icc 1 T
  have hsub : (⋃ t ∈ s, A t) ⊆ (⋃ t ∈ s, B t) := by
    intro ω h
    simp only [Set.mem_iUnion] at h ⊢
    obtain ⟨t, ht, hb⟩ := h
    exact ⟨P.arr ω, Finset.mem_Icc.mpr ⟨hP.2.2.2.2.1 ω, hb.1.trans (Finset.mem_Icc.mp ht).2⟩, rfl⟩
  have hmass : ∑ t ∈ s, P.μ (B t) = (T : ENNReal) := by
    calc
      _ = ∑ _t ∈ s, (1 : ENNReal) := Finset.sum_congr rfl fun t ht => hP.2.2.2.2.2.1 t (Finset.mem_Icc.mp ht).1
      _ = _ := by simp [s]
  have hdis : Set.PairwiseDisjoint (↑s) A := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro ω hi' hj'
    rcases lt_or_gt_of_ne hne with h|h
    · exact hj'.2.2 i hi'.1 h hi'.2.1
    · exact hi'.2.2 j hj'.1 h hj'.2.1
  have hle : ∑ t ∈ s, P.μ (A t) ≤ (T : ENNReal) := by
    rw [← measure_biUnion_finset hdis (fun t _ => (hm ι t).1), ← hmass]
    exact (measure_mono hsub).trans (measure_biUnion_finset_le ..)
  have hfin : ∀ t ∈ s, P.μ (A t) ≠ ⊤ := by
    intro t ht
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top T) ((Finset.single_le_sum (fun i _ => (zero_le : 0 ≤ P.μ (A i))) ht).trans hle)
  have := ENNReal.toReal_mono (ENNReal.natCast_ne_top T) hle
  change ∑ t ∈ s, (P.μ (A t)).toReal ≤ (T : ℝ)
  simpa only [ENNReal.toReal_sum hfin, ENNReal.toReal_natCast] using this



private theorem Nbound {K : ℕ} (S q : Fin (K+1) → ℝ) (d V : ℝ) (P : Population)
    (hP : IsModel V P) (i : Fin (K+1)) (hq : 0 < q i) (T : ℕ) (ι : ℕ → Fin (K+1)) :
    |Nagg S q d P T ι i| ≤ 1/q i := by
  have hb (t) (ht : t ∈ Finset.Icc 1 T) : sameDaySales S q d P ι t ≤ 1 := by
    have ha := hP.2.2.2.2.2.1 t (Finset.mem_Icc.mp ht).1
    have h := ENNReal.toReal_mono (ne_of_eq_of_ne ha ENNReal.one_ne_top) (measure_mono
      (show {ω | P.arr ω=t ∧ BuysAt S q d P ι ω t} ⊆ {ω | P.arr ω=t} from fun _ h => h.1))
    simpa [ha,sameDaySales] using h
  unfold Nagg agg
  have hpos (t) : 0 ≤ sameDaySales S q d P ι t := ENNReal.toReal_nonneg
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => mul_nonneg (hpos t) (by split_ifs <;> norm_num)))]
  rcases eq_or_ne T 0 with rfl|ht
  · simp [hq.le]
  have hn : 0 < (T:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
  calc
    _ ≤ 1/(q i*T) * ∑ _t ∈ Finset.Icc 1 T, (1:ℝ) := by
      gcongr with t ht'
      split_ifs <;> simp [hb t ht']
    _ = _ := by simp; field_simp

private theorem weights {K T : ℕ} {q : Fin (K+1) → ℝ} (hs : ∑ i, q i = 1) :
    (∑ j : Fin T → Fin (K+1), ∏ t, q (j t)) = 1 := by
  simpa [hs] using (Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset (Fin (K+1)))) (fun _ i => q i)).symm

private theorem bounded_series {K : ℕ} (q : Fin (K+1) → ℝ) (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (d : ℝ) (hd : 0 < d) (hd' : d<1) (f : ℕ → (ℕ → Fin (K+1)) → ℝ) {M : ℝ} (hb : ∀ T ι, |f T ι| ≤ M) :
    Summable (fun k : ℕ => d*(1-d)^k * ∑ j : Fin (k+1) → Fin (K+1), (∏ t, q (j t)) * f (k+1) (extendPath j)) := by
  refine Summable.of_norm_bounded (((summable_geometric_of_lt_one (sub_nonneg.mpr hd'.le) (sub_lt_self 1 hd)).mul_left d).mul_right M) ?_
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j : Fin (k+1) → Fin (K+1), (∏ t, q (j t))*M := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => (hq _).le)]
      exact mul_le_mul_of_nonneg_left (hb _ _) (Finset.prod_nonneg fun _ _ => (hq _).le)
    _ = _ := by rw [← Finset.sum_mul, weights hs,one_mul]

private theorem sw_diff {K : ℕ} (q : Fin (K+1) → ℝ) (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (d e : ℝ) (hd : 0 < d) (hd' : d < 1) (f g : ℕ → (ℕ → Fin (K+1)) → ℝ) {M N : ℝ}
    (hf : ∀ T j, |f T j| ≤ M) (hg : ∀ T j, |g T j| ≤ N) :
    (swExp q d f - swExp q d g)/e = swExp q d (fun T j => (f T j-g T j)/e) := by
  have s0 := bounded_series q hq hs d hd hd' f hf
  have s1 := bounded_series q hq hs d hd hd' g hg
  unfold swExp
  rw [← s0.tsum_sub s1, ← tsum_div_const]
  apply tsum_congr
  intro k
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib]


private theorem Cbound {K : ℕ} (S q : Fin (K+1) → ℝ) (d V : ℝ) (P : Population)
    (hP : IsModel V P) (hm : SalesMeasurable S q d P) (i : Fin (K+1)) (hq : 0 < q i) (T : ℕ) (ι : ℕ → Fin (K+1)) :
    |Cagg S q d P T ι i| ≤ 1/q i := by
  have hpos (t) : 0 ≤ totalSales S q d P ι t := ENNReal.toReal_nonneg
  unfold Cagg agg
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => mul_nonneg (hpos t) (by split_ifs <;> norm_num)))]
  rcases eq_or_ne T 0 with rfl|ht
  · simp [hq.le]
  have hn : 0 < (T:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
  calc
    _ ≤ 1/(q i*T) * (∑ t ∈ Finset.Icc 1 T, totalSales S q d P ι t) := by
      gcongr with t ht'
      split_ifs <;> simp [hpos]
    _ ≤ 1/(q i*T) * T := mul_le_mul_of_nonneg_left (sales_bound S q d V P hP hm T ι) (by positivity)
    _ = _ := by field_simp

private theorem random_sandwich (f : ℝ → ℕ → ℝ) (A B : ℝ → ℕ → ℝ) (l u : ℝ → ℝ) (L : ℝ)
    (hl : Tendsto l (𝓝[>] 0) (𝓝 L)) (hu : Tendsto u (𝓝[>] 0) (𝓝 L))
    (ha : ∀ r > 0, Tendsto (A r) atTop (𝓝 (l r))) (hb : ∀ r > 0, Tendsto (B r) atTop (𝓝 (u r)))
    (hbound : ∀ r > 0, ∀ᶠ d in 𝓝[>] 0, ∀ k, A r k ≤ f d k ∧ f d k ≤ B r k) :
    Tendsto (fun d => ∑' k : ℕ, d*(1-d)^k*f d k) (𝓝[>] 0) (𝓝 L) := by
  apply squeeze_param (g := fun r d => ∑' k, d*(1-d)^k*A r k) (h := fun r d => ∑' k, d*(1-d)^k*B r k) hl hu
    (fun r hr => geometric_horizon_limit _ _ (ha r hr)) (fun r hr => geometric_horizon_limit _ _ (hb r hr))
  intro r hr
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ (ha r hr)).exists_norm_le
  obtain ⟨N,hN⟩ := (Metric.isBounded_range_of_tendsto _ (hb r hr)).exists_norm_le
  filter_upwards [hbound r hr,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with d H hd hd'
  change 0 < d at hd; change d < 1 at hd'
  have s := geosum_bound d hd hd' (f:=f d) (M:=max M N) (fun k => abs_le.mpr
    ⟨by have := hM _ ⟨k,rfl⟩; rw [Real.norm_eq_abs,abs_le] at this; grind,
     by have := hN _ ⟨k,rfl⟩; rw [Real.norm_eq_abs,abs_le] at this; grind⟩)
  exact ⟨(geosum_bound d hd hd' (fun k => hM _ ⟨k,rfl⟩)).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (H k).1 (by positivity)) s,
    s.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (H k).2 (by positivity)) (geosum_bound d hd hd' (fun k => hN _ ⟨k,rfl⟩))⟩

theorem solution (V pstar q γ : ℝ) (hp : 0 < pstar) (hq : 0 < q ∧ q < 1) (P : Population)
    (hP : IsModel V P) (hγ : ∀ ω, P.pat ω = γ) (hA1 : ∃ Γ, Assumption1 Γ P)
    (hA2 : Assumption2 P) (hA3 : ∃ ϵ0 d0 ρ : ℝ, 0 < ϵ0 ∧ Assumption3 pstar ϵ0 d0 ρ P)
    (hmeas : ∀ ϵ δ : ℝ, 0 < ϵ → (∀ i, 0 ≤ twoS pstar ϵ i) → 0 < δ → δ < 1 →
      SalesMeasurable (twoS pstar ϵ) (twoQ q) δ P) :
    ∀ ϵ : ℝ, 0 < ϵ → ϵ < pstar →
      let L := (avgDemand P (pstar + (γ / (1 - γ) * q) * ϵ) - avgDemand P (pstar - ϵ)) / ϵ
      ((∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable (twoQ q) δ (naiveTotal pstar q P ϵ δ)) ∧
        Tendsto (fun δ => swExp (twoQ q) δ (naiveTotal pstar q P ϵ δ)) (𝓝[>] 0) (𝓝 (L / q))) ∧
      ((∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable (twoQ q) δ (naiveSameDay pstar q P ϵ δ)) ∧
        Tendsto (fun δ => swExp (twoQ q) δ (naiveSameDay pstar q P ϵ δ)) (𝓝[>] 0) (𝓝 L)) := by
  intro e he hep
  let a := γ/(1-γ)*q
  let hi := pstar+a*e
  let lo := pstar-e
  let S := twoS pstar e
  let Q := twoQ q
  have hQ (i) : 0 < Q i := by fin_cases i <;> simp [Q,twoQ] <;> linarith [hq.1,hq.2]
  have hs : ∑ i, Q i = 1 := by simp [Q,twoQ,Fin.sum_univ_two]
  have hS (i) : 0 ≤ S i ∧ S i ≤ pstar := by fin_cases i <;> constructor <;> simp [S,twoS] <;> linarith
  have anti : StrictAnti S := by intro x y h; fin_cases x <;> fin_cases y <;> simp_all [S,twoS,Fin.lt_def]
  obtain ⟨Γ,hΓ⟩ := hA1
  have hz0 : S 0 + optionValue S Q γ (S 0) = hi := by simp [S,Q,twoS,twoQ,optionValue,Fin.sum_univ_two,he.le,a,hi]; ring
  have hz1 : S 1 + optionValue S Q γ (S 1) = lo := by simp [S,Q,twoS,twoQ,optionValue,Fin.sum_univ_two,he.le,lo]
  have nonempty : Nonempty P.Ω := by
    by_contra! hn
    have := hP.2.2.2.2.2.1 1 le_rfl
    have emp : {ω | P.arr ω = 1} = ∅ := Set.eq_empty_of_isEmpty _
    simp [emp] at this
  obtain ⟨ω⟩ := nonempty
  have hg0 : 0 ≤ γ := hγ ω ▸ (hP.2.2.2.2.2.2.2 ω).1
  have hg1 : γ < 1 := hγ ω ▸ (hΓ.2 ω).trans hΓ.1
  have hgap : lo < hi := by dsimp [hi,lo,a]; nlinarith [mul_nonneg (mul_nonneg (div_nonneg hg0 (sub_nonneg.mpr hg1.le)) hq.1.le) he.le]
  let R (r : ℝ) := min r ((hi-lo)/3)
  have hR (r) (hr : 0<r) : 0 < R r := lt_min hr (by linarith)
  have tR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    simpa [R,min_eq_left (show (0:ℝ) ≤ (hi-lo)/3 by linarith)] using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).min (tendsto_const_nhds (x:=(hi-lo)/3))
  let A (z : ℝ) (k : ℕ) := cesaro (fun t => staticDemand P t z) (k+1)
  have tA (z) : Tendsto (A z) atTop (𝓝 (avgDemand P z)) := by
    obtain ⟨l,hl⟩ := hA2.1 z
    rw [show avgDemand P z = l from hl.limUnder_eq]; exact hl.comp (tendsto_add_atTop_nat 1)
  let H d (k : ℕ) := av Q (fun j : Fin (k+1) → Fin 2 => Cagg S Q d P (k+1) (extendPath j) 0)
  let U d (k : ℕ) := av Q (fun j : Fin (k+1) → Fin 2 => cesaro (totalSales S Q d P (extendPath j)) (k+1))
  let C := Γ * max V pstar / (1-Γ)^2
  have near : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1 :=
    (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  have meas d (hd : 0<d ∧ d<1) : SalesMeasurable S Q d P := hmeas e d he (fun i => (hS i).1) hd.1 hd.2
  have bounds (r) (hr : 0 < r) : ∀ᶠ d in 𝓝[>] 0, ∀ k, A (hi+R r) k ≤ H d k ∧ H d k ≤ A (hi-R r) k ∧
      A (lo+R r) k - (1/(1-Q 0))/(k+1:ℕ) ≤ U d k ∧ U d k ≤ A (lo-R r) k := by
    have small : ∀ᶠ d : ℝ in 𝓝[>] 0, C*d < R r := by
      apply (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto).eventually_lt_const
      simpa using hR r hr
    filter_upwards [near,small] with d hd hdC
    intro k
    apply cond_bound S Q d V P hP (meas _ hd) hQ hs (k+1) lo hi (R r) (hR r hr) (by dsimp [R]; linarith [min_le_right r ((hi-lo)/3)])
    intro ι t ht ω
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    have hh := lemma_2 S Q V pstar Γ hS anti hQ hs hΓ.1 (P.val ω) (P.pat ω) (hP.2.2.2.2.2.2.1 ω)
        ⟨(hP.2.2.2.2.2.2.2 ω).1,hΓ.2 ω⟩ (P.post ω 1 S Q d) d hd (fun j : Fin (m+1) => ι j)
    have hz : S (ι m)+optionValue S Q γ (S (ι m)) = (if ι m = 0 then hi else lo) := by
      generalize ι m = j; fin_cases j <;> first | exact hz0 | exact hz1
    change (_ → BuysAt S Q d P ι ω (m+1)) ∧ (_ → _)
    simp only [show expHist S (fun j : Fin (m+1) => ι j) = pathHist S ι (m+1) from rfl, Fin.val_last,hγ ω,hz] at hh
    change ((_ + C*d ≤ _ → _) ∧ (_ < _ - C*d → _)) at hh
    change ((if ι m = 0 then hi else lo)+R r ≤ _ → _) ∧ (_ → (if ι m = 0 then hi else lo)-R r ≤ _)
    simp only [BuysAt, hγ ω]
    refine ⟨fun h => hh.1 (by linarith),fun h => le_of_not_gt (fun hn => hh.2 (by linarith) h)⟩
  have contA := hA2.2.1.continuous
  have plus (z : ℝ) : Tendsto (fun r => avgDemand P (z+R r)) (𝓝[>] 0) (𝓝 (avgDemand P z)) := by
    simpa [Function.comp_def] using (contA.tendsto (z+0)).comp ((tendsto_const_nhds (x:=z)).add tR)
  have minus (z : ℝ) : Tendsto (fun r => avgDemand P (z-R r)) (𝓝[>] 0) (𝓝 (avgDemand P z)) := by
    simpa [Function.comp_def] using (contA.tendsto (z-0)).comp ((tendsto_const_nhds (x:=z)).sub tR)
  have hH : Tendsto (fun d => ∑' k, d*(1-d)^k * H d k) (𝓝[>] 0) (𝓝 (avgDemand P hi)) :=
    random_sandwich H (fun r => A (hi+R r)) (fun r => A (hi-R r)) _ _ _ (plus hi) (minus hi)
      (fun _ _ => tA _) (fun _ _ => tA _) fun r hr => (bounds r hr).mono fun d h k => ⟨(h k).1,(h k).2.1⟩
  have hU : Tendsto (fun d => ∑' k, d*(1-d)^k * U d k) (𝓝[>] 0) (𝓝 (avgDemand P lo)) := by
    apply random_sandwich U (fun r k => A (lo+R r) k - (1/(1-Q 0))/(k+1:ℕ)) (fun r => A (lo-R r)) _ _ _ (plus lo) (minus lo) _ (fun _ _ => tA _)
    · exact fun r hr => (bounds r hr).mono fun d h k => (h k).2.2
    · intro r hr
      have zz := (tendsto_const_div_atTop_nhds_zero_nat (1/(1-Q 0))).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using (tA (lo+R r)).sub zz
  let X (d : ℝ) T (j : ℕ → Fin 2) := Cagg S Q d P T j 0
  let Y (d : ℝ) T (j : ℕ → Fin 2) := cesaro (totalSales S Q d P j) T
  have hX (d) (hd : 0<d ∧ d<1) := Cbound S Q d V P hP (meas d hd) 0 (hQ 0)
  have hY (d) (hd : 0<d ∧ d<1) (T j) : |Y d T j| ≤ 1 := by
    dsimp [Y,cesaro]
    have hn : ∀ t, 0 ≤ totalSales S Q d P j t := fun _ => ENNReal.toReal_nonneg
    rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => hn t))]
    have := mul_le_mul_of_nonneg_left (sales_bound S Q d V P hP (meas d hd) T j) (show 0 ≤ 1/(T:ℝ) by positivity)
    rcases eq_or_ne T 0 with rfl|h
    · simp
    · simpa [show (T:ℝ) ≠ 0 by exact_mod_cast h] using this
  have path_eq (d T j) : naiveTotal pstar q P e d T j = (X d T j - Y d T j)/(e*q) := by
    let c := totalSales S Q d P j
    let v := fun (i : Fin 2) => ∑ t ∈ Finset.Icc 1 T, c t * (if j (t-1) = i then (1:ℝ) else 0)
    have split : (∑ t ∈ Finset.Icc 1 T, c t) = v 0+v 1 := by
      unfold v; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t ht
      generalize j (t-1) = u; fin_cases u <;> norm_num <;> grind
    change (1 / ((1-q)*T) * v 0 - 1/(q*T)*v 1)/e =
      (1/((1-q)*T)*v 0 - 1/(T:ℝ)*(∑ t ∈ Finset.Icc 1 T, c t))/(e*q)
    rw [split]
    by_cases h : (T:ℝ)=0
    · simp [h]
    field_simp [he.ne',hq.1.ne',(sub_pos.mpr hq.2).ne',h]; ring
  constructor
  · constructor
    · filter_upwards [near] with d hd
      apply bounded_series Q hQ hs d hd.1 hd.2 (fun T j => |naiveTotal pstar q P e d T j|) (M:=(1/Q 0+1)/(e*q))
      intro T j
      simp only [abs_abs,path_eq,abs_div,abs_of_pos (mul_pos he hq.1)]
      exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add (hX d hd T j) (hY d hd T j))) (mul_pos he hq.1).le
    · have hlim := (hH.sub hU).div_const (e*q)
      rw [div_mul_eq_div_div] at hlim
      apply hlim.congr'
      filter_upwards [near] with d hd
      change (swExp Q d (X d) - swExp Q d (Y d))/(e*q) = _
      rw [show naiveTotal pstar q P e d = (fun T j => (X d T j - Y d T j)/(e*q)) from funext fun T => funext fun j => path_eq d T j]
      exact sw_diff Q hQ hs d (e*q) hd.1 hd.2 (X d) (Y d) (hX d hd) (hY d hd)
  · let N := fun i d T j => Nagg S Q d P T j i
    have hN (i d T j) : |N i d T j| ≤ 1/Q i := Nbound S Q d V P hP i (hQ i) T j
    constructor
    · filter_upwards [near] with d hd
      apply bounded_series Q hQ hs d hd.1 hd.2 (fun T j => |(N 0 d T j-N 1 d T j)/e|) (M := (1/Q 0+1/Q 1)/e)
      intro T j
      simp only [abs_abs,abs_div,abs_of_pos he]
      exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add (hN 0 d T j) (hN 1 d T j))) he.le
    · have hm (i : Fin 2) := same_day_fixed_price_mean S Q V pstar Γ γ P hP hΓ hγ hA2 hS anti hQ hs i
      have h0 := hm 0; have h1 := hm 1
      rw [hz0] at h0; rw [hz1] at h1
      apply ((h0.sub h1).div_const e).congr'
      filter_upwards [near] with d hd
      exact sw_diff Q hQ hs d e hd.1 hd.2 (N 0 d) (N 1 d) (hN 0 d) (hN 1 d)
