-- Prove2me | solution 1 for SwitchbackFLD.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:46:59.089616+00:00
-- url     : https://prove2.me/submissions/eb8fea67-6d1c-4d5b-92e3-19bdf25ea912

import Theorems.hex_ad.hex_8d.Thm_SwitchbackFLD_three_price_average_cutoff_bias
import Definitions.hex_f0.hex_be.Def_SwitchbackFLD_CutoffDemand
import Theorems.hex_b9.hex_bc.Thm_SwitchbackFLD_lemma_2
import Theorems.hex_0b.hex_5a.Thm_SwitchbackFLD_expected_price_normalized_average
import Theorems.hex_c1.hex_64.Thm_SwitchbackFLD_geometric_horizon_limit
open SwitchbackFLD Filter Topology MeasureTheory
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

private theorem sale_bounds {K : ℕ} (S q : Fin (K+1) → ℝ) (V pbar Γ : ℝ) (P : Population)
    (hP : IsModel V P) (hA : Assumption1 Γ P)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ pbar) (hanti : StrictAnti S) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (i : Fin (K+1)) (d r : ℝ) (hd : 0 < d) (hd' : d < 1)
    (hsmall : Γ * max V pbar / (1-Γ)^2 * d < r) (t : ℕ) (ht : 1 ≤ t) (ι : ℕ → Fin (K+1)) (hi : ι (t-1) = i) :
      cutoffDemand P t (fun g => (S i + optionValue S q g (S i))+r) ≤ sameDaySales S q d P ι t ∧
      sameDaySales S q d P ι t ≤ cutoffDemand P t (fun g => (S i + optionValue S q g (S i))-r) := by
    let z (ω : P.Ω) := S i + optionValue S q (P.pat ω) (S i)
    let C := Γ * max V pbar / (1-Γ)^2
    change C*d < r at hsmall
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    change ι m = i at hi
    let buys := {ω | P.arr ω = m+1 ∧ BuysAt S q d P ι ω (m+1)}
    have dec (ω : P.Ω) := lemma_2 S q V pbar Γ hS hanti hq hs hA.1 (P.val ω) (P.pat ω)
        (hP.2.2.2.2.2.2.1 ω) ⟨(hP.2.2.2.2.2.2.2 ω).1, hA.2 ω⟩ (P.post ω K S q d) d ⟨hd,hd'⟩
        (fun j : Fin (m+1) => ι j)
    have rule (ω : P.Ω) : (z ω+C*d ≤ P.val ω → BuysAt S q d P ι ω (m+1)) ∧
        (P.val ω < z ω-C*d → ¬ BuysAt S q d P ι ω (m+1)) := by
      simpa only [BuysAt, show expHist S (fun j : Fin (m+1) => ι j) = pathHist S ι (m+1) from rfl, Fin.val_last,hi,z,C] using dec ω
    have mf {s : Set P.Ω} (hsub : s ⊆ {ω | P.arr ω = m+1}) : P.μ s ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hP.2.2.2.2.2.1 _ (by omega)]; exact ENNReal.one_ne_top) (measure_mono hsub)
    constructor
    · apply ENNReal.toReal_mono (mf (fun _ h => h.1)) (measure_mono ?_)
      exact fun ω h => ⟨h.1, (rule ω).1 (by have hv : z ω+r ≤ P.val ω := h.2;linarith)⟩
    · apply ENNReal.toReal_mono (mf (fun _ h => h.1)) (measure_mono ?_)
      exact fun ω h => ⟨h.1, le_of_not_gt (fun (hn : P.val ω < z ω-r) => (rule ω).2 (by linarith) h.2)⟩
private theorem arrival_limit (p e V Γ : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1)
    (P : Population) (hP : IsModel V P) (hΓ : Assumption1 Γ P) (he : 0<e) (hS : ∀ i,0≤threeS p e i)
    (profile : ∀ i : Fin 3, let z := threeCut p e q i
      (∀ᶠ x : ℝ in 𝓝 0, Tendsto (cesaro (fun t => cutoffDemand P t (fun g => z g+x)))
        atTop (𝓝 (avgCutoffDemand P (fun g => z g+x)))) ∧
      Tendsto (fun x => avgCutoffDemand P (fun g => z g+x)) (𝓝 0) (𝓝 (avgCutoffDemand P z))) :
    ∀ i : Fin 3, Tendsto (fun d => swExp q d (fun T j => Nagg (threeS p e) q d P T j i))
      (𝓝[>] 0) (𝓝 (avgCutoffDemand P (threeCut p e q i))) := by
  intro i
  let S := threeS p e
  have hrange (i) : 0≤S i ∧ S i≤p := ⟨hS _,by fin_cases i <;> simp [S,threeS] <;> linarith⟩
  have anti : StrictAnti S := by intro x y h;fin_cases x <;> fin_cases y <;> simp_all [S,threeS,Fin.lt_def] <;> linarith
  let z := threeCut p e q
  let D (i : Fin 3) (x : ℝ) (k : ℕ) := cesaro (fun t => cutoffDemand P t (fun g => z i g+x)) (k+1)
  let L (i : Fin 3) (x : ℝ) := avgCutoffDemand P (fun g => z i g+x)
  have hL (i : Fin 3) : Tendsto (L i) (𝓝 0) (𝓝 (L i 0)) := by simpa only [L,add_zero] using (profile i).2
  have hAll : ∀ᶠ x : ℝ in 𝓝 0, ∀ i : Fin 3, Tendsto (D i x) atTop (𝓝 (L i x)) := by
    apply Filter.eventually_all.mpr; intro i
    exact (profile i).1.mono fun x hx => hx.comp (tendsto_add_atTop_nat 1)
  obtain ⟨w,hw,hwin⟩ := Metric.mem_nhds_iff.mp hAll
  let R (r : ℝ) := min r (w/2)
  have pos r (hr : 0<r) : 0<R r := lt_min hr (by positivity)
  have small r : R r < w := (min_le_right ..).trans_lt (by linarith)
  have good {x} (hx : |x|<w) := hwin (show x ∈ Metric.ball (0:ℝ) w by simpa [Metric.mem_ball,Real.dist_eq] using hx)
  have tR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    simpa [R,min_eq_left (show (0:ℝ) ≤ w/2 by positivity)] using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).min (tendsto_const_nhds (x:=w/2))
  let F (d : ℝ) (k : ℕ) := ∑ j : Fin (k+1) → Fin 3,(∏ t,q (j t))*Nagg S q d P (k+1) (extendPath j) i
  have sandwich := random_sandwich F (fun r => D i (R r)) (fun r => D i (-R r))
    (fun r => L i (R r)) (fun r => L i (-R r)) (L i 0)
    ((hL i).comp tR) ((hL i).comp (by simpa using tR.neg))
    (fun r hr => good (x:=R r) (by rw [abs_of_pos (pos r hr)];exact small r) i)
    (fun r hr => good (x:=-R r) (by rw [abs_neg,abs_of_pos (pos r hr)];exact small r) i) ?_
  · simpa only [swExp,F,L,z,add_zero,S] using sandwich
  · intro r hr
    let c := Γ*max V p/(1-Γ)^2
    have sc : ∀ᶠ d : ℝ in 𝓝[>] 0, c*d<R r := by
      apply (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto).eventually_lt_const
      simpa using pos r hr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)),sc] with d hd hd' hc
    change 0<d at hd;change d<1 at hd'
    intro k
    have ord {a b : ℕ → (ℕ → Fin 3) → ℝ} (hab : ∀ t ∈ Finset.Icc 1 (k+1), ∀ j, j (t-1) = i → a t j ≤ b t j) :
        (∑ j : Fin (k+1) → Fin 3, (∏ l, q (j l)) * agg q (fun t => a t (extendPath j)) (extendPath j) (k+1) i) ≤
        ∑ j : Fin (k+1) → Fin 3, (∏ l, q (j l)) * agg q (fun t => b t (extendPath j)) (extendPath j) (k+1) i := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => (hq _).le)
      unfold agg
      apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (mul_nonneg (hq i).le (Nat.cast_nonneg _)))
      apply Finset.sum_le_sum
      intro t ht
      split_ifs with hh
      · simpa using hab t ht _ hh
      · simp
    dsimp only [D,F,Nagg]
    rw [← expected_price_normalized_average q hs i (hq i).ne' (fun t => cutoffDemand P t (fun g => z i g+R r)),
        ← expected_price_normalized_average q hs i (hq i).ne' (fun t => cutoffDemand P t (fun g => z i g+ -R r))]
    constructor
    · apply ord (a:=fun t _ => cutoffDemand P t (fun g => z i g+R r)) (b:=fun t j => sameDaySales S q d P j t)
      intro t ht j hj; simpa only [z,threeCut,S,sub_eq_add_neg] using (sale_bounds S q V p Γ P hP hΓ hrange anti hq hs i d (R r) hd hd' hc t (Finset.mem_Icc.mp ht).1 j hj).1
    · apply ord (b:=fun t _ => cutoffDemand P t (fun g => z i g+ -R r)) (a:=fun t j => sameDaySales S q d P j t)
      intro t ht j hj; simpa only [z,threeCut,S,sub_eq_add_neg] using (sale_bounds S q V p Γ P hP hΓ hrange anti hq hs i d (R r) hd hd' hc t (Finset.mem_Icc.mp ht).1 j hj).2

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

private noncomputable def coeff (q : Fin 3 → ℝ) (e : ℝ) : Fin 3 → ℝ :=
  ![-(q 2/q 1)/e,(1+2*(q 2/q 1))/e,-(1+q 2/q 1)/e]

private theorem mix (q : Fin 3 → ℝ) (e : ℝ) (x : Fin 3 → ℝ) :
    threeCombo q e (x 0) (x 1) (x 2) = ∑ i, coeff q e i*x i := by
  simp [threeCombo,coeff,Fin.sum_univ_three,div_eq_mul_inv];ring

private theorem sw_linear {K : ℕ} (q : Fin (K+1) → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1)
    (d : ℝ) (hd : 0<d) (hd' : d<1) (w : Fin 3 → ℝ)
    (f : Fin 3 → ℕ → (ℕ → Fin (K+1)) → ℝ) (M : Fin 3 → ℝ) (hb : ∀ i T j, |f i T j| ≤ M i) :
    swExp q d (fun T j => ∑ i, w i*f i T j) = ∑ i, w i*swExp q d (f i) := by
  let X i (k : ℕ) := d*(1-d)^k* ∑ j : Fin (k+1) → Fin (K+1), (∏ t, q (j t)) * f i (k+1) (extendPath j)
  have sm (i : Fin 3) : Summable (X i) := bounded_series q hq hs d hd hd' (f i) (hb i)
  have eq : swExp q d (fun T j => ∑ i, w i*f i T j) = ∑' k, ∑ i, w i*X i k := by
    unfold swExp
    apply tsum_congr; intro k
    simp only [X,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _;ring
  rw [eq, Summable.tsum_finsetSum (fun i _ => (sm i).mul_left (w i))]
  simp only [tsum_mul_left];rfl

private theorem mix_limit (q : Fin 3 → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1)
    (e : ℝ) (f : Fin 3 → ℝ → ℕ → (ℕ → Fin 3) → ℝ) (M L : Fin 3 → ℝ)
    (hb : ∀ i d T j, |f i d T j| ≤ M i)
    (hl : ∀ i, Tendsto (fun d => swExp q d (f i d)) (𝓝[>] 0) (𝓝 (L i))) :
    (∀ᶠ d : ℝ in 𝓝[>] 0, SwIntegrable q d (fun T j => threeCombo q e (f 0 d T j) (f 1 d T j) (f 2 d T j))) ∧
    Tendsto (fun d => swExp q d (fun T j => threeCombo q e (f 0 d T j) (f 1 d T j) (f 2 d T j)))
      (𝓝[>] 0) (𝓝 (threeCombo q e (L 0) (L 1) (L 2))) := by
  let w := coeff q e
  have near : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1 :=
    (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  have eq (d T j) := mix q e (fun i => f i d T j)
  constructor
  · filter_upwards [near] with d hd
    apply bounded_series q hq hs d hd.1 hd.2 (fun T j => abs (threeCombo q e (f 0 d T j) (f 1 d T j) (f 2 d T j))) (M:= ∑ i, |w i| * M i)
    intro T j
    rw [abs_abs,eq]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul];gcongr;exact hb ..)
  · rw [mix q e L]
    apply (tendsto_finsetSum _ (fun i _ => (hl i).const_mul (w i))).congr'
    filter_upwards [near] with d hd
    simpa only [eq] using (sw_linear q hq hs d hd.1 hd.2 w (fun i => f i d) M (fun i => hb i d)).symm


theorem solution (V Γ d0 ρ ϵ0 H pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) :
    AsympUnbiased q (InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar) (estSameDay3 pstar q)
      (fun P => demandGradient P pstar) := by
  obtain ⟨C,r,hC,hr,bench⟩ := three_price_average_cutoff_bias V Γ d0 ρ ϵ0 H pstar q hq hqsum hp
  intro η hη
  refine ⟨min r (η/C),lt_min hr (div_pos hη hC),?_⟩
  intro e he her P hc
  obtain ⟨hS,profile,bias⟩ := bench P hc e he (her.trans_le (min_le_left ..))
  have lim := arrival_limit pstar e V Γ q hq hqsum P hc.1 hc.2.1 he hS profile
  let L := fun i => avgCutoffDemand P (threeCut pstar e q i)
  have mix := mix_limit q hq hqsum e (fun i d T j => Nagg (threeS pstar e) q d P T j i) (fun i => 1/q i) L
    (fun i d => Nbound _ q d V P hc.1 i (hq i)) lim
  exact ⟨mix.1,_,mix.2,bias.trans_lt (by have := (lt_div_iff₀ hC).mp (her.trans_le (min_le_right ..));linarith)⟩
