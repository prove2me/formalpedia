-- Prove2me | solution 1 for SwitchbackFLD.appendix_E
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:50:15.904382+00:00
-- url     : https://prove2.me/submissions/bf45de23-e345-49cf-835c-081a8e72f95b

import Theorems.hex_ad.hex_8d.Thm_SwitchbackFLD_three_price_average_cutoff_bias
import Theorems.hex_cc.hex_08.Thm_SwitchbackFLD_three_price_reconstruction_limit
import Theorems.hex_0d.hex_d9.Thm_SwitchbackFLD_eq_24_25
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
    (hb : ∀ i d, 0<d → d<1 → ∀ T j, |f i d T j| ≤ M i)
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
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul];gcongr;exact hb _ _ hd.1 hd.2 ..)
  · rw [mix q e L]
    apply (tendsto_finsetSum _ (fun i _ => (hl i).const_mul (w i))).congr'
    filter_upwards [near] with d hd
    simpa only [eq] using (sw_linear q hq hs d hd.1 hd.2 w (fun i => f i d) M (fun i => hb i d hd.1 hd.2)).symm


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

private theorem geom_mass (d : ℝ) (hd : 0 < d) (hd' : d < 1) :
    HasSum (fun k : ℕ => d * (1-d)^k) 1 := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hd'.le) (sub_lt_self 1 hd)).mul_left d
  simpa [sub_sub_cancel, hd.ne'] using h


private theorem sw_abs (q : Fin 3 → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1) (d : ℝ) (hd : 0<d) (hd' : d<1)
    (f : ℕ → (ℕ → Fin 3) → ℝ) (M : ℝ) (hf : ∀ T j,|f T j|≤M) : |swExp q d f| ≤ M := by
  let A (k : ℕ) := ∑ j : Fin (k+1) → Fin 3, (∏ t,q (j t))*f (k+1) (extendPath j)
  have hb (k) : |A k| ≤ M := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j : Fin (k+1) → Fin 3, (∏ t,q (j t))*M := Finset.sum_le_sum fun j _ => by
        rw [abs_mul,abs_of_nonneg (Finset.prod_nonneg fun t _ => (hq _).le)]
        exact mul_le_mul_of_nonneg_left (hf ..) (Finset.prod_nonneg fun t _ => (hq _).le)
      _ = _ := by rw [← Finset.sum_mul,weights hs,one_mul]
  have sm := geom_mass d hd hd'
  have S := bounded_series q hq hs d hd hd' f hf
  apply abs_le.mpr
  have comp (k : ℕ) := mul_le_mul_of_nonneg_left (abs_le.mp (hb k)).1 (show 0≤d*(1-d)^k by positivity)
  have comp' (k : ℕ) := mul_le_mul_of_nonneg_left (abs_le.mp (hb k)).2 (show 0≤d*(1-d)^k by positivity)
  have lo := (sm.summable.mul_right (-M)).tsum_le_tsum comp S
  have hi := S.tsum_le_tsum comp' (sm.summable.mul_right M)
  rw [(sm.mul_right (-M)).tsum_eq,one_mul] at lo
  rw [(sm.mul_right M).tsum_eq,one_mul] at hi
  exact ⟨lo,hi⟩

theorem solution (V Γ d0 ρ ϵ0 H pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) :
    ∃ Kc ϵbar : ℝ, 0 < Kc ∧ 0 < ϵbar ∧
      ∀ (Z : Type) [MeasurableSpace Z] (μZ : Measure Z) [IsProbabilityMeasure μZ]
        (Pz : Z → Population),
        (∀ᵐ ζ ∂μZ, InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar (Pz ζ)) →
        ∀ est : Population → ℝ → ℝ → ℕ → (ℕ → Fin 3) → ℝ,
          (est = estSameDay3 pstar q ∨ est = estTotal3 pstar q) →
          (∀ᵐ ζ ∂μZ, ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵbar →
            (∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable q δ (est (Pz ζ) ϵ δ)) ∧
            ∃ L : ℝ, Tendsto (fun δ => swExp q δ (est (Pz ζ) ϵ δ)) (𝓝[>] 0) (𝓝 L) ∧
              |L - demandGradient (Pz ζ) pstar| ≤ Kc * ϵ) ∧
          ((∀ ϵ δ : ℝ, AEMeasurable (fun ζ => swExp q δ (est (Pz ζ) ϵ δ)) μZ) →
            AEMeasurable (fun ζ => demandGradient (Pz ζ) pstar) μZ →
            ∃ lim1 : ℝ → ℝ,
              (∀ᶠ ϵ in 𝓝[>] (0 : ℝ),
                Tendsto (fun δ => ∫ ζ, swExp q δ (est (Pz ζ) ϵ δ) ∂μZ) (𝓝[>] 0)
                  (𝓝 (lim1 ϵ))) ∧
              Tendsto lim1 (𝓝[>] 0) (𝓝 (∫ ζ, demandGradient (Pz ζ) pstar ∂μZ))) := by
  obtain ⟨C,r,hC,hr,bench⟩ := three_price_average_cutoff_bias V Γ d0 ρ ϵ0 H pstar q hq hqsum hp
  refine ⟨C,r,hC,hr,?_⟩
  intro Z _ μ _ Pz hP est hest
  let grad (ζ : Z) := demandGradient (Pz ζ) pstar
  let mean (e d : ℝ) (ζ : Z) := swExp q d (est (Pz ζ) e d)
  let L (e : ℝ) (ζ : Z) := limUnder (𝓝[>] 0) (fun d => mean e d ζ)
  have point (ζ) (hc : InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar (Pz ζ)) (e) (he : 0<e) (her : e<r) :
      (∀ᶠ d in 𝓝[>] (0:ℝ), SwIntegrable q d (est (Pz ζ) e d)) ∧
        Tendsto (fun d => mean e d ζ) (𝓝[>] 0) (𝓝 (L e ζ)) ∧ |L e ζ-grad ζ| ≤ C*e := by
    obtain ⟨hS,prof,err⟩ := bench (Pz ζ) hc e he her
    let D (i) := avgCutoffDemand (Pz ζ) (threeCut pstar e q i)
    let lim := threeCombo q e (D 0) (D 1) (D 2)
    suffices h : (∀ᶠ d in 𝓝[>] (0:ℝ), SwIntegrable q d (est (Pz ζ) e d)) ∧
        Tendsto (fun d => mean e d ζ) (𝓝[>] 0) (𝓝 lim) by
      rw [show L e ζ = lim from h.2.limUnder_eq]
      exact ⟨h.1,h.2,err⟩
    rcases hest with rfl|rfl
    · exact mix_limit q hq hqsum e (fun i d T j => Nagg (threeS pstar e) q d (Pz ζ) T j i) (fun i => 1/q i) D
        (fun i d _ _ => Nbound _ q d V _ hc.1 i (hq i)) (arrival_limit pstar e V Γ q hq hqsum _ hc.1 hc.2.1 he hS prof)
    · have hh := three_price_reconstruction_limit pstar e V Γ q hq hqsum _ hc.1 hc.2.1 he hS
          (fun d hd hd' => hc.2.2.2.2.2 e d he hS hd hd') prof
      choose M hm using fun i => (hh i).1
      exact mix_limit q hq hqsum e (fun i d T j => Nhat pstar q (Pz ζ) e d T j i) M D hm (fun i => (hh i).2)
  constructor
  · exact hP.mono fun ζ hc e he her => ⟨(point ζ hc e he her).1,_,(point ζ hc e he her).2⟩
  intro hm hg
  refine ⟨fun e => ∫ ζ,L e ζ ∂μ, ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with e he her
    change 0<e at he;change e<r at her
    have lim := hP.mono fun ζ hc => (point ζ hc e he her).2.1
    let M0 := ∑ i : Fin 3, |coeff q e i| * (1/q i)
    let M1 := |q 2*(1+q 2/q 1)/e| * (2*(1/q 1)+1/q 0+1/q 2)
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => max M0 M1)
      (.of_forall fun d => (hm e d).aestronglyMeasurable) _ (integrable_const _) lim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with d hd hd'
    change 0<d at hd;change d<1 at hd'
    filter_upwards [hP] with ζ hc
    apply sw_abs q hq hqsum d hd hd' _ _
    intro T j
    rcases hest with rfl|rfl
    · apply le_trans _ (le_max_left ..)
      rw [estSameDay3,mix q e (fun i => Nagg (threeS pstar e) q d (Pz ζ) T j i)]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      exact Finset.sum_le_sum fun i _ => by rw [abs_mul];gcongr;exact Nbound _ q d V _ hc.1 _ (hq i) T j
    · apply le_trans _ (le_max_right ..)
      let c := fun i => Cagg (threeS pstar e) q d (Pz ζ) T j i
      have bound i : |c i| ≤ 1/q i := Cbound _ q d V _ hc.1 (hc.2.2.2.2.2 e d he (bench _ hc e he her).1 hd hd') i (hq i) T j
      rw [(eq_24_25 pstar q hq hqsum (Pz ζ) e d T j).2]
      change |q 2*(1+q 2/q 1)*(2*c 1-c 0-c 2)/e| ≤ M1
      rw [show q 2*(1+q 2/q 1)*(2*c 1-c 0-c 2)/e = (q 2*(1+q 2/q 1)/e)*(2*c 1-c 0-c 2) by ring,abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hh := (abs_sub (2*c 1-c 0) (c 2)).trans (add_le_add (abs_sub (2*c 1) (c 0)) (le_refl |c 2|))
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
      linarith [bound 0,bound 1,bound 2]
  · have near : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e ∧ e<r :=
      (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr))
    have gradInt : Integrable grad μ := (integrable_const d0).mono' hg.aestronglyMeasurable (hP.mono fun ζ hc => hc.2.2.2.1.1.le)
    rw [Metric.tendsto_nhds]
    intro a ha
    have small : ∀ᶠ e : ℝ in 𝓝[>] 0, C*e<a := by
      apply (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto).eventually_lt_const
      simpa using ha
    filter_upwards [near,small] with e he hsmall
    have hh := hP.mono fun ζ hc => (point ζ hc e he.1 he.2).2.2
    have meas := aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) (fun d => (hm e d).aestronglyMeasurable)
      (hP.mono fun ζ hc => (point ζ hc e he.1 he.2).2.1)
    have intL : Integrable (L e) μ := (integrable_const (C*e+d0)).mono' meas (hP.mono fun ζ hc => by
      have hd : |grad ζ| ≤ d0 := hc.2.2.2.1.1.le
      have hn := abs_sub_le (L e ζ) (grad ζ) 0
      simp only [sub_zero] at hn
      exact hn.trans (add_le_add ((point ζ hc e he.1 he.2).2.2) hd))
    rw [Real.dist_eq,← integral_sub intL gradInt]
    have hb := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun ζ => L e ζ-grad ζ) hh
    simpa using (show ‖∫ ζ,L e ζ-grad ζ ∂μ‖ < a from hb.trans_lt (by simpa using hsmall))
