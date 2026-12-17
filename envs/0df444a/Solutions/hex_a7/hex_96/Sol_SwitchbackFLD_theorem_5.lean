-- Prove2me | solution 1 for SwitchbackFLD.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:45:31.693893+00:00
-- url     : https://prove2.me/submissions/a915d9b5-3898-49bf-9278-4edcfbb3c8b7

import Theorems.hex_ad.hex_8d.Thm_SwitchbackFLD_three_price_average_cutoff_bias
import Theorems.hex_cc.hex_08.Thm_SwitchbackFLD_three_price_reconstruction_limit
open SwitchbackFLD MeasureTheory Filter Topology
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

theorem solution (V Γ d0 ρ ϵ0 H pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) :
    AsympUnbiased q (InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar) (estTotal3 pstar q)
      (fun P => demandGradient P pstar) := by
  obtain ⟨C,r,hC,hr,bench⟩ := three_price_average_cutoff_bias V Γ d0 ρ ϵ0 H pstar q hq hqsum hp
  intro η hη
  refine ⟨min r (η/C),lt_min hr (div_pos hη hC),?_⟩
  intro e he her P hc
  obtain ⟨hS,profile,bias⟩ := bench P hc e he (her.trans_le (min_le_left ..))
  have lim := three_price_reconstruction_limit pstar e V Γ q hq hqsum P hc.1 hc.2.1 he hS
    (fun d hd hd' => hc.2.2.2.2.2 e d he hS hd hd') profile
  choose M hM using fun i => (lim i).1
  let L := fun i => avgCutoffDemand P (threeCut pstar e q i)
  have mix := mix_limit q hq hqsum e (fun i d T j => Nhat pstar q P e d T j i) M L hM (fun i => (lim i).2)
  exact ⟨mix.1,_,mix.2,bias.trans_lt (by have := (lt_div_iff₀ hC).mp (her.trans_le (min_le_right ..));linarith)⟩
