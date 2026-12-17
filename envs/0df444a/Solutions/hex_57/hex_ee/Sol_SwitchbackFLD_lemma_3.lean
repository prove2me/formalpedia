-- Prove2me | solution 1 for SwitchbackFLD.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:33:34.454486+00:00
-- url     : https://prove2.me/submissions/ed7eeb4c-11f7-48da-820e-7bcce1f56bbf

import Theorems.hex_f7.hex_b2.Thm_SwitchbackFLD_same_day_fixed_price_mean
import Theorems.hex_5d.hex_5a.Thm_SwitchbackFLD_three_threshold_taylor_bound
open SwitchbackFLD Filter Topology MeasureTheory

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
    AsympUnbiased q
        (fun P => InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar P ∧ ∃ γ : ℝ, ∀ ω, P.pat ω = γ)
        (estSameDay3 pstar q) (fun P => demandGradient P pstar) ∧
      ∃ Cb ϵbar0 : ℝ, 0 < Cb ∧ 0 < ϵbar0 ∧
        ∀ P : Population, (InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar P ∧
            ∃ γ : ℝ, ∀ ω, P.pat ω = γ) →
          ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵbar0 →
            (∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable q δ (estSameDay3 pstar q P ϵ δ)) ∧
            ∃ L : ℝ, Tendsto (fun δ => swExp q δ (estSameDay3 pstar q P ϵ δ)) (𝓝[>] 0) (𝓝 L) ∧
              |L - demandGradient P pstar| ≤ Cb * ϵ := by
  let cls := fun P => InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar P ∧ ∃ γ : ℝ, ∀ ω, P.pat ω = γ
  by_cases hex : ∃ P, cls P
  · obtain ⟨P₀,h₀,_⟩ := hex
    have hρ := h₀.2.2.2.2.1.2.2.1
    have hr := h₀.2.2.2.2.1.2.2.2.1
    let amax := max 0 Γ/(1-Γ)
    let B := 2+2*amax
    have ham : 0 ≤ amax := div_nonneg (le_max_left ..) (sub_pos.mpr h₀.2.1.1).le
    have hB : 0<B := by dsimp [B];linarith
    let C := (2+4*(q 2/q 1))*ρ*B^2
    have q1 := hq 1
    have q2 := hq 2
    have hC : 0<C := by dsimp [C];positivity
    let r := min (pstar/2) (ϵ0/B)
    have hrad : 0<r := lt_min (by positivity) (div_pos hr hB)
    have fixed (P) (h : cls P) (e : ℝ) (he : 0<e) (her : e<r) :
        (∀ᶠ d in 𝓝[>] (0:ℝ), SwIntegrable q d (estSameDay3 pstar q P e d)) ∧
        ∃ L : ℝ, Tendsto (fun d => swExp q d (estSameDay3 pstar q P e d)) (𝓝[>] 0) (𝓝 L) ∧
          |L-demandGradient P pstar| ≤ C*e := by
      obtain ⟨hc,γ,hγ⟩ := h
      have hP := hc.1
      have hΓ := hc.2.1
      have hD := hc.2.2.1
      have h3 := hc.2.2.2.1
      have nonempty : Nonempty P.Ω := by
        by_contra! hn
        have := hP.2.2.2.2.2.1 1 le_rfl
        have emp : {ω | P.arr ω = 1} = ∅ := Set.eq_empty_of_isEmpty _
        simp [emp] at this
      obtain ⟨ω⟩ := nonempty
      have hg0 : 0 ≤ γ := hγ ω ▸ (hP.2.2.2.2.2.2.2 ω).1
      have hg : γ < Γ := hγ ω ▸ hΓ.2 ω
      let a := γ/(1-γ)
      have ha : 0 ≤ a := div_nonneg hg0 (sub_pos.mpr (hg.trans hΓ.1)).le
      have ha' : a ≤ amax := by
        exact div_le_div₀ (le_max_left ..) (hg.le.trans (le_max_right ..)) (sub_pos.mpr hΓ.1) (by linarith)
      let S := threeS pstar e
      have he' := her.trans_le (min_le_left .. : r ≤ pstar/2)
      have hS (i) : 0 ≤ S i ∧ S i ≤ pstar := by fin_cases i <;> constructor <;> simp [S,threeS] <;> linarith
      have anti : StrictAnti S := by
        intro x y h; fin_cases x <;> fin_cases y <;> simp_all [S,threeS,Fin.lt_def] <;> linarith
      let z := fun i => S i + optionValue S q γ (S i)
      have hm := mix_limit q hq hqsum e (fun i d T j => Nagg S q d P T j i) (fun i => 1/q i)
        (fun i => avgDemand P (z i)) (fun i d T j => Nbound S q d V P hP i (hq i) T j)
        (same_day_fixed_price_mean S q V pstar Γ γ P hP hΓ hγ hD hS anti hq hqsum)
      refine ⟨hm.1,_,hm.2,?_⟩
      have qsum : q 0+q 1+q 2=1 := by simpa [Fin.sum_univ_three,add_assoc] using hqsum
      have bounds : |a*(q 1+2*q 2)| ≤ B ∧ |a*q 2-1| ≤ B ∧ 2 ≤ B := by
        have s : q 1+2*q 2 ≤ 2 := by linarith [hq 0,hq 1]
        have s' : q 2 ≤ 1 := by linarith [hq 0,hq 1]
        dsimp [B]
        rw [abs_of_nonneg (mul_nonneg ha (by positivity))]
        refine ⟨?_,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left s ha,
          mul_le_mul_of_nonneg_left s' ha,mul_nonneg ha (hq 2).le]
      have hh := three_threshold_taylor_bound q hq pstar e a B ϵ0 ρ he hB.le hρ.le
        (by have := (lt_div_iff₀ hB).mp (her.trans_le (min_le_right ..));linarith)
        (avgDemand P) hD.2.1.differentiableOn hD.2.2.differentiableOn
        (fun x hx => (h3.2 _ (abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).le) bounds
      have eq0 : z 0 = pstar+(a*(q 1+2*q 2))*e := by
        simp [z,S,threeS,optionValue,Fin.sum_univ_three,he.le,show 0≤2*e by positivity,a];ring
      have eq1 : z 1 = pstar+(a*q 2-1)*e := by
        simp [z,S,threeS,optionValue,Fin.sum_univ_three,he.le,a,show pstar-e-(pstar-2*e)=e by ring];ring
      have eq2 : z 2 = pstar-2*e := by
        simp [z,S,threeS,optionValue,Fin.sum_univ_three,he.le,show pstar-2*e-(pstar-e) = -e by ring,show 0 ≤ 2*e by positivity]
      simpa only [eq0,eq1,eq2,demandGradient,C] using hh
    refine ⟨?_,C,r,hC,hrad,fixed⟩
    intro η hη
    refine ⟨min r (η/C),lt_min hrad (div_pos hη hC),?_⟩
    intro e he her P hc
    obtain ⟨hI,L,hL,hb⟩ := fixed P hc e he (her.trans_le (min_le_left ..))
    exact ⟨hI,L,hL,hb.trans_lt (by have := (lt_div_iff₀ hC).mp (her.trans_le (min_le_right ..));linarith)⟩
  · push_neg at hex
    exact ⟨fun η _ => ⟨1,zero_lt_one,fun _ _ _ P h => (hex P h).elim⟩,
      1,1,zero_lt_one,zero_lt_one,fun P h => (hex P h).elim⟩
