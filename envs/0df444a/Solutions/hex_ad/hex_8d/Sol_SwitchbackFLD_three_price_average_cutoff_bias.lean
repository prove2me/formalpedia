-- Prove2me | solution 1 for SwitchbackFLD.three_price_average_cutoff_bias
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:44:14.672305+00:00
-- url     : https://prove2.me/submissions/3e9a3cea-fbf8-4e8d-9d8c-9314156ede61

import Theorems.hex_cb.hex_50.Thm_SwitchbackFLD_conditional_average_cutoff_profile
import Theorems.hex_5d.hex_5a.Thm_SwitchbackFLD_three_threshold_taylor_bound
open SwitchbackFLD MeasureTheory Filter Topology Set

private theorem combo_integral (ν : Measure ℝ) (q : Fin 3 → ℝ) (e : ℝ) (f : Fin 3 → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) ν) :
    threeCombo q e (∫ g, f 0 g ∂ν) (∫ g, f 1 g ∂ν) (∫ g, f 2 g ∂ν) =
      ∫ g, threeCombo q e (f 0 g) (f 1 g) (f 2 g) ∂ν := by
  unfold threeCombo
  let u := fun g => f 1 g-f 2 g
  let v := fun g => f 0 g-f 1 g
  let y := fun g => v g - u g
  let k := q 2 / q 1
  have hu : Integrable u ν := (hf 1).sub (hf 2)
  have hv : Integrable v ν := (hf 0).sub (hf 1)
  have hy : Integrable y ν := hv.sub hu
  have E : (∫ g, u g-k*y g ∂ν) = (∫ g,u g ∂ν)-k*(∫ g, y g ∂ν) :=
    (integral_sub (f:=u) (g:=fun x => k*y x) hu (hy.const_mul k)).trans (by rw [integral_const_mul])
  change _ = ∫ g, 1/e*(u g-k*y g) ∂ν
  rw [integral_const_mul,E,show (∫ g,y g ∂ν) = _ from integral_sub (f:=v) (g:=u) hv hu,
    show (∫ g,u g ∂ν) = _ from integral_sub (hf 1) (hf 2),show (∫ g,v g ∂ν) = _ from integral_sub (hf 0) (hf 1)]

theorem solution (V Γ d0 ρ r H p : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0<q i)
    (hs : ∑ i,q i=1) (hp : 0<p) :
    ∃ C rad : ℝ, 0<C ∧ 0<rad ∧ ∀ (P : Population), InClass (threeS p) q V Γ d0 ρ r H p P →
      ∀ e : ℝ, 0<e → e<rad →
      (∀ i, 0≤threeS p e i) ∧
      (∀ i : Fin 3, let z := threeCut p e q i
        (∀ᶠ x : ℝ in 𝓝 0, Tendsto (cesaro (fun t => cutoffDemand P t (fun g => z g+x)))
          atTop (𝓝 (avgCutoffDemand P (fun g => z g+x)))) ∧
        Tendsto (fun x => avgCutoffDemand P (fun g => z g+x)) (𝓝 0) (𝓝 (avgCutoffDemand P z))) ∧
      |threeCombo q e (avgCutoffDemand P (threeCut p e q 0)) (avgCutoffDemand P (threeCut p e q 1))
        (avgCutoffDemand P (threeCut p e q 2)) - demandGradient P p| ≤ C*e := by
  by_cases hex : ∃ P, InClass (threeS p) q V Γ d0 ρ r H p P
  swap
  · exact ⟨1,1,zero_lt_one,zero_lt_one,fun P h => (hex ⟨P,h⟩).elim⟩
  obtain ⟨P₀,h₀⟩ := hex
  have hΓ := h₀.2.1.1
  have hρ := h₀.2.2.2.2.1.2.2.1
  have hr := h₀.2.2.2.2.1.2.2.2.1
  have hH := h₀.2.2.2.2.1.1
  let u := max 0 Γ/(1-Γ)
  let B := 2+2*u
  have hu : 0≤u := div_nonneg (le_max_left ..) (sub_pos.mpr hΓ).le
  have hB : 0<B := by dsimp [B];linarith
  let k := 2+4*(q 2/q 1)
  have hq1 := hq 1
  have hq2 := hq 2
  have hk : 0<k := by dsimp [k];positivity
  let C := 2*k*(H*ρ)*B^2 + k*ρ*B^2
  let m := min p r / 2
  have hm : 0 < m := div_pos (lt_min hp hr) (by norm_num)
  refine ⟨C,m/B,by dsimp [C];positivity, div_pos hm hB,?_⟩
  intro P hc e he her
  have heB : B*e < m := by have := (lt_div_iff₀ hB).mp her;linarith
  have mr : 2*m≤r := by dsimp [m]; linarith [min_le_right p r]
  have mp : 2*m≤p := by dsimp [m]; linarith [min_le_left p r]
  let a (g : ℝ) := g/(1-g)
  let z (v : ℝ) : Fin 3 → ℝ := ![p+(v*(q 1+2*q 2))*e,p+(v*q 2-1)*e,p-2*e]
  have aB {g} (hg : g ∈ Icc 0 Γ) : 0≤a g ∧ a g≤u :=
    ⟨div_nonneg hg.1 (sub_pos.mpr (hg.2.trans_lt hΓ)).le,
      div_le_div₀ (le_max_left ..) (hg.2.trans (le_max_right ..)) (sub_pos.mpr hΓ) (by linarith [hg.2])⟩
  have qs : q 0+q 1+q 2=1 := by simpa [Fin.sum_univ_three,add_assoc] using hs
  have bd {v : ℝ} (hv : 0≤v ∧ v≤u) : |v*(q 1+2*q 2)| ≤ B ∧ |v*q 2-1| ≤ B ∧ 2≤B := by
    have s : q 1+2*q 2 ≤ 2 := by linarith [hq 0,hq 1]
    have s' : q 2 ≤ 1 := by linarith [hq 0,hq 1]
    dsimp [B];rw [abs_of_nonneg (mul_nonneg hv.1 (by positivity))]
    refine ⟨?_,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;> nlinarith [hv.1,hv.2,mul_le_mul_of_nonneg_left s hv.1,
      mul_le_mul_of_nonneg_left s' hv.1,mul_nonneg hv.1 hq2.le]
  have room (v x : ℝ) (hv : 0≤v ∧ v≤u) (hx : |x| < m) (i : Fin 3) :
      0 ≤ z v i+x ∧ z v i+x ∈ Ioo (p-r) (p+r) := by
    have b := bd hv
    have gap : |z v i-p|≤B*e := by
      fin_cases i
      · simpa [z,abs_mul,abs_of_pos he] using mul_le_mul_of_nonneg_right b.1 he.le
      · simpa [z,abs_mul,abs_of_pos he] using mul_le_mul_of_nonneg_right b.2.1 he.le
      · have eq : z v 2 - p = -(2*e) := by dsimp [z];ring
        change |z v 2-p| ≤ _
        rw [eq,abs_neg,abs_of_nonneg (by positivity)];gcongr;exact b.2.2
    obtain ⟨l,h⟩ := abs_le.mp gap
    obtain ⟨l',h'⟩ := abs_lt.mp hx
    exact ⟨by linarith, by linarith,by linarith⟩
  have eq (i : Fin 3) (g : ℝ) : threeCut p e q i g = z (a g) i := by
    fin_cases i <;> simp [threeCut,a,z,threeS,optionValue,Fin.sum_univ_three,he.le,show 0≤2*e by positivity,
      show p-e-(p-2*e)=e by ring,show p-2*e-(p-e) = -e by ring] <;> ring
  obtain ⟨ν,F,hprob,reg,prof⟩ := conditional_average_cutoff_profile V Γ d0 ρ r H p P hc.1 hc.2.1 hc.2.2.2.2.1
  letI := hprob
  have near : ∀ᶠ x : ℝ in 𝓝 0, |x| < m := by filter_upwards [Metric.ball_mem_nhds (0:ℝ) hm] with x hx using (by simpa [Metric.mem_ball,Real.dist_eq] using hx)
  have Z (i : Fin 3) (x : ℝ) (hx : |x| < m) := prof (fun g => threeCut p e q i g+x)
    (by unfold threeCut optionValue; fun_prop) (fun g hg => eq i g ▸ room (a g) x (aB hg) hx i)
  have eqL i x (hx : |x| < m) : avgCutoffDemand P (fun g => threeCut p e q i g+x) = _ := (Z i x hx).2.limUnder_eq
  have hzero : |(0:ℝ)| < m := by simpa using hm
  have eq0 i : avgCutoffDemand P (threeCut p e q i) = ∫ g, F g (z (a g) i) ∂ν := by
    rw [show threeCut p e q i = (fun g => z (a g) i) from funext (eq i)]
    simpa only [add_zero,eq] using eqL i 0 hzero
  have room0 i := room 0 0 ⟨le_rfl,hu⟩ hzero i
  have static (i : Fin 3) : avgDemand P (z 0 i) = ∫ g, F g (z 0 i) ∂ν := by
    exact (prof (fun _ => z 0 i) measurable_const (fun _ _ => by simpa using room0 i)).2.limUnder_eq
  have int1 (i : Fin 3) : Integrable (fun g => F g (z (a g) i)) ν :=
    (integrable_const H).mono' (by simpa only [add_zero,eq] using (Z i 0 hzero).1) (reg.mono fun g hg => hg.2.2.2.1 _)
  have int0 (i : Fin 3) : Integrable (fun g => F g (z 0 i)) ν :=
    (integrable_const H).mono' (prof _ measurable_const (fun _ _ => by simpa using room0 i)).1 (reg.mono fun g hg => hg.2.2.2.1 _)
  have bound (f : ℝ → ℝ) (v R : ℝ) (hv : 0≤v ∧ v≤u) (hR : 0≤R) (hf : Differentiable ℝ f)
      (hf' : Differentiable ℝ (deriv f)) (hb : ∀ x ∈ Ioo (p-r) (p+r), |deriv (deriv f) x| ≤ R) :
      |threeCombo q e (f (z v 0)) (f (z v 1)) (f (z v 2))-deriv f p| ≤ k*R*B^2*e :=
    three_threshold_taylor_bound q hq p e v B r R he hB.le hR (by linarith) f hf.differentiableOn hf'.differentiableOn hb (bd hv)
  refine ⟨?_,?_,?_⟩
  · intro i;fin_cases i <;> simp [threeS] <;> linarith [(bd ⟨le_rfl,hu⟩).2.2,mul_le_mul_of_nonneg_right (bd ⟨le_rfl,hu⟩).2.2 he.le]
  · intro i
    constructor
    · filter_upwards [near] with x hx;rw [eqL _ _ hx];exact (Z i x hx).2
    · rw [eq0]
      apply (tendsto_integral_filter_of_dominated_convergence (fun _ => H) (near.mono (fun x hx => (Z i x hx).1))
        (.of_forall fun x => reg.mono fun g hg => hg.2.2.2.1 _) (integrable_const H) ?_).congr'
      · exact near.mono fun x hx => (eqL i x hx).symm
      · filter_upwards [reg] with g hg
        rw [← eq]
        exact (hg.2.1 _).continuousAt.tendsto.comp (by simpa using (tendsto_const_nhds (x:=threeCut p e q i g)).add (tendsto_id (x:=𝓝 (0:ℝ))))
  · let L (g v : ℝ) := threeCombo q e (F g (z v 0)) (F g (z v 1)) (F g (z v 2))
    have cmp : ∀ᵐ g ∂ν, |L g (a g)-L g 0| ≤ 2*k*(H*ρ)*B^2*e := reg.mono fun g hg => by
      have ht (v) (hv : 0≤v ∧ v≤u) := bound (F g) v (H*ρ) hv (by positivity) hg.2.1 hg.2.2.1 hg.2.2.2.2
      exact (abs_sub_le (L g (a g)) (deriv (F g) p) (L g 0)).trans (by
        rw [abs_sub_comm (deriv (F g) p)];linarith [ht (a g) (aB hg.1),ht 0 ⟨le_rfl,hu⟩])
    have ints (v : ℝ → ℝ) (hi : ∀ i, Integrable (fun g => F g (z (v g) i)) ν) : Integrable (fun g => L g (v g)) ν :=
      (((hi 1).sub (hi 2)).sub ((((hi 0).sub (hi 1)).sub ((hi 1).sub (hi 2))).const_mul _)).const_mul _
    have integ := norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun g => L g (a g)-L g 0) cmp
    rw [Real.norm_eq_abs,integral_sub (ints a int1) (ints (fun _ => 0) int0)] at integ
    have hstat := bound (avgDemand P) 0 ρ ⟨le_rfl,hu⟩ hρ.le hc.2.2.1.2.1 hc.2.2.1.2.2
      (fun x hx => (hc.2.2.2.1.2 _ (abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).le)
    simp only [static] at hstat
    rw [combo_integral ν q e _ int0] at hstat
    simp only [eq0]
    rw [combo_integral ν q e _ int1]
    apply (abs_sub_le _ (∫ g,L g 0 ∂ν) _).trans
    change _ + _ ≤ C*e
    simp at integ
    exact (add_le_add integ hstat).trans_eq (by dsimp [C];ring)
