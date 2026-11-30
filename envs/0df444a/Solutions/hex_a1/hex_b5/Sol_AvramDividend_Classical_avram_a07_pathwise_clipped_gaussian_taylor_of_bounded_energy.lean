-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_pathwise_clipped_gaussian_taylor_of_bounded_energy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:35:13.668395+00:00
-- url     : https://prove2.me/submissions/e481c383-c2cf-4d5f-bcf4-eb570a6edc56

import Theorems.hex_6f.hex_3b.Thm_AvramDividend_Classical_avram_a07_continuous_masked_grid_clipping_error_tendsto_zero
import Theorems.hex_fb.hex_bf.Thm_AvramDividend_Classical_avram_a07_discounted_C2_gaussian_cell_vanishing_modulus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Filter
open scoped NNReal Topology
noncomputable section

open AvramDividend.Classical
/-- A continuous-path masked squared increment differs from its clipped version
only by a vanishing straddling-cell contribution. -/
private theorem a07_square_clip (V : ℝ≥0 → ℝ) (hV : Continuous V)
    (ρ T : ℝ≥0) (hρ : ρ ≤ T) (s : ℕ → ℕ → ℝ≥0) (δ : ℕ → ℝ≥0)
    (hs : ∀ m, Monotone (s m)) (hEnd : ∀ m, s m (m+1)=T)
    (hwidth : ∀ m i, s m (i+1)-s m i ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0)) (G : ℕ → ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hG : ∀ m i, |G m i| ≤ B)
    (hMask : ∀ m i, ρ ≤ s m i → G m i = 0) :
    Tendsto (fun m => (∑ i ∈ Finset.range (m+1),
      G m i*(V (s m (i+1))-V (s m i))^2) -
      (∑ i ∈ Finset.range (m+1),
      G m i*(V (min (s m (i+1)) ρ)-V (min (s m i) ρ))^2))
      atTop (𝓝 0) := by
  classical
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hV.continuousOn : ContinuousOn V (Icc 0 T))
  let M := max K 0
  have hM : 0 ≤ M := le_max_right _ _
  have hv (t : ℝ≥0) (ht : t ≤ T) : |V t| ≤ M :=
    (by simpa [Real.norm_eq_abs] using hK t ⟨by positivity,ht⟩ :
      |V t| ≤ K).trans (le_max_left _ _)
  let W : ℕ → ℕ → ℝ := fun m i => if i ∈ Finset.range (m+1) then
    G m i*((V (s m (i+1))-V (s m i))+
      (V (min (s m (i+1)) ρ)-V (min (s m i) ρ))) else 0
  have hW (m i : ℕ) : |W m i| ≤ B*(4*M) := by
    by_cases hi : i ∈ Finset.range (m+1)
    · have hi' := Finset.mem_range.mp hi
      have ht : s m (i+1) ≤ T := by
        rw [← hEnd m]
        exact hs m (Nat.succ_le_of_lt hi')
      have hprev : s m i ≤ T := (hs m (Nat.le_succ i)).trans ht
      have h₁ := hv _ ht
      have h₂ := hv _ hprev
      have h₃ := hv (min (s m (i+1)) ρ) ((min_le_right _ _).trans hρ)
      have h₄ := hv (min (s m i) ρ) ((min_le_right _ _).trans hρ)
      have h₅ := norm_sub_le (V (s m (i+1))) (V (s m i))
      have h₆ := norm_sub_le (V (min (s m (i+1)) ρ)) (V (min (s m i) ρ))
      have h₇ := norm_add_le (V (s m (i+1))-V (s m i))
        (V (min (s m (i+1)) ρ)-V (min (s m i) ρ))
      simp only [Real.norm_eq_abs] at h₅ h₆ h₇
      have hsum : |(V (s m (i+1))-V (s m i))+
        (V (min (s m (i+1)) ρ)-V (min (s m i) ρ))| ≤ 4*M := by linarith
      simp only [W, if_pos hi, abs_mul]
      exact mul_le_mul (hG m i) hsum (abs_nonneg _) hB
    · simp only [W, if_neg hi, abs_zero]
      positivity
  have hWM (m i : ℕ) (hh : ρ ≤ s m i) : W m i = 0 := by
    simp [W, hMask m i hh]
  have hlim := avram_a07_continuous_masked_grid_clipping_error_tendsto_zero
    V ρ hV.continuousAt s δ hs hwidth hδ W (B*(4*M)) (by positivity) hW hWM
  apply hlim.congr
  intro m
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [W, if_pos hi]
  ring

theorem solution (X Y : ℝ≥0 → ℝ)
    (hX : Continuous X) (ρ T : ℝ≥0) (hρ : ρ ≤ T)
    (v e : ℝ → ℝ) (a b l u c σ : ℝ)
    (hal : a < l) (hub : u < b) (hlu : l ≤ u)
    (hv : ContDiffOn ℝ 2 v (Ioo a b)) (he : ContDiff ℝ 2 e)
    (hY : ∀ t ≤ ρ, Y t ∈ Icc l u)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
  let step : ℕ → ℝ≥0 := fun m => T / ((m+1 : ℕ) : ℝ≥0)
  let s : ℕ → ℕ → ℝ≥0 := fun m i => (i : ℝ≥0)*step m
  let g : ℕ → ℕ → ℝ≥0 := fun m i => min (s m i) ρ
  let R : ℝ≥0 → ℝ := fun t => X t - (t : ℝ)*c
  let Z : ℕ → ℕ → ℝ := fun m i => Y (g m i) + X (g m (i+1)) - X (g m i)
  let A : ℕ → ℕ → ℝ := fun m i => if ρ ≤ s m i then 0 else
    e (s m i : ℝ)*deriv v (Y (s m i))
  let H : ℕ → ℕ → ℝ := fun m i => if ρ ≤ s m i then 0 else
    e (s m i : ℝ)*iteratedDeriv 2 v (Y (s m i))/2
  let S : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    A m i * (R (s m (i+1))-R (s m i))
  let Q : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    H m i * ((R (s m (i+1))-R (s m i))^2 - (step m : ℝ)*σ^2)
  let Drift : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    (e (g m i : ℝ)*(c*deriv v (Y (g m i)) +
      σ^2/2*iteratedDeriv 2 v (Y (g m i))) +
      deriv e (g m i : ℝ)*v (Y (g m i))) *
      ((g m (i+1) : ℝ)-(g m i : ℝ))
  let Driver : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    (e (g m (i+1) : ℝ)*v (Z m i)-e (g m i : ℝ)*v (Y (g m i)))
  (∃ K : ℝ, ∀ᶠ k in atTop,
    (∑ i ∈ Finset.range (n k+1), (X (s (n k) (i+1))-X (s (n k) i))^2) ≤ K) →
    Tendsto (fun k => Driver (n k)-S (n k)-Drift (n k)-Q (n k)) atTop (𝓝 0) := by 
  classical
  intro step s g R Z A H S Q Drift Driver hEnergy
  have hmono (m : ℕ) : Monotone (s m) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  have hnext (m i : ℕ) : s m (i+1) = s m i + step m := by
    dsimp [s]
    push_cast
    ring
  have hEnd (m : ℕ) : s m (m+1)=T := by
    have hn' : (((m+1 : ℕ) : ℝ≥0)) ≠ 0 := by positivity
    dsimp [s, step]
    rw [mul_comm, div_mul_cancel₀ _ hn']
  have hwidth (m i : ℕ) : s m (i+1)-s m i ≤ step m := by
    rw [hnext]
    simp
  have hstepR : Tendsto (fun m => (step m : ℝ)) atTop (𝓝 0) := by
    simpa [step, NNReal.coe_div, NNReal.coe_natCast, Function.comp_def, Nat.cast_add] using
      ((tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp
        (tendsto_add_atTop_nat 1))
  have hstep : Tendsto step atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by simpa using hstepR)
  have hgMono (m : ℕ) : Monotone (g m) :=
    fun i j hij => min_le_min_right _ (hmono m hij)
  have hg0 (m : ℕ) : g m 0 = 0 := by simp [g, s]
  have hg1 (m : ℕ) : g m (m+1)=ρ := by simp [g, hEnd, min_eq_right hρ]
  have hgLe (m i : ℕ) : g m i ≤ ρ := min_le_right _ _
  have hgwidth (m i : ℕ) : (g m (i+1) : ℝ)-(g m i : ℝ) ≤ (step m : ℝ) := by
    by_cases hh : s m i ≤ ρ
    · have hnextle : g m (i+1) ≤ s m i+step m := by
        rw [← hnext]
        exact min_le_left _ _
      have hreal : (g m (i+1) : ℝ) ≤ (s m i : ℝ)+(step m : ℝ) := by
        exact_mod_cast hnextle
      rw [show g m i = s m i from min_eq_left hh]
      linarith
    · have hc : g m i = ρ := min_eq_right (le_of_not_ge hh)
      have hh' : (g m (i+1) : ℝ) ≤ (ρ : ℝ) :=
        NNReal.coe_le_coe.mpr (hgLe m (i+1))
      rw [hc]
      linarith [NNReal.coe_nonneg (step m)]
  have hgtime (m i : ℕ) : g m i ∈ Icc 0 T :=
    ⟨by positivity,(hgLe m i).trans hρ⟩
  have hgtimeR (m i : ℕ) : (g m i : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr ((hgLe m i).trans hρ)⟩
  have hband : Icc l u ⊆ Ioo a b :=
    fun y hy => ⟨hal.trans_le hy.1,hy.2.trans_lt hub⟩
  have hv₁ := hv.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hv₂ : ContinuousOn (iteratedDeriv 2 v) (Ioo a b) := by
    have hWithin : ContinuousOn (iteratedDerivWithin 2 v (Ioo a b)) (Ioo a b) :=
      hv.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn
    apply hWithin.congr
    intro y hy
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  obtain ⟨B₁,hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv₁.mono hband)
  obtain ⟨B₂,hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv₂.mono hband)
  obtain ⟨B₃,hB₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (he.continuous.continuousOn : ContinuousOn e (Icc 0 (T : ℝ)))
  let BA := max B₃ 0 * max B₁ 0
  let BH := max B₃ 0 * max B₂ 0 / 2
  have hBA : 0 ≤ BA := by dsimp [BA]; positivity
  have hBH : 0 ≤ BH := by dsimp [BH]; positivity
  have hA (m i : ℕ) : |A m i| ≤ BA := by
    by_cases h : ρ ≤ s m i
    · simpa [A,h] using hBA
    · have ht := lt_of_not_ge h
      have h₁ : |deriv v (Y (s m i))| ≤ max B₁ 0 :=
        (by simpa [Real.norm_eq_abs] using hB₁ _ (hY _ ht.le) :
          |deriv v (Y (s m i))| ≤ B₁).trans (le_max_left _ _)
      have h₂ : |e (s m i : ℝ)| ≤ max B₃ 0 :=
        (by simpa [Real.norm_eq_abs] using hB₃ _ ⟨NNReal.coe_nonneg _,
          NNReal.coe_le_coe.mpr (ht.le.trans hρ)⟩ :
          |e (s m i : ℝ)| ≤ B₃).trans (le_max_left _ _)
      simp only [A, if_neg h, abs_mul]
      exact mul_le_mul h₂ h₁ (abs_nonneg _) (le_max_right _ _)
  have hH (m i : ℕ) : |H m i| ≤ BH := by
    by_cases h : ρ ≤ s m i
    · simpa [H,h] using hBH
    · have ht := lt_of_not_ge h
      have h₁ : |iteratedDeriv 2 v (Y (s m i))| ≤ max B₂ 0 :=
        (by simpa [Real.norm_eq_abs] using hB₂ _ (hY _ ht.le) :
          |iteratedDeriv 2 v (Y (s m i))| ≤ B₂).trans (le_max_left _ _)
      have h₂ : |e (s m i : ℝ)| ≤ max B₃ 0 :=
        (by simpa [Real.norm_eq_abs] using hB₃ _ ⟨NNReal.coe_nonneg _,
          NNReal.coe_le_coe.mpr (ht.le.trans hρ)⟩ :
          |e (s m i : ℝ)| ≤ B₃).trans (le_max_left _ _)
      simp only [H, if_neg h, abs_div, abs_mul]
      norm_num
      exact div_le_div_of_nonneg_right
        (mul_le_mul h₂ h₁ (abs_nonneg _) (le_max_right _ _)) (by norm_num)
  have hR : Continuous R := hX.sub (continuous_subtype_val.mul continuous_const)
  let Scl : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    A m i * (R (g m (i+1))-R (g m i))
  let Qcl : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    H m i * ((R (g m (i+1))-R (g m i))^2 -
      ((g m (i+1) : ℝ)-(g m i : ℝ))*σ^2)
  have hSdiff : Tendsto (fun m => S m-Scl m) atTop (𝓝 0) :=
    avram_a07_continuous_masked_grid_clipping_error_tendsto_zero
      R ρ hR.continuousAt s step hmono hwidth hstep A BA hBA hA
      (fun m i hh => by simp [A,hh])
  have hQsq := a07_square_clip R hR ρ T hρ s step hmono hEnd hwidth hstep
    H BH hBH hH (fun m i hh => by simp [H,hh])
  have hTime := avram_a07_continuous_masked_grid_clipping_error_tendsto_zero
    (fun t : ℝ≥0 => (t : ℝ)) ρ continuous_subtype_val.continuousAt
    s step hmono hwidth hstep (fun m i => H m i * σ^2) (BH*σ^2)
    (mul_nonneg hBH (sq_nonneg _))
    (fun m i => by rw [abs_mul, abs_of_nonneg (sq_nonneg σ)];
                    exact mul_le_mul_of_nonneg_right (hH m i) (sq_nonneg _))
    (fun m i hh => by simp [H,hh])
  have hQdiff : Tendsto (fun m => Q m-Qcl m) atTop (𝓝 0) := by
    have hh := hQsq.sub hTime
    rw [sub_zero] at hh
    apply hh.congr
    intro m
    dsimp only [Q,Qcl,g,Function.comp_apply]
    have hδ (i : ℕ) : (s m (i+1) : ℝ)-(s m i : ℝ)=(step m : ℝ) := by
      rw [hnext]; push_cast; ring
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hδ i]
    ring
  let G : ℕ → ℕ → ℝ := fun m i => if ρ ≤ s m i then 0 else 1
  let U : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    (X (g m (i+1))-X (g m i))^2
  let F : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    G m i * (X (s m (i+1))-X (s m i))^2
  have hUdiff : Tendsto (fun m => F m-U m) atTop (𝓝 0) := by
    have hh := a07_square_clip X hX ρ T hρ s step hmono hEnd hwidth hstep
      G 1 (by norm_num) (fun m i => by dsimp [G]; split_ifs <;> norm_num)
      (fun m i hi => by simp [G,hi])
    apply hh.congr
    intro m
    dsimp [F,U]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : ρ ≤ s m i
    · have hh' := h.trans (hmono m (Nat.le_succ i))
      simp [G,h,g,min_eq_right h,min_eq_right hh']
    · simp [G,h,g]
  obtain ⟨K,hK⟩ := hEnergy
  have hFle (m : ℕ) : F m ≤ ∑ i ∈ Finset.range (m+1),
      (X (s m (i+1))-X (s m i))^2 := by
    apply Finset.sum_le_sum
    intro i hi
    dsimp [G]
    split_ifs <;> simp [sq_nonneg]
  have hUbound : ∀ᶠ k in atTop, U (n k) ≤ max K 0 + 1 := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 (-1))).eventually_lt
      (hUdiff.comp hn)
      (by norm_num)
    filter_upwards [hK,hh] with k hk hd
    have hf := hFle (n k)
    change -1 < F (n k) - U (n k) at hd
    linarith [le_max_left K 0]
  let L := (a+l)/2
  let V := (u+b)/2
  have hL : a < L ∧ L < l := by dsimp [L]; constructor <;> linarith
  have hV : u < V ∧ V < b := by dsimp [V]; constructor <;> linarith
  have hInner : Icc l u ⊆ Icc L V :=
    fun z hz => ⟨hL.2.le.trans hz.1,hz.2.trans hV.1.le⟩
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous
    (hX.continuousOn : ContinuousOn X (Icc 0 T))
  let Cell : ℕ → ℕ → ℝ := fun m i =>
    e (g m (i+1) : ℝ)*v (Z m i)-e (g m i : ℝ)*v (Y (g m i)) -
    A m i*(R (g m (i+1))-R (g m i)) -
    (e (g m i : ℝ)*(c*deriv v (Y (g m i))+
      σ^2/2*iteratedDeriv 2 v (Y (g m i)))+
      deriv e (g m i : ℝ)*v (Y (g m i))) *
      ((g m (i+1) : ℝ)-(g m i : ℝ)) -
    H m i*((R (g m (i+1))-R (g m i))^2 -
      ((g m (i+1) : ℝ)-(g m i : ℝ))*σ^2)
  have hCellSum (m : ℕ) : Driver m-Scl m-Drift m-Qcl m =
      ∑ i ∈ Finset.range (m+1), Cell m i := by
    simp only [Driver,Scl,Drift,Qcl,Cell,Finset.sum_sub_distrib]
  have htel (m j : ℕ) : (∑ i ∈ Finset.range j,
      ((g m (i+1) : ℝ)-(g m i : ℝ))) = (g m j : ℝ)-(g m 0 : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih]; ring
  have hRem : Tendsto (fun k => Driver (n k)-Scl (n k)-Drift (n k)-Qcl (n k))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε / (2*((T : ℝ)+max K 0+2))
    have hDen : 0 < 2*((T : ℝ)+max K 0+2) := by positivity
    have hη : 0 < η := div_pos hε hDen
    obtain ⟨d,hd,hMod⟩ := avram_a07_discounted_C2_gaussian_cell_vanishing_modulus
      v e a b L V (T : ℝ) c σ hL.1 hV.2 (NNReal.coe_nonneg _) hv he η hη
    let r := min d (min (l-L) (V-u))
    have hr : 0 < r := lt_min hd (lt_min (sub_pos.mpr hL.2) (sub_pos.mpr hV.1))
    obtain ⟨p,hp,hSmall⟩ := Metric.uniformContinuousOn_iff.mp hUC r hr
    have hstepSmall := (hstepR.comp hn).eventually_lt
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => min p d) atTop (𝓝 (min p d)))
      (lt_min hp hd)
    filter_upwards [hUbound,hstepSmall] with k hk hsmall
    let m := n k
    have hCellBound (i : ℕ) : |Cell m i| ≤ η *
        (((g m (i+1) : ℝ)-(g m i : ℝ))+(X (g m (i+1))-X (g m i))^2) := by
      have ht : g m i ≤ g m (i+1) := hgMono m (Nat.le_succ i)
      have hwidthR := hgwidth m i
      have hdist : dist (g m (i+1)) (g m i) < p := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]
        exact hwidthR.trans_lt (hsmall.trans_le (min_le_left _ _))
      have hInc := hSmall _ (hgtime m (i+1)) _ (hgtime m i) hdist
      rw [Real.dist_eq] at hInc
      have hy := hY _ (hgLe m i)
      have hz : Z m i ∈ Icc L V := by
        have hlow := (abs_lt.mp hInc).1
        have hupp := (abs_lt.mp hInc).2
        have hr₁ : r ≤ l-L := (min_le_right _ _).trans (min_le_left _ _)
        have hr₂ : r ≤ V-u := (min_le_right _ _).trans (min_le_right _ _)
        dsimp [Z]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have htime : (g m (i+1) : ℝ)-(g m i : ℝ)<d :=
        hwidthR.trans_lt (hsmall.trans_le (min_le_right _ _))
      have hspace : |Z m i-Y (g m i)|<d := by
        rw [show Z m i-Y (g m i) = X (g m (i+1))-X (g m i) by dsimp [Z]; ring]
        exact hInc.trans_le (min_le_left _ _)
      have hh := hMod _ (hgtimeR m i) _ (hgtimeR m (i+1))
        (NNReal.coe_le_coe.mpr ht) _ (hInner hy) _ hz htime hspace
      by_cases ha : ρ ≤ s m i
      · have hb := ha.trans (hmono m (Nat.le_succ i))
        have hgi : g m i=ρ := min_eq_right ha
        have hgn : g m (i+1)=ρ := min_eq_right hb
        have hZ : Z m i=Y ρ := by simp [Z,hgi,hgn]
        simp [Cell,A,H,ha,hgi,hgn,hZ]
      · have hgEq : g m i=s m i := min_eq_left (le_of_lt (lt_of_not_ge ha))
        have hAeq : A m i=e (g m i : ℝ)*deriv v (Y (g m i)) := by
          simp [A,ha,hgEq]
        have hHeq : H m i=e (g m i : ℝ)*iteratedDeriv 2 v (Y (g m i))/2 := by
          simp [H,ha,hgEq]
        have hRinc : R (g m (i+1))-R (g m i) =
            Z m i-Y (g m i)-c*((g m (i+1) : ℝ)-(g m i : ℝ)) := by
          dsimp [R,Z]; ring
        have hZinc : Z m i-Y (g m i) = X (g m (i+1))-X (g m i) := by
          dsimp [Z]; ring
        have heq : Cell m i =
          e (g m (i+1) : ℝ)*v (Z m i)-e (g m i : ℝ)*v (Y (g m i)) -
          e (g m i : ℝ)*deriv v (Y (g m i)) *
            (Z m i-Y (g m i)-c*((g m (i+1) : ℝ)-(g m i : ℝ))) -
          e (g m i : ℝ)*(iteratedDeriv 2 v (Y (g m i))/2) *
            ((Z m i-Y (g m i)-c*((g m (i+1) : ℝ)-(g m i : ℝ)))^2 -
              ((g m (i+1) : ℝ)-(g m i : ℝ))*σ^2) -
          (e (g m i : ℝ)*(c*deriv v (Y (g m i))+
            σ^2/2*iteratedDeriv 2 v (Y (g m i)))+
            deriv e (g m i : ℝ)*v (Y (g m i))) *
            ((g m (i+1) : ℝ)-(g m i : ℝ)) := by
          dsimp [Cell]
          rw [hAeq,hHeq,hRinc]
          ring
        rw [heq]
        rw [← hZinc]
        exact hh
    rw [Real.dist_eq, sub_zero, hCellSum]
    calc
      _ ≤ ∑ i ∈ Finset.range (m+1), |Cell m i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (m+1), η *
        (((g m (i+1) : ℝ)-(g m i : ℝ))+(X (g m (i+1))-X (g m i))^2) :=
        Finset.sum_le_sum (fun i _ => hCellBound i)
      _ = η*((ρ : ℝ)+U m) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,htel,hg0,hg1]
        simp [U]
      _ ≤ η*((T : ℝ)+max K 0+1) := by
        apply mul_le_mul_of_nonneg_left _ hη.le
        have hrT := NNReal.coe_le_coe.mpr hρ
        change U m ≤ max K 0+1 at hk
        linarith
      _ < ε := by
        dsimp [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hDen]
        nlinarith [mul_pos hε (show 0 < (T : ℝ)+max K 0+3 by positivity)]
  have hh := (hRem.sub (hSdiff.comp hn)).sub (hQdiff.comp hn)
  simp only [sub_zero] at hh
  exact hh.congr (fun k => by dsimp [Function.comp_def]; ring)
