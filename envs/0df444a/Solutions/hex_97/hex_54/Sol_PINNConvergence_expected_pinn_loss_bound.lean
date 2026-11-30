-- Prove2me | solution 1 for PINNConvergence.expected_pinn_loss_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:03:44.656296+00:00
-- url     : https://prove2.me/submissions/89e600c6-a236-4372-8d13-92d32a439edd

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PINNConvergence_Basic

open MeasureTheory Filter Topology

namespace PINNConvergence

theorem _root_.solution {d : ℕ} (hd : 2 ≤ d) (U Gam : Set (Rd d)) (α : ℝ)
    (hα : 0 < α ∧ α ≤ 1) (lr lb : ℝ) (hl : 0 ≤ lr ∧ 0 ≤ lb) (cr cb : ℝ) (f g : Rd d → ℝ)
    (hf : holderConst α U f < ⊤) (hg : holderConst α Gam g < ⊤) :
    ∃ C' : ℝ, ∀ (μr μb : Measure (Rd d)) (Cr Cb : ℝ), DataDistAssumption U Gam μr μb cr Cr cb Cb →
      ∀ (Lop Bop : (Rd d → ℝ) → Rd d → ℝ) (h : Rd d → ℝ) (Rr Rb : ℝ), 0 ≤ Rr → 0 ≤ Rb →
        holderConst α U (Lop h) ^ 2 ≤ ENNReal.ofReal Rr →
        holderConst α Gam (Bop h) ^ 2 ≤ ENNReal.ofReal Rb →
        ∀ mr mb : ℕ, 1 ≤ mr → 1 ≤ mb →
          ENNReal.ofReal ((1 - Real.sqrt mr * (1 - 1 / Real.sqrt mr) ^ mr) *
              (1 - Real.sqrt mb * (1 - 1 / Real.sqrt mb) ^ mb)) ≤
            ((Measure.pi fun _ : Fin mr => μr).prod (Measure.pi fun _ : Fin mb => μb))
              {p | pinnLossExp Lop Bop f g lr lb μr μb h ≤
                ENNReal.ofReal (constCm d cr Cr cb Cb mr mb *
                    lossEmp Lop Bop f g lr lb (lamHatR d α lr cr Cr cb Cb mr mb)
                      (lamHatB d α lb cr Cr cb Cb mr mb) Rr Rb p.1 p.2 h +
                  C' * ((mr : ℝ) ^ (-α / d) + (mb : ℝ) ^ (-α / ((d : ℝ) - 1))))} := by
  classical
  let rad (c : ℝ) (s N : ℕ) := Real.sqrt d * c ^ (-(1:ℝ)/s) * (N:ℝ)^(-(1:ℝ)/(2*s))
  let factor (N : ℕ) := 1 - Real.sqrt N * (1 - 1 / Real.sqrt N)^N
  let Good (S : Set (Rd d)) (c : ℝ) (s N : ℕ) := {xs : Fin N → Rd d |
    (∀ i, xs i ∈ S) ∧ ∀ x ∈ S, ∃ j, dist x (xs j) ≤ rad c s N}
  have prob {s : ℕ} (hs : 1 ≤ s) (X : Set (Rd d)) (μ : Measure (Rd d))
      (hμ1 : IsProbabilityMeasure μ) (hsupp : ∀ᵐ x ∂μ, x ∈ X)
      (c : ℝ) (hc : 0 < c) (hpart : HasCubePartitions X μ c s) (N : ℕ) (hN : 1 ≤ N) :
      ENNReal.ofReal (factor N) ≤ Measure.pi (fun _ : Fin N => μ) (Good X c s N) := by
    haveI : IsProbabilityMeasure μ := hμ1
    let ε : ℝ := c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN_ge_one : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hsqrtN_ge_one : 1 ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hN_ge_one
    have hε_pos : 0 < ε := mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hN_pos _)
    have hp_eq : c * ε ^ s = 1 / Real.sqrt N := by
      rw [← Real.rpow_natCast ε s]
      dsimp [ε]
      rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hc.le, ← Real.rpow_mul hN_pos.le]
      have hexp1 : -(1 : ℝ) / s * s = -1 := div_mul_cancel₀ (-1) hs_ne
      have hexp2 : -(1 : ℝ) / (2 * s) * s = -(1 : ℝ) / 2 := by
        rw [← div_div, div_mul_cancel₀ _ hs_ne]
      rw [hexp1, hexp2, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
        neg_div, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, one_div]
    have hp_pos : 0 < c * ε ^ s := by
      rw [hp_eq]
      positivity
    have hp_le_one : c * ε ^ s ≤ 1 := by
      rw [hp_eq]
      exact div_le_one_of_le₀ hsqrtN_ge_one hsqrtN_pos.le
    obtain ⟨K, P, z, hP_meas, hP_disj, hP_union, hP_prop⟩ := hpart ε hε_pos hp_le_one
    have hK_mul : ENNReal.ofReal ((K : ℝ) * (c * ε ^ s)) ≤ 1 := by
      calc ENNReal.ofReal ((K : ℝ) * (c * ε ^ s))
        _ = ∑ _j : Fin K, ENNReal.ofReal (c * ε ^ s) := by
          simp [ENNReal.ofReal_mul (Nat.cast_nonneg K), nsmul_eq_mul]
        _ ≤ ∑ j : Fin K, μ (P j) := Finset.sum_le_sum fun j _ => (hP_prop j).2.2
        _ = μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), P j) :=
            (measure_biUnion_finset (fun i _ j _ hij => hP_disj hij) (fun j _ => hP_meas j)).symm
        _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hK_le : (K : ℝ) ≤ Real.sqrt N := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one, hp_eq, mul_one_div,
        div_le_one hsqrtN_pos] at hK_mul
      exact hK_mul
    let ν : Measure (Fin N → Rd d) := Measure.pi (fun _ : Fin N => μ)
    let B : Fin K → Set (Fin N → Rd d) := fun k => Set.pi Set.univ (fun _ : Fin N => (P k)ᶜ)
    have hB_meas : ∀ k : Fin K, MeasurableSet (B k) :=
      fun k => MeasurableSet.univ_pi fun _ => (hP_meas k).compl
    have hB_prob : ∀ k : Fin K, ν (B k) ≤ ENNReal.ofReal ((1 - c * ε ^ s) ^ N) := by
      intro k
      dsimp [ν, B]
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h_compl : μ ((P k)ᶜ) ≤ ENNReal.ofReal (1 - c * ε ^ s) := by
        rw [prob_compl_eq_one_sub (hP_meas k), ENNReal.ofReal_sub _ hp_pos.le, ENNReal.ofReal_one]
        exact tsub_le_tsub_left (hP_prop k).2.2 1
      rw [ENNReal.ofReal_pow (sub_nonneg.mpr hp_le_one)]
      gcongr
    have hB_union : ν (⋃ k : Fin K, B k) ≤
        ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
      have h1 : (⋃ k : Fin K, B k) = ⋃ k ∈ (Finset.univ : Finset (Fin K)), B k := by simp
      rw [h1]
      calc ν (⋃ k ∈ (Finset.univ : Finset (Fin K)), B k)
        _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin K)), ν (B k) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin K)), ENNReal.ofReal ((1 - c * ε ^ s) ^ N) :=
            Finset.sum_le_sum fun k _ => hB_prob k
        _ = ENNReal.ofReal ((K : ℝ) * (1 - c * ε ^ s) ^ N) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
            rw [hp_eq]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hK_le (pow_nonneg (sub_nonneg.mpr (hp_eq ▸ hp_le_one)) N))
    have h_cube_dist : ∀ (z₀ x y : Rd d), x ∈ cube z₀ ε → y ∈ cube z₀ ε →
        dist x y ≤ Real.sqrt d * ε := by
      intro z₀ x y hx hy
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have h_coord : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ ε ^ 2 := by
        intro i
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        have hxi : |x i - z₀ i| ≤ ε / 2 := hx i
        have hyi : |y i - z₀ i| ≤ ε / 2 := hy i
        have h_abs : |x i - y i| ≤ ε := by
          calc |x i - y i| = |(x i - z₀ i) - (y i - z₀ i)| := by rw [sub_sub_sub_cancel_right]
            _ ≤ |x i - z₀ i| + |y i - z₀ i| := abs_sub _ _
            _ ≤ ε / 2 + ε / 2 := add_le_add hxi hyi
            _ = ε := add_halves ε
        exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
      calc Real.sqrt (∑ i : Fin d, ‖(x - y) i‖ ^ 2)
        _ ≤ Real.sqrt (∑ _i : Fin d, ε ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => h_coord i)
        _ = Real.sqrt ((d : ℝ) * ε ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = Real.sqrt d * Real.sqrt (ε ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (ε ^ 2)
        _ = Real.sqrt d * ε := by rw [Real.sqrt_sq hε_pos.le]
    have h_sub : (⋃ k : Fin K, B k)ᶜ ⊆
        {xs : Fin N → Rd d | ∀ x ∈ X, ∃ j : Fin N, dist x (xs j) ≤
          Real.sqrt d * c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))} := by
      intro xs hxs x hx
      rw [← hP_union, Set.mem_iUnion] at hx
      obtain ⟨k, hxk⟩ := hx
      rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hxs
      have hxs_k : xs ∉ B k := hxs k
      dsimp [B] at hxs_k
      rw [Set.mem_univ_pi, not_forall] at hxs_k
      obtain ⟨j, hj⟩ := hxs_k
      rw [Set.mem_compl_iff, not_not] at hj
      refine ⟨j, ?_⟩
      rw [mul_assoc]
      exact h_cube_dist (z k) x (xs j) ((hP_prop k).2.1 hxk) ((hP_prop k).2.1 hj)
    calc ENNReal.ofReal (1 - Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N)
      _ = 1 - ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_sub 1 (mul_nonneg (Real.sqrt_nonneg N)
            (pow_nonneg (sub_nonneg.mpr (hp_eq ▸ hp_le_one)) N))
      _ ≤ 1 - ν (⋃ k : Fin K, B k) := tsub_le_tsub_left hB_union 1
      _ = ν ((⋃ k : Fin K, B k)ᶜ) := (prob_compl_eq_one_sub (MeasurableSet.iUnion hB_meas)).symm
      _ ≤ ν {xs | ∀ x ∈ X, ∃ j, dist x (xs j) ≤
            Real.sqrt d * c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))} :=
          measure_mono h_sub
      _ = ν (Good X c s N) := by
        apply measure_congr
        have hall : ∀ᵐ xs ∂ν, ∀ i, xs i ∈ X := ae_all_iff.2 fun i =>
          Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => μ) (i := i) hsupp
        filter_upwards [hall] with xs hx
        exact propext ⟨fun h => ⟨hx,h⟩, And.right⟩
  have cover {d : ℕ} (hd : 2 ≤ d) (U Gam : Set (Rd d))
    (μr μb : Measure (Rd d)) (cr Cr cb Cb : ℝ) (hA : DataDistAssumption U Gam μr μb cr Cr cb Cb)
    (α : ℝ) (hα : 0 < α ∧ α ≤ 1) (Lop Bop : (Rd d → ℝ) → Rd d → ℝ) (f g h : Rd d → ℝ)
    (lr lb : ℝ) (hl : 0 ≤ lr ∧ 0 ≤ lb)
    (hLh : holderConst α U (Lop h) < ⊤) (hBh : holderConst α Gam (Bop h) < ⊤)
    (hf : holderConst α U f < ⊤) (hg : holderConst α Gam g < ⊤)
    {mr mb : ℕ} (hmr : 1 ≤ mr) (hmb : 1 ≤ mb) (xr : Fin mr → Rd d) (xb : Fin mb → Rd d)
    (hxr : ∀ i, xr i ∈ U) (hxb : ∀ j, xb j ∈ Gam) (er eb : ℝ) (her : 0 < er) (heb : 0 < eb)
    (hcovr : ∀ x ∈ U, ∃ i, ‖x - xr i‖ ≤ er) (hcovb : ∀ x ∈ Gam, ∃ j, ‖x - xb j‖ ≤ eb) :
    let Cm := 3 * max (Cr * mr * er ^ d) (Cb * mb * eb ^ (d - 1))
    pinnLossExp Lop Bop f g lr lb μr μb h ≤
      ENNReal.ofReal (Cm * (pinnLossEmp Lop Bop f g lr lb xr xb h +
          3 * lr * er ^ (2 * α) / Cm * (holderConst α U (Lop h)).toReal ^ 2 +
          3 * lb * eb ^ (2 * α) / Cm * (holderConst α Gam (Bop h)).toReal ^ 2) +
        3 * lr * er ^ (2 * α) * (holderConst α U f).toReal ^ 2 +
        3 * lb * eb ^ (2 * α) * (holderConst α Gam g).toReal ^ 2) := by
    classical
    rcases hA with ⟨hU,hG,-,pr,pb,⟨ρr,-,hr,-⟩,⟨ρb,-,hb,-⟩,hcr,hCr,hcb,hCb,-,-,ballr,ballb⟩
    have osc (S : Set (Rd d)) (v : Rd d → ℝ) (hv : holderConst α S v < ⊤)
        (x y : Rd d) (hx : x ∈ S) (hy : y ∈ S) (r : ℝ) (hr : ‖x-y‖ ≤ r) :
        |v x-v y| ≤ (holderConst α S v).toReal * r ^ α := by
      by_cases he : x = y
      · subst y
        simp only [sub_self, abs_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ((norm_nonneg _).trans hr) _)
      have hq : ENNReal.ofReal (‖v x-v y‖ / ‖x-y‖ ^ α) ≤ holderConst α S v :=
        le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le he le_rfl))))
      have hh := (ENNReal.toReal_mono hv.ne hq)
      rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)), Real.norm_eq_abs] at hh
      exact ((div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _)).mp hh).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hr hα.1.le) ENNReal.toReal_nonneg)
    have single (S : Set (Rd d)) (hS : MeasurableSet S) (μ : Measure (Rd d)) [IsProbabilityMeasure μ]
        (hs : ∀ᵐ x ∂μ, x ∈ S) (v w : Rd d → ℝ) (hv : holderConst α S v < ⊤) (hw : holderConst α S w < ⊤)
        {m : ℕ} (z : Fin m → Rd d) (hz : ∀ i, z i ∈ S) (r D : ℝ) (hr : 0 < r) (hD : 0 ≤ D)
        (cov : ∀ x ∈ S, ∃ i, ‖x-z i‖ ≤ r) (mass : ∀ i, μ (Metric.closedBall (z i) r ∩ S) ≤ ENNReal.ofReal D) :
        (∫⁻ x, ENNReal.ofReal ((v x-w x)^2) ∂μ) ≤ ENNReal.ofReal
          (3*D*(∑ i, (v (z i)-w (z i))^2) + 3*r^(2*α)*((holderConst α S v).toReal^2+(holderConst α S w).toReal^2)) := by
      let A := fun i => Metric.closedBall (z i) r ∩ S
      let q := fun i => 3*(v (z i)-w (z i))^2
      let E := 3*r^(2*α)*((holderConst α S v).toReal^2+(holderConst α S w).toReal^2)
      have hE : 0 ≤ E := by dsimp [E]; positivity
      have hq (i) : 0 ≤ q i := by dsimp [q]; positivity
      let F := fun i => (A i).indicator (fun _ => ENNReal.ofReal (q i))
      have hm i : MeasurableSet (A i) := Metric.isClosed_closedBall.measurableSet.inter hS
      have hF i : Measurable (F i) := measurable_const.indicator (hm i)
      have point : ∀ᵐ x ∂μ, ENNReal.ofReal ((v x-w x)^2) ≤ (∑ i, F i x) + ENNReal.ofReal E := by
        filter_upwards [hs] with x hx
        obtain ⟨i, hi⟩ := cov x hx
        have ho := osc S v hv x (z i) hx (hz i) r hi
        have hp := osc S w hw x (z i) hx (hz i) r hi
        have h1 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le α))).2 ho
        have h2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le α))).2 hp
        rw [sq_abs] at h1 h2
        have h3 : (v x-w x)^2 ≤ q i+E := by
          dsimp [q,E]
          rw [mul_comm (2:ℝ) α, Real.rpow_mul hr.le, Real.rpow_two]
          nlinarith [sq_nonneg ((v x-v (z i))-(v (z i)-w (z i))), sq_nonneg ((v x-v (z i))+(w x-w (z i))), sq_nonneg ((v (z i)-w (z i))+(w x-w (z i)))]
        have hin : x ∈ A i := ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hi,hx⟩
        calc
          _ ≤ ENNReal.ofReal (q i+E) := ENNReal.ofReal_le_ofReal h3
          _ = F i x + ENNReal.ofReal E := by simp [F, hin, ENNReal.ofReal_add (hq i) hE]
          _ ≤ _ := add_le_add_left (Finset.single_le_sum (fun j _ => (bot_le : 0 ≤ F j x)) (Finset.mem_univ i)) _
      calc
        _ ≤ _ := lintegral_mono_ae point
        _ = (∑ i, ENNReal.ofReal (q i) * μ (A i)) + ENNReal.ofReal E := by
          rw [lintegral_add_left (Finset.measurable_fun_sum _ fun i _ => hF i), lintegral_finsetSum _ fun i _ => hF i]
          simp [F, lintegral_indicator (hm _)]
        _ ≤ (∑ i, ENNReal.ofReal (q i) * ENNReal.ofReal D) + ENNReal.ofReal E := by gcongr with i; exact mass i
        _ = _ := by
          simp_rw [← ENNReal.ofReal_mul (hq _)]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hq i) hD), ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => mul_nonneg (hq i) hD) hE]
          congr 1
          simp [q,E,Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm]
    have sr : ∀ᵐ x ∂μr, x ∈ U := hr ▸ (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hU.1.2.1.measurableSet)
    have sb : ∀ᵐ x ∂μb, x ∈ Gam := hb ▸ (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hG.measurableSet)
    obtain ⟨hlr,hlb⟩ := hl
    have R := single U hU.1.2.1.measurableSet μr sr _ _ hLh hf xr hxr er (Cr*er^d) her (by positivity) hcovr (fun i => ballr er her _ (hxr i))
    have B := single Gam hG.measurableSet μb sb _ _ hBh hg xb hxb eb (Cb*eb^(d-1)) heb (by positivity) hcovb (fun i => ballb eb heb _ (hxb i))
    dsimp only
    unfold pinnLossExp
    apply (add_le_add (mul_le_mul_right R _) (mul_le_mul_right B _)).trans
    rw [← ENNReal.ofReal_mul hlr, ← ENNReal.ofReal_mul hlb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold pinnLossEmp
    let C := 3 * max (Cr * mr * er ^ d) (Cb * mb * eb ^ (d-1))
    have mrp : (0:ℝ) < mr := by exact_mod_cast (by omega : 0 < mr)
    have mbp : (0:ℝ) < mb := by exact_mod_cast (by omega : 0 < mb)
    have hrC : 3*(Cr*mr*er^d) ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have hbC : 3*(Cb*mb*eb^(d-1)) ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have Cp : 0 < C := lt_of_lt_of_le (by positivity) hrC
    change _ ≤ C * (_ + _ / C * _ + _ / C * _) + _ + _
    have t := mul_le_mul_of_nonneg_right hrC (show 0 ≤ lr / mr * ∑ i, (Lop h (xr i)-f (xr i))^2 by positivity)
    have s := mul_le_mul_of_nonneg_right hbC (show 0 ≤ lb / mb * ∑ i, (Bop h (xb i)-g (xb i))^2 by positivity)
    field_simp [Cp.ne',mrp.ne',mbp.ne'] at t s ⊢ <;> nlinarith
  let K (c : ℝ) (s : ℕ) := Real.sqrt d ^ (2*α) * c ^ (-(2*α)/s)
  let Ar := 3*lr*K cr d*(holderConst α U f).toReal^2
  let Ab := 3*lb*K cb (d-1)*(holderConst α Gam g).toReal^2
  refine ⟨max Ar Ab, ?_⟩
  intro μr μb Cr Cb hA Lop Bop h Rr Rb hRr hRb hL hB mr mb hmr hmb
  have hA0 := hA
  obtain ⟨hU,hG,-,pr,pb,⟨ρr,-,hr,-⟩,⟨ρb,-,hb,-⟩,hcr,hCr,hcb,hCb,partR,partB,-,-⟩ := hA
  have sr : ∀ᵐ x ∂μr, x ∈ U := hr ▸ (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hU.1.2.1.measurableSet)
  have sb : ∀ᵐ x ∂μb, x ∈ Gam := hb ▸ (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hG.measurableSet)
  have nonnegF (N : ℕ) (hN : 1 ≤ N) : 0 ≤ factor N := by
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    let t := Real.sqrt (N:ℝ)
    have ht : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt hN'
    have ht0 : 0 < t := by linarith
    have ht2 : t*t = N := Real.mul_self_sqrt (by positivity)
    have hp : 0 ≤ 1/t := by positivity
    have hn : 0 ≤ 1-1/t := sub_nonneg.mpr ((div_le_one ht0).mpr ht)
    have hq := one_add_mul_le_pow (show -2 ≤ 1/t by linarith) N
    have he : (N:ℝ)*(1/t) = t := by rw [← ht2]; field_simp
    rw [he] at hq
    have hmul := mul_le_mul_of_nonneg_right (show t ≤ (1+1/t)^N by linarith) (pow_nonneg hn N)
    rw [← mul_pow] at hmul
    have hbase : (1+1/t)*(1-1/t) ≤ 1 := by nlinarith [sq_nonneg (1/t)]
    exact sub_nonneg.mpr (hmul.trans (pow_le_one₀ (mul_nonneg (by linarith) hn) hbase))
  have pm := mul_le_mul' (prob (by omega : 1 ≤ d) U μr pr sr cr hcr partR mr hmr)
      (prob (by omega : 1 ≤ d-1) Gam μb pb sb cb hcb partB mb hmb)
  rw [← Measure.prod_prod, ← ENNReal.ofReal_mul (nonnegF mr hmr)] at pm
  apply pm.trans
  apply measure_mono
  rintro ⟨xr,xb⟩ ⟨⟨hxr,covr⟩,⟨hxb,covb⟩⟩
  have ds : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ds' : ((d-1:ℕ):ℝ) = (d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have scales (c : ℝ) (s N : ℕ) (hc : 0<c) (hs : 1 ≤ s) (hn : 1 ≤ N) :
      0 < rad c s N ∧ (N:ℝ)*rad c s N^s = 1/c * Real.sqrt d^s * Real.sqrt N ∧
      rad c s N^(2*α) = K c s * (N:ℝ)^(-α/s) := by
    have sp : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
    have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
    dsimp [rad,K]
    refine ⟨by positivity, ?_, ?_⟩
    · rw [mul_pow,mul_pow,← Real.rpow_natCast (c^_) s, ← Real.rpow_natCast ((N:ℝ)^_) s,
        ← Real.rpow_mul hc.le, ← Real.rpow_mul np.le]
      rw [div_mul_cancel₀ _ sp.ne', show -(1:ℝ)/(2*s)*s = -(1/2:ℝ) by field_simp <;> ring,
        Real.rpow_neg_one, Real.rpow_neg np.le, ← Real.sqrt_eq_rpow]
      have hnz := (Real.sqrt_pos.mpr np).ne'
      field_simp
      nlinarith [Real.sq_sqrt np.le]
    · rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hc.le, ← Real.rpow_mul np.le]
      congr 2 <;> field_simp <;> ring
  obtain ⟨er,mcR,rR⟩ := scales cr d mr hcr (by omega) hmr
  obtain ⟨eb,mcB,rB⟩ := scales cb (d-1) mb hcb (by omega) hmb
  have cm : 3*max (Cr*mr*rad cr d mr^d) (Cb*mb*rad cb (d-1) mb^(d-1)) = constCm d cr Cr cb Cb mr mb := by
    rw [mul_assoc,mul_assoc,mcR,mcB]
    simp [constCm,div_eq_mul_inv,mul_assoc]
  let C := constCm d cr Cr cb Cb mr mb
  have Cp : 0 < C := by dsimp [C,constCm]; positivity
  have reg (z : ENNReal) (R : ℝ) (hz : z^2 ≤ ENNReal.ofReal R) (hr : 0 ≤ R) :
      z < ⊤ ∧ z.toReal^2 ≤ R := by
    have zf : z ≠ ⊤ := by rintro rfl; simpa using hz
    refine ⟨zf.lt_top, ?_⟩
    simpa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hr] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
  obtain ⟨hlf, hle⟩ := reg _ _ hL hRr
  obtain ⟨hbf, hbe⟩ := reg _ _ hB hRb
  have H := cover hd U Gam μr μb cr Cr cb Cb hA0 α hα Lop Bop f g h lr lb hl hlf hbf hf hg
    hmr hmb xr xb hxr hxb _ _ er eb (by simpa [dist_eq_norm] using covr) (by simpa [dist_eq_norm] using covb)
  dsimp only at H
  rw [cm,rR,rB] at H
  apply H.trans
  apply ENNReal.ofReal_le_ofReal
  dsimp only [Set.mem_setOf_eq,lossEmp,lamHatR,lamHatB]
  rw [← ds']
  have kr : 0 ≤ K cr d := by dsimp [K]; positivity
  have kb : 0 ≤ K cb (d-1) := by dsimp [K]; positivity
  obtain ⟨hlr,hlb⟩ := hl
  change C * (_ + _ + _) + _ + _ ≤ C * (_ + _ + _) + _
  rw [add_assoc (C * _)]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ Cp.le
    apply add_le_add
    · apply add_le_add_right
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left hle (show 0 ≤ 3*lr*(K cr d*(mr:ℝ)^(-α/d))/C by positivity)
        _ = _ := by dsimp only [K,C]; ring
    · calc
        _ ≤ _ := mul_le_mul_of_nonneg_left hbe (show 0 ≤ 3*lb*(K cb (d-1)*(mb:ℝ)^(-α/((d-1:ℕ):ℝ)))/C by positivity)
        _ = _ := by dsimp only [K,C]; ring
  · have ar := mul_le_mul_of_nonneg_right (le_max_left Ar Ab) (Real.rpow_nonneg (Nat.cast_nonneg mr) (-α/d))
    have ab := mul_le_mul_of_nonneg_right (le_max_right Ar Ab) (Real.rpow_nonneg (Nat.cast_nonneg mb) (-α/((d-1:ℕ):ℝ)))
    calc
      _ = Ar * (mr:ℝ)^(-α/d) + Ab * (mb:ℝ)^(-α/((d-1:ℕ):ℝ)) := by dsimp only [Ar,Ab]; ring
      _ ≤ _ := (add_le_add ar ab).trans_eq (mul_add _ _ _).symm

end PINNConvergence
