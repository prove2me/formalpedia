-- Prove2me | solution 1 for Chemotaxis.Paper3.WeightedQuadraticDuhamelData.exponential_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:01:53.744285+00:00
-- url     : https://prove2.me/submissions/01d3b8b3-3322-4931-9cd5-8659b2c11c91

import Definitions.hex_d6.hex_0c.Def_Chemotaxis_Paper3_WeightedDuhamelStability
import Mathlib
import Theorems.hex_ba.hex_15.Thm_Chemotaxis_Paper3_weighted_singular_quadratic_convolution_le

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Set
noncomputable section
/-- If a continuous weighted size starts strictly below `R`, and whenever its
entire past is bounded by `R` the Duhamel estimate improves its current value
to a strict `B<R`, then it never reaches `R`.  This is the identification tool
for an already constructed classical solution; no fixed-point uniqueness
assumption is needed. -/
theorem weightedTail_strict_bound_of_bootstrap
    {z : ℝ → ℝ} {R B : ℝ}
    (_hR : 0 < R) (hB : B < R)
    (hcont : ContinuousOn z (Set.Ici (0 : ℝ)))
    (hz0 : z 0 < R)
    (hstep : ∀ t, 0 ≤ t →
      (∀ s ∈ Set.Icc (0 : ℝ) t, z s ≤ R) → z t ≤ B) :
    ∀ t, 0 ≤ t → z t < R := by
  intro t ht
  by_contra hnot
  have hzt : R ≤ z t := le_of_not_gt hnot
  have h0t : (0 : ℝ) ∈ Set.Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  have htt : t ∈ Set.Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  have hcont0t : ContinuousOn z (Set.Icc (0 : ℝ) t) :=
    hcont.mono (fun _x hx => hx.1)
  let Z : Set ℝ := {s | s ∈ Set.Icc (0 : ℝ) t ∧ z s = R}
  have hZ_nonempty : Z.Nonempty := by
    have hRmem : R ∈ Set.Icc (z 0) (z t) :=
      ⟨le_of_lt hz0, hzt⟩
    rcases isPreconnected_Icc.intermediate_value h0t htt hcont0t hRmem with
      ⟨s, hsI, hsR⟩
    exact ⟨s, hsI, hsR⟩
  have hZ_compact : IsCompact Z := by
    have hclosed : IsClosed
        (Set.Icc (0 : ℝ) t ∩ z ⁻¹' ({R} : Set ℝ)) :=
      hcont0t.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hc : IsCompact
        (Set.Icc (0 : ℝ) t ∩ z ⁻¹' ({R} : Set ℝ)) :=
      IsCompact.of_isClosed_subset isCompact_Icc hclosed (fun _x hx => hx.1)
    have hsimpa := hc
    exact hsimpa
  obtain ⟨tau, htauZ, htaumin⟩ :=
    hZ_compact.exists_isMinOn hZ_nonempty continuousOn_id
  have htauI : tau ∈ Set.Icc (0 : ℝ) t := htauZ.1
  have hztau : z tau = R := htauZ.2
  have htau0 : 0 < tau := by
    rcases eq_or_lt_of_le htauI.1 with heq | hlt
    · subst tau
      linarith
    · exact hlt
  have hpast : ∀ s ∈ Set.Icc (0 : ℝ) tau, z s ≤ R := by
    intro s hs
    by_contra hsnot
    have hRlt : R < z s := lt_of_not_ge hsnot
    have hspos : 0 < s := by
      rcases eq_or_lt_of_le hs.1 with heq | hlt
      · subst s
        linarith
      · exact hlt
    have hcont0s : ContinuousOn z (Set.Icc (0 : ℝ) s) :=
      hcont.mono (fun _x hx => hx.1)
    have h0s : (0 : ℝ) ∈ Set.Icc (0 : ℝ) s :=
      ⟨le_rfl, hspos.le⟩
    have hss : s ∈ Set.Icc (0 : ℝ) s := ⟨hspos.le, le_rfl⟩
    have hRmem : R ∈ Set.Icc (z 0) (z s) :=
      ⟨le_of_lt hz0, le_of_lt hRlt⟩
    rcases isPreconnected_Icc.intermediate_value h0s hss hcont0s hRmem with
      ⟨q, hqI, hzq⟩
    have hqZ : q ∈ Z := by
      refine ⟨⟨hqI.1, le_trans hqI.2 (le_trans hs.2 htauI.2)⟩, hzq⟩
    have htauleq : tau ≤ q := htaumin hqZ
    have htaus : tau ≤ s := le_trans htauleq hqI.2
    have hseq : s = tau := le_antisymm hs.2 htaus
    subst s
    linarith
  have himprove := hstep tau htauI.1 hpast
  linarith
/-- Non-strict version convenient for norm estimates. -/
theorem weightedTail_bound_of_bootstrap
    {z : ℝ → ℝ} {R B : ℝ}
    (hR : 0 < R) (hB : B < R)
    (hcont : ContinuousOn z (Set.Ici (0 : ℝ)))
    (hz0 : z 0 < R)
    (hstep : ∀ t, 0 ≤ t →
      (∀ s ∈ Set.Icc (0 : ℝ) t, z s ≤ R) → z t ≤ B) :
    ∀ t, 0 ≤ t → z t ≤ R := by
  intro t ht
  exact (weightedTail_strict_bound_of_bootstrap
    hR hB hcont hz0 hstep t ht).le
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
noncomputable section
theorem reservedSingularKernel_integrableOn_Ioi
    {theta d : ℝ} (_htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hd : 0 < d) :
    IntegrableOn (reservedSingularKernel theta d) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := -theta) (b := d)
    (by linarith) (by norm_num) hd
  change IntegrableOn
    (fun x : ℝ => x ^ (-theta) * Real.exp (-d * x)) (Set.Ioi 0)
  simpa only [Real.rpow_one, neg_mul] using h
/-- Interval-integrability of the weighted singular quadratic kernel used by
the tail bootstrap. -/
theorem weighted_singular_quadratic_convolution_intervalIntegrable
    {theta omega rate t : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hrate : 0 < rate) (hromega : rate < omega) (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s : ℝ =>
        (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) *
          Real.exp (-2 * rate * s)) volume 0 t := by
  let d : ℝ := omega - rate
  let base : ℝ → ℝ := reservedSingularKernel theta d
  have hd : 0 < d := sub_pos.mpr hromega
  have hbaseIoi : IntegrableOn base (Set.Ioi 0) := by
    simpa [base] using
      reservedSingularKernel_integrableOn_Ioi htheta0 htheta1 hd
  have hbaseIci : IntegrableOn base (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hbaseIoi
  have huIcc : Set.uIcc (0 : ℝ) t ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le ht]
    exact fun r hr => hr.1
  have hbaseInt : IntervalIntegrable base volume (0 : ℝ) t :=
    (hbaseIci.mono_set huIcc).intervalIntegrable
  have hcompInt : IntervalIntegrable (fun s => base (t - s))
      volume (0 : ℝ) t := by
    simpa using (hbaseInt.comp_sub_left t).symm
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ =>
        (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) *
          Real.exp (-2 * rate * s))
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  apply hcompInt.mono_fun hmeas
  refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
  refine Filter.Eventually.of_forall (fun s hs => ?_)
  have hsIcc : s ∈ Set.Icc (0 : ℝ) t := by
    rw [Set.uIoc_of_le ht] at hs
    exact ⟨le_of_lt hs.1, hs.2⟩
  have hrs : 0 ≤ t - s := sub_nonneg.mpr hsIcc.2
  have hpow : 0 ≤ (t - s) ^ (-theta) := Real.rpow_nonneg hrs _
  have hfactor :
      Real.exp (-omega * (t - s)) * Real.exp (-2 * rate * s) =
        Real.exp (-d * (t - s)) *
          (Real.exp (-rate * t) * Real.exp (-rate * s)) := by
    calc
      Real.exp (-omega * (t - s)) * Real.exp (-2 * rate * s) =
          Real.exp (-omega * (t - s) + (-2 * rate * s)) := by
            rw [Real.exp_add]
      _ = Real.exp (-d * (t - s) +
          ((-rate * t) + (-rate * s))) := by
            congr 1
            dsimp [d]
            ring
      _ = Real.exp (-d * (t - s)) *
          (Real.exp (-rate * t) * Real.exp (-rate * s)) := by
            rw [Real.exp_add, Real.exp_add]
  have hnonneg : 0 ≤ base (t - s) := by
    dsimp [base, reservedSingularKernel]
    exact mul_nonneg hpow (Real.exp_nonneg _)
  have hbound :
      Real.exp (-rate * t) * Real.exp (-rate * s) ≤
        1 := by
    have htExp : Real.exp (-rate * t) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsExp : Real.exp (-rate * s) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith [hsIcc.1]
    calc
      Real.exp (-rate * t) * Real.exp (-rate * s) ≤ 1 * 1 :=
        mul_le_mul htExp hsExp (Real.exp_nonneg _) zero_le_one
      _ = 1 := by ring
  have hsource0 : 0 ≤
      (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) *
        Real.exp (-2 * rate * s) := by positivity
  have hraw :
      (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) *
          Real.exp (-2 * rate * s) ≤ base (t - s) := by
    rw [show
      (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) *
          Real.exp (-2 * rate * s) =
        (t - s) ^ (-theta) *
          (Real.exp (-omega * (t - s)) *
            Real.exp (-2 * rate * s)) by ring]
    rw [hfactor]
    dsimp [base, reservedSingularKernel]
    have hf : Real.exp (-d * (t - s)) *
          (Real.exp (-rate * t) * Real.exp (-rate * s)) ≤
        Real.exp (-d * (t - s)) := by
      calc
        _ ≤ Real.exp (-d * (t - s)) * 1 :=
          mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)
        _ = _ := mul_one _
    exact mul_le_mul_of_nonneg_left hf hpow
  simpa [Real.norm_eq_abs, abs_of_nonneg hsource0,
    abs_of_nonneg hnonneg, abs_of_nonneg hpow] using hraw
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real

theorem solution
    {size : ℝ → ℝ} (H : WeightedQuadraticDuhamelData size) :
    ∀ t, 0 ≤ t → size t ≤ H.radius * Real.exp (-H.rate * t) := by
  let z : ℝ → ℝ := fun t => Real.exp (H.rate * t) * size t
  let B : ℝ := H.radius / 2 + H.radius / 4
  have hB : B < H.radius := by
    dsimp [B]
    linarith [H.radius_pos]
  have hzcont : ContinuousOn z (Set.Ici (0 : ℝ)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      H.size_continuous
  have hz0 : z 0 < H.radius := by
    have hsmall0 : size 0 < H.radius :=
      lt_of_le_of_lt (H.size_zero_le.trans H.datum_small) (by
        linarith [H.radius_pos])
    simpa [z] using hsmall0
  have hstep : ∀ t, 0 ≤ t →
      (∀ s ∈ Set.Icc (0 : ℝ) t, z s ≤ H.radius) → z t ≤ B := by
    intro t ht hpast
    have hlocal : ∀ s ∈ Set.Icc (0 : ℝ) t,
        size s ≤ H.positivityRadius := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hweighted := hpast s hs
      have hsize : size s ≤ H.radius * Real.exp (-H.rate * s) := by
        have hexppos : 0 < Real.exp (H.rate * s) := Real.exp_pos _
        apply (mul_le_mul_iff_of_pos_left hexppos).mp
        rw [show Real.exp (H.rate * s) *
            (H.radius * Real.exp (-H.rate * s)) = H.radius by
          calc
            Real.exp (H.rate * s) *
                (H.radius * Real.exp (-H.rate * s)) =
              H.radius * (Real.exp (H.rate * s) *
                Real.exp (-H.rate * s)) := by ring
            _ = H.radius * Real.exp 0 := by
              rw [← Real.exp_add]
              congr 2
              ring
            _ = H.radius := by simp]
        exact hweighted
      have hexple : Real.exp (-H.rate * s) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr H.rate_pos.le) hs0)
      calc
        size s ≤ H.radius * Real.exp (-H.rate * s) := hsize
        _ ≤ H.radius * 1 :=
          mul_le_mul_of_nonneg_left hexple H.radius_pos.le
        _ = H.radius := mul_one _
        _ ≤ H.positivityRadius := H.radius_le_positivityRadius
    let source : ℝ → ℝ := fun s =>
      (t - s) ^ (-H.theta) *
        Real.exp (-H.smoothingRate * (t - s)) *
        size s ^ 2
    let major : ℝ → ℝ := fun s =>
      H.radius ^ 2 *
        ((t - s) ^ (-H.theta) *
          Real.exp (-H.smoothingRate * (t - s)) *
          Real.exp (-2 * H.rate * s))
    have hsourceInt : IntervalIntegrable source volume 0 t := by
      simpa [source] using H.source_integrable t ht
    have hbaseInt :=
      weighted_singular_quadratic_convolution_intervalIntegrable
        H.theta_pos H.theta_lt_one H.rate_pos
          H.rate_lt_smoothingRate ht
    have hmajorInt : IntervalIntegrable major volume 0 t := by
      simpa [major, mul_assoc] using hbaseInt.const_mul (H.radius ^ 2)
    have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) t, source s ≤ major s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hweighted : Real.exp (H.rate * s) * size s ≤ H.radius :=
        hpast s hs
      have hsize : size s ≤ H.radius * Real.exp (-H.rate * s) := by
        have hexppos : 0 < Real.exp (H.rate * s) := Real.exp_pos _
        apply (mul_le_mul_iff_of_pos_left hexppos).mp
        rw [show Real.exp (H.rate * s) *
            (H.radius * Real.exp (-H.rate * s)) = H.radius by
          calc
            Real.exp (H.rate * s) *
                (H.radius * Real.exp (-H.rate * s)) =
              H.radius * (Real.exp (H.rate * s) *
                Real.exp (-H.rate * s)) := by ring
            _ = H.radius * Real.exp 0 := by
              rw [← Real.exp_add]
              congr 2
              ring
            _ = H.radius := by simp]
        exact hweighted
      have hsize0 := H.size_nonneg s hs0
      have hsquare : size s ^ 2 ≤
          H.radius ^ 2 * Real.exp (-2 * H.rate * s) := by
        have hsq := mul_self_le_mul_self hsize0 hsize
        calc
          size s ^ 2 ≤ (H.radius * Real.exp (-H.rate * s)) ^ 2 := by
            simpa [pow_two] using hsq
          _ = H.radius ^ 2 * Real.exp (-2 * H.rate * s) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2
            ring
      have hkernel0 : 0 ≤
          (t - s) ^ (-H.theta) *
            Real.exp (-H.smoothingRate * (t - s)) :=
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
          (Real.exp_nonneg _)
      dsimp [source, major]
      calc
        (t - s) ^ (-H.theta) *
            Real.exp (-H.smoothingRate * (t - s)) *
            size s ^ 2 ≤
          ((t - s) ^ (-H.theta) *
              Real.exp (-H.smoothingRate * (t - s))) *
            (H.radius ^ 2 * Real.exp (-2 * H.rate * s)) :=
              mul_le_mul_of_nonneg_left hsquare hkernel0
        _ = H.radius ^ 2 *
            ((t - s) ^ (-H.theta) *
                Real.exp (-H.smoothingRate * (t - s)) *
              Real.exp (-2 * H.rate * s)) := by ring
    have hintegral : (∫ s in (0 : ℝ)..t, source s) ≤
        ∫ s in (0 : ℝ)..t, major s :=
      intervalIntegral.integral_mono_on ht hsourceInt hmajorInt hpoint
    have hconv := weighted_singular_quadratic_convolution_le
      H.theta_pos H.theta_lt_one H.rate_pos
        H.rate_lt_smoothingRate ht
    have hmajorBound : (∫ s in (0 : ℝ)..t, major s) ≤
        H.radius ^ 2 * (Real.exp (-H.rate * t) *
          reservedSingularKernelMass H.theta
            (H.smoothingRate - H.rate)) := by
      dsimp [major]
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hconv (sq_nonneg H.radius)
    have hsourceBound : (∫ s in (0 : ℝ)..t, source s) ≤
        H.radius ^ 2 * (Real.exp (-H.rate * t) *
          reservedSingularKernelMass H.theta
            (H.smoothingRate - H.rate)) :=
      hintegral.trans hmajorBound
    have hlinearExp :
        Real.exp (H.rate * t) * Real.exp (-H.delta * t) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hcoef : H.rate - H.delta ≤ 0 := sub_nonpos.mpr H.rate_le_delta
      have hmul : (H.rate - H.delta) * t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoef ht
      nlinarith
    have hduh := H.duhamel_bound t ht hlocal
    have hexp0 := Real.exp_nonneg (H.rate * t)
    have hweightedDuh := mul_le_mul_of_nonneg_left hduh hexp0
    dsimp [z, B]
    calc
      Real.exp (H.rate * t) * size t ≤
          Real.exp (H.rate * t) *
            (H.linearConst * Real.exp (-H.delta * t) * H.datum +
              H.nonlinearConst * (∫ s in (0 : ℝ)..t, source s)) := by
            simpa [source] using hweightedDuh
      _ ≤ H.linearConst * H.datum +
          H.nonlinearConst * H.radius ^ 2 *
            reservedSingularKernelMass H.theta
              (H.smoothingRate - H.rate) := by
        have hlin0 : 0 ≤ H.linearConst * H.datum :=
          mul_nonneg H.linearConst_nonneg H.datum_nonneg
        have hlinTerm :
            (Real.exp (H.rate * t) * Real.exp (-H.delta * t)) *
                (H.linearConst * H.datum) ≤
              1 * (H.linearConst * H.datum) :=
          mul_le_mul_of_nonneg_right hlinearExp hlin0
        have hsourceMul := mul_le_mul_of_nonneg_left
          hsourceBound H.nonlinearConst_nonneg
        have hsourceWeighted := mul_le_mul_of_nonneg_left
          hsourceMul (Real.exp_nonneg (H.rate * t))
        have hcancel : Real.exp (H.rate * t) *
            Real.exp (-H.rate * t) = 1 := by
          rw [← Real.exp_add]
          simp
        have hsourceTerm :
            Real.exp (H.rate * t) *
                (H.nonlinearConst *
                  (∫ s in (0 : ℝ)..t, source s)) ≤
              H.nonlinearConst * H.radius ^ 2 *
                reservedSingularKernelMass H.theta
                  (H.smoothingRate - H.rate) := by
          calc
            _ ≤ Real.exp (H.rate * t) *
                (H.nonlinearConst * (H.radius ^ 2 *
                  (Real.exp (-H.rate * t) *
                    reservedSingularKernelMass H.theta
                      (H.smoothingRate - H.rate)))) := hsourceWeighted
            _ = (Real.exp (H.rate * t) * Real.exp (-H.rate * t)) *
                (H.nonlinearConst * H.radius ^ 2 *
                  reservedSingularKernelMass H.theta
                    (H.smoothingRate - H.rate)) := by ring
            _ = H.nonlinearConst * H.radius ^ 2 *
                reservedSingularKernelMass H.theta
                  (H.smoothingRate - H.rate) := by rw [hcancel, one_mul]
        calc
          Real.exp (H.rate * t) *
              (H.linearConst * Real.exp (-H.delta * t) * H.datum +
                H.nonlinearConst * (∫ s in (0 : ℝ)..t, source s)) =
            (Real.exp (H.rate * t) * Real.exp (-H.delta * t)) *
                (H.linearConst * H.datum) +
              Real.exp (H.rate * t) *
                (H.nonlinearConst * (∫ s in (0 : ℝ)..t, source s)) := by ring
          _ ≤
              1 * (H.linearConst * H.datum) +
                H.nonlinearConst * H.radius ^ 2 *
                  reservedSingularKernelMass H.theta
                    (H.smoothingRate - H.rate) :=
            add_le_add hlinTerm hsourceTerm
          _ = H.linearConst * H.datum +
              H.nonlinearConst * H.radius ^ 2 *
              reservedSingularKernelMass H.theta
                (H.smoothingRate - H.rate) := by ring
      _ ≤ H.radius / 2 + H.radius / 4 :=
        add_le_add H.datum_small H.quadratic_small
  have hzbound := weightedTail_bound_of_bootstrap
    H.radius_pos hB hzcont hz0 hstep
  intro t ht
  have hz := hzbound t ht
  dsimp [z] at hz
  have hexppos : 0 < Real.exp (H.rate * t) := Real.exp_pos _
  apply (mul_le_mul_iff_of_pos_left hexppos).mp
  rw [show Real.exp (H.rate * t) *
      (H.radius * Real.exp (-H.rate * t)) = H.radius by
    calc
      Real.exp (H.rate * t) *
          (H.radius * Real.exp (-H.rate * t)) =
        H.radius * (Real.exp (H.rate * t) *
          Real.exp (-H.rate * t)) := by ring
      _ = H.radius * Real.exp 0 := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = H.radius := by simp]
  exact hz
