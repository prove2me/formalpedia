-- Prove2me | solution 1 for NullConeRadiative.spherical_entropy_chernoff_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T04:13:13.552441+00:00
-- url     : https://prove2.me/submissions/7090c27b-f096-4616-ac4b-6d3b0c059475

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic
import Theorems.hex_a0.hex_bf.Thm_NullConeOccupation_finite_cost_sublevel
import Theorems.hex_7b.hex_e8.Thm_NullConeRadiative_bosonic_entropy_chernoff_bound
import Theorems.hex_5a.hex_f2.Thm_NullConeRadiative_spherical_real_frequency_sublevels
import Theorems.hex_c0.hex_1a.Thm_NullConeRadiative_spherical_thermal_trace

open Real Set Filter
open scoped Topology

-- BEGIN SOLUTION HELPERS
private theorem scaled_envelope (B : ℝ → ℝ) (Q A r : ℝ)
    (hQ : 0 < Q) (hA : 0 < A) (hr : 0 < r) (hr4 : Q*r^4 = 3*A)
    (hB : ∀ t > 0, 0 ≤ B t)
    (thermal : Tendsto (fun t : ℝ => t^3*B t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun R : ℝ => sInf ((fun t : ℝ => Q*R^4*t+B t) '' Ioi 0)/R^3)
      atTop (𝓝 (4*Q*r/3)) := by
  let C := 4*Q*r/3
  have hC : 0 < C := by dsimp [C]; positivity
  have optimal (x : ℝ) (hx : 0 < x) : C*x^3 ≤ Q*x^4 + A := by
    have h : 0 ≤ Q*((x-r)^2*(3*x^2+2*r*x+r^2)) := by positivity
    dsimp [C]; nlinarith only [h,hr4]
  have nonempty (R : ℝ) : (((fun t : ℝ => Q*R^4*t+B t) '' Ioi 0)).Nonempty :=
    ⟨_,(1 : ℝ),Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1),rfl⟩
  have posR : ∀ᶠ R in (atTop : Filter ℝ), 0 < R := eventually_gt_atTop 0
  apply tendsto_order.mpr
  constructor
  · intro L hL
    obtain ⟨m,hlm,hmC⟩ := exists_between (max_lt hL hC)
    have hm : 0 < m := (le_max_right _ _).trans_lt hlm
    have hLm : L < m := (le_max_left _ _).trans_lt hlm
    let k := m/C
    have hk : 0 < k := div_pos hm hC
    have hk1 : k < 1 := (div_lt_one hC).mpr hmC
    have hkC : k*C=m := div_mul_cancel₀ _ hC.ne'
    have close : ∀ᶠ t in 𝓝[>] (0:ℝ), k*A < t^3*B t :=
      thermal.eventually_const_lt (by nlinarith only [mul_pos (sub_pos.mpr hk1) hA])
    obtain ⟨δ,hδ,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp close
    change 0 < δ at hδ
    filter_upwards [posR,eventually_ge_atTop (C/(Q*δ))] with R hR hlarge
    apply hLm.trans_le
    apply (le_div_iff₀ (pow_pos hR 3)).mpr
    apply le_csInf (nonempty R)
    rintro _ ⟨t,ht,rfl⟩
    change 0 < t at ht
    by_cases near : t < δ
    · have hsmall : k*A ≤ t^3*B t := le_of_lt (small ⟨ht,near⟩)
      have contracted := mul_le_mul_of_nonneg_right hk1.le
        (mul_nonneg hQ.le (pow_nonneg (mul_pos hR ht).le 4))
      apply le_of_mul_le_mul_right ?_ (pow_pos ht 3)
      calc
        m*R^3*t^3 = k*(C*(R*t)^3) := by rw [←hkC]; ring
        _ ≤ k*(Q*(R*t)^4 + A) := mul_le_mul_of_nonneg_left (optimal _ (mul_pos hR ht)) hk.le
        _ ≤ (Q*R^4*t + B t)*t^3 := by nlinarith only [contracted,hsmall]
    · have base : C ≤ R*(Q*δ) := (div_le_iff₀ (mul_pos hQ hδ)).mp hlarge
      have larger := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_not_gt near) hQ.le) hR.le
      have h := mul_le_mul_of_nonneg_right (hmC.le.trans (base.trans larger)) (pow_pos hR 3).le
      nlinarith only [h,hB t ht]
  · intro U hU
    have down : Tendsto (fun R : ℝ => r/R) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_id.const_div_atTop r,posR.mono (fun R h => div_pos hr h)⟩
    have evaluated := ((thermal.comp down).div_const (r^3)).const_add (Q*r)
    have optimum : Q*r + A/r^3 = C := by
      dsimp [C]; field_simp [hr.ne']; nlinarith only [hr4]
    rw [optimum] at evaluated
    filter_upwards [posR,evaluated.eventually_lt_const hU] with R hR trial
    have bounded : BddBelow ((fun t : ℝ => Q*R^4*t+B t) '' Ioi 0) := by
      refine ⟨0,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact add_nonneg (mul_nonneg (mul_nonneg hQ.le (pow_pos hR 4).le) (le_of_lt ht)) (hB t ht)
    have upper := csInf_le bounded (mem_image_of_mem (fun t : ℝ => Q*R^4*t+B t) (div_pos hr hR))
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right upper (pow_pos hR 3).le)
    change Q*r + ((r/R)^3*B (r/R))/r^3 < U at trial
    calc
      (Q*R^4*(r/R)+B (r/R))/R^3 = Q*r + ((r/R)^3*B (r/R))/r^3 := by
        field_simp [hR.ne',hr.ne']
      _ < U := trial

theorem solution :
    let Mode := (_ : ℕ) × (q : ℕ) × (Fin (2*(q+2)+1) × Fin 2)
    let ω := fun i : Mode => Real.sqrt (((i.1:ℝ)+1)^2 + ((i.2.1:ℝ)+1)*((i.2.1:ℝ)+4))
    let Q : ℝ := 2/Real.pi
    let b := fun (t : ℝ) (i : Mode) => -Real.log (1-Real.exp (-(t*ω i)))
    let B := fun t : ℝ => ∑' i, b t i
    let V := fun s : ℝ => sInf ((fun β : ℝ => β*Q + B (β/s)) '' Ioi 0)
    let O := fun s : ℝ => {n : Mode →₀ ℕ | n.sum (fun i k => (k:ℝ)*(ω i/s)) ≤ Q}
    (∀ s > 0, (O s).Finite ∧ Real.log ((O s).ncard : ℝ) ≤ V s) ∧
      Tendsto (fun s : ℝ => V s / s^((3:ℝ)/4)) atTop
        (𝓝 ((4/3 : ℝ)*(4*Real.pi^4/15)^((1:ℝ)/4)*(2/Real.pi)^((3:ℝ)/4))) := by
  classical
  intro Mode ω Q b B V O
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨gap,S,sublevel,_⟩ := NullConeRadiative.spherical_real_frequency_sublevels
  obtain ⟨summable,thermal⟩ := NullConeRadiative.spherical_thermal_trace
  have positive (i : Mode) : 0 < ω i := zero_lt_one.trans_le (gap i)
  have nonnegative (t : ℝ) (ht : 0 < t) : 0 ≤ B t := by
    apply tsum_nonneg
    intro i
    have hlt : exp (-(t*ω i)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht (positive i)))
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hlt.le) (by linarith [(exp_pos (-(t*ω i)))]))
  constructor
  · intro s hs
    have eqset : {i : Mode | ω i/s ≤ Q} = ↑(S (Q*s)) := by
      ext i
      exact (div_le_iff₀ hs).trans (sublevel _ _).symm
    have fm : {i : Mode | ω i/s ≤ Q}.Finite := eqset ▸ (S _).finite_toSet
    have fin : (O s).Finite := Set.finite_coe_iff.mp (NullConeOccupation.finite_cost_sublevel
      (fun i => ω i/s) Q (1/s) (one_div_pos.mpr hs) (fun i => div_le_div_of_nonneg_right (gap i) hs.le)
      (Set.finite_coe_iff.mpr fm))
    have hzero : (0 : Mode →₀ ℕ) ∈ O s := by change (0 : Mode →₀ ℕ).sum _ ≤ Q; simpa using hQ.le
    refine ⟨fin,le_csInf ⟨_,(1 : ℝ),Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1),rfl⟩ ?_⟩
    rintro _ ⟨β,hβ,rfl⟩
    change 0 < β at hβ
    have eqb : (fun i : Mode => -log (1-exp ((-β)*(ω i/s)))) = b (β/s) := by
      funext i
      dsimp [b]
      rw [show (-β)*(ω i/s) = -((β/s)*ω i) by ring]
    have raw := (NullConeRadiative.bosonic_entropy_chernoff_bound fin.toFinset
      ⟨0,fin.mem_toFinset.mpr hzero⟩ (fun i => ω i/s) (fun i => div_pos (positive i) hs) β Q hβ
      (fun n hn => fin.mem_toFinset.mp hn)).2
    rw [eqb] at raw
    rw [Set.ncard_eq_toFinset_card _ fin]
    exact raw (summable _ (div_pos hβ hs))
  · let A := 4*π^4/45
    have hA : 0 < A := by dsimp [A]; positivity
    let r := (3*A/Q)^((1:ℝ)/4)
    have hp : 0 < 3*A/Q := by positivity
    have hr : 0 < r := Real.rpow_pos_of_pos hp _
    have fourth (x : ℝ) (hx : 0 ≤ x) : (x^((1:ℝ)/4))^(4:ℕ)=x := by
      simpa only [one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hx (show (4:ℕ) ≠ 0 by decide)
    have hr4 : Q*r^4 = 3*A := by dsimp [r]; rw [fourth _ hp.le]; field_simp [hQ.ne']
    have limit := (scaled_envelope B Q A r hQ hA hr hr4 nonnegative thermal).comp
      (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num))
    have coefficient : 4*Q*r/3 = (4/3:ℝ)*(4*π^4/15)^((1:ℝ)/4)*Q^((3:ℝ)/4) := by
      have h3 : 3*A = 4*π^4/15 := by dsimp [A]; ring
      have hqpow : Q/Q^((1:ℝ)/4)=Q^((3:ℝ)/4) := by
        rw [show (3:ℝ)/4 = 1-1/4 by norm_num,Real.rpow_sub hQ,Real.rpow_one]
      dsimp only [r]; rw [h3,Real.div_rpow (by positivity) hQ.le,←hqpow]; ring
    rw [coefficient] at limit
    apply limit.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have cubic : (s^((1:ℝ)/4))^(3:ℕ) = s^((3:ℝ)/4) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hs.le]; norm_num
    change sInf _ / (s^((1:ℝ)/4))^3 = V s / s^((3:ℝ)/4)
    rw [cubic]; congr 1
    dsimp [V]; congr 1; ext v; constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨t*s,mul_pos ht hs,?_⟩
      rw [fourth _ hs.le]
      change (t*s)*Q + B ((t*s)/s) = Q*s*t + B t
      rw [mul_div_cancel_right₀ _ hs.ne']; ring
    · rintro ⟨β,hβ,rfl⟩
      refine ⟨β/s,div_pos hβ hs,?_⟩
      rw [fourth _ hs.le]; field_simp [hs.ne'] <;> ring
