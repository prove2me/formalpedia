-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyGlobal_uniformCoMovingLeftEquilibriumConvergence_chi_zero_natural
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:00:56.423853+00:00
-- url     : https://prove2.me/submissions/ec84ce4b-ba44-4686-81f8-d28fd0ebd065

import Definitions.hex_42.hex_c8.Def_Chemotaxis_Paper1_WaveStabilityUpgrade
import Definitions.hex_38.hex_3f.Def_Chemotaxis_Paper1_WholeLineCauchyLeftTailTransfer
import Definitions.hex_3f.hex_e0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityChiZeroKPPFloorNatural
import Definitions.hex_b2.hex_ac.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCoMovingComparisonNatural
import Definitions.hex_36.hex_ae.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGlobalStrictPositivityNatural
import Definitions.hex_4d.hex_f3.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPlateauComparisonNatural
import Mathlib
import Theorems.hex_c9.hex_41.Thm_Chemotaxis_Paper1_leftHalfLine_ge_of_reaction_subsolution
import Theorems.hex_fc.hex_ea.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Ico

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem StrictlyPositiveAtLeft.shift
    {u₀ : ℝ → ℝ} (h : StrictlyPositiveAtLeft u₀) (a : ℝ) :
    StrictlyPositiveAtLeft (fun x => u₀ (x + a)) := by
  rcases h with ⟨δ, hδ, hδle⟩
  refine ⟨δ, hδ, ?_⟩
  exact
    (tendsto_atBot_add_const_right atBot a tendsto_id).eventually hδle
end
end Chemotaxis.Paper1
end

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem chiZeroKPPFloor_hasDerivAt (C L lam t : ℝ) :
    HasDerivAt (chiZeroKPPFloor C L lam)
      (lam * (L - chiZeroKPPFloor C L lam t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp := hlin.exp
  convert (hexp.const_mul (L - C)).const_sub L using 1 <;> (try rfl)
  simp [chiZeroKPPFloor]; ring
theorem chiZeroKPPFloor_le_target
    {C L lam t : ℝ} (hCL : C ≤ L) :
    chiZeroKPPFloor C L lam t ≤ L := by
  unfold chiZeroKPPFloor
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hCL) (Real.exp_nonneg _))
theorem chiZeroKPPFloor_ge_start
    {C L lam t : ℝ} (hCL : C ≤ L) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    C ≤ chiZeroKPPFloor C L lam t := by
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold chiZeroKPPFloor
  have hgap : 0 ≤ L - C := sub_nonneg.mpr hCL
  nlinarith [mul_le_mul_of_nonneg_left hexp hgap]
theorem chiZeroKPPFloor_tendsto_target
    {C L lam : ℝ} (hlam : 0 < lam) :
    Tendsto (chiZeroKPPFloor C L lam) atTop (nhds L) := by
  have hlin : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      tendsto_id.const_mul_atTop hlam
    have hsimpa := tendsto_neg_atTop_atBot.comp hmul
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hconstL : Tendsto (fun _t : ℝ => L) atTop (nhds L) :=
    tendsto_const_nhds
  have hconstGap : Tendsto (fun _t : ℝ => L - C) atTop (nhds (L - C)) :=
    tendsto_const_nhds
  change Tendsto
    (fun t : ℝ => L - (L - C) * Real.exp (-lam * t)) atTop (nhds L)
  simpa using hconstL.sub (hconstGap.mul hexp)
/-- Sufficient scalar condition for the target-capped floor to be a
subsolution of `b' = reactionFun alpha b`. -/
theorem chiZeroKPPFloor_deriv_le_reaction
    {alpha C L lam t : ℝ}
    (halpha : 1 ≤ alpha) (hC : 0 < C) (hCL : C ≤ L) (hL1 : L < 1)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hrate : lam * (L - C) ≤ C * (1 - L ^ alpha)) :
    deriv (chiZeroKPPFloor C L lam) t ≤
      reactionFun alpha (chiZeroKPPFloor C L lam t) := by
  let B := chiZeroKPPFloor C L lam t
  have hBderiv : deriv (chiZeroKPPFloor C L lam) t = lam * (L - B) := by
    simpa [B] using (chiZeroKPPFloor_hasDerivAt C L lam t).deriv
  have hBge : C ≤ B := chiZeroKPPFloor_ge_start hCL hlam ht
  have hBle : B ≤ L := chiZeroKPPFloor_le_target hCL
  have hB0 : 0 ≤ B := hC.le.trans hBge
  have hL0 : 0 ≤ L := hB0.trans hBle
  have halpha0 : 0 ≤ alpha := zero_le_one.trans halpha
  have hpow : B ^ alpha ≤ L ^ alpha :=
    Real.rpow_le_rpow hB0 hBle halpha0
  have hLpow1 : L ^ alpha < 1 := by
    have halphaPos : 0 < alpha := lt_of_lt_of_le zero_lt_one halpha
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow hL0 hL1 halphaPos
  have hgapL : 0 ≤ 1 - L ^ alpha := by linarith
  have hgapB : 0 ≤ 1 - B ^ alpha := by linarith
  have htimeBound : lam * (L - B) ≤ lam * (L - C) := by
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hBge L) hlam
  have hreactionBound : C * (1 - L ^ alpha) ≤ B * (1 - B ^ alpha) := by
    calc
      C * (1 - L ^ alpha) ≤ B * (1 - L ^ alpha) :=
        mul_le_mul_of_nonneg_right hBge hgapL
      _ ≤ B * (1 - B ^ alpha) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1) hB0
  rw [hBderiv]
  unfold reactionFun
  exact htimeBound.trans (hrate.trans hreactionBound)
theorem chiZeroKPPFloorRate_pos
    {alpha C L : ℝ}
    (halpha : 1 ≤ alpha) (hC : 0 < C) (hCL : C < L) (hL1 : L < 1) :
    0 < chiZeroKPPFloorRate alpha C L := by
  have hL0 : 0 ≤ L := hC.le.trans hCL.le
  have halphaPos : 0 < alpha := lt_of_lt_of_le zero_lt_one halpha
  have hLpow1 : L ^ alpha < 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow hL0 hL1 halphaPos
  have hnum : 0 < C * (1 - L ^ alpha) :=
    mul_pos hC (sub_pos.mpr hLpow1)
  have hden : 0 < L - C + 1 := by linarith
  unfold chiZeroKPPFloorRate
  exact div_pos hnum hden
theorem chiZeroKPPFloorRate_mul_gap_le
    {alpha C L : ℝ}
    (halpha : 1 ≤ alpha) (hC : 0 < C) (hCL : C < L) (hL1 : L < 1) :
    chiZeroKPPFloorRate alpha C L * (L - C) ≤
      C * (1 - L ^ alpha) := by
  have hL0 : 0 ≤ L := hC.le.trans hCL.le
  have halphaPos : 0 < alpha := lt_of_lt_of_le zero_lt_one halpha
  have hLpow1 : L ^ alpha < 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow hL0 hL1 halphaPos
  have hgap : 0 < L - C := sub_pos.mpr hCL
  have hden : 0 < L - C + 1 := by linarith
  have hfrac : (L - C) / (L - C + 1) ≤ 1 := by
    exact (div_le_one hden).2 (by linarith)
  unfold chiZeroKPPFloorRate
  calc
    (C * (1 - L ^ alpha) / (L - C + 1)) * (L - C) =
        (C * (1 - L ^ alpha)) * ((L - C) / (L - C + 1)) := by ring
    _ ≤ (C * (1 - L ^ alpha)) * 1 :=
      mul_le_mul_of_nonneg_left hfrac (mul_nonneg hC.le (by linarith))
    _ = C * (1 - L ^ alpha) := mul_one _
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
 lemma interval_constant_integral_fixed
    {a b C : ℝ} (hab : a ≤ b) :
    ∫ _x : ℝ in Set.Icc a b, C = C * (b - a) := by
  simp [hab, mul_comm]
/-- Co-moving weighted `L^2` convergence plus the canonical eventual spatial
modulus implies uniform-in-late-time convergence at each fixed moving
coordinate. -/
theorem eventually_coMovingPath_close_at_fixed_of_weightedL2_of_spatialModulus
    {eta c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (heta : 0 < eta)
    (hweighted : CoMovingWeightedL2Convergence eta c u U)
    (hmod : EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c u) U)
    (z : ℝ) :
    ∀ epsilon > 0, ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      |coMovingPath c u t z - U z| < epsilon := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, Tmod, hmod_event⟩ :=
    hmod (epsilon / 2) (by positivity)
  let r : ℝ := delta / 2
  let C : ℝ := Real.exp (2 * eta * (z - r)) * (epsilon / 2) ^ 2
  let K : ℝ := C * (2 * r)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hrdelta : r < delta := by
    dsimp [r]
    linarith
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hsmall : ∀ᶠ t in atTop,
      coMovingWeightedL2Energy eta c u U t < K :=
    hweighted.2 (Iio_mem_nhds hK)
  obtain ⟨Tenergy, henergy⟩ :=
    eventually_atTop.1 (hweighted.1.and hsmall)
  refine ⟨max Tmod Tenergy, ?_⟩
  intro t ht
  have htmod : Tmod ≤ t := (le_max_left _ _).trans ht
  have htenergy : Tenergy ≤ t := (le_max_right _ _).trans ht
  obtain ⟨hint, hsmall_t⟩ := henergy t htenergy
  by_contra hnot
  have hze : epsilon ≤ |coMovingPath c u t z - U z| :=
    le_of_not_gt hnot
  have hpointwise : ∀ y ∈ Set.Icc (z - r) (z + r),
      C ≤ Real.exp (2 * eta * y) *
        |coMovingPath c u t y - U y| ^ 2 := by
    intro y hy
    have hzy : |z - y| ≤ r := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have hnear := hmod_event t z y htmod (hzy.trans_lt hrdelta)
    have hnear' :
        |(coMovingPath c u t z - U z) -
            (coMovingPath c u t y - U y)| < epsilon / 2 := by
      simpa [movingFrameError] using hnear
    have htriangle :
        |coMovingPath c u t z - U z| ≤
          |(coMovingPath c u t z - U z) -
              (coMovingPath c u t y - U y)| +
            |coMovingPath c u t y - U y| := by
      calc
        |coMovingPath c u t z - U z| =
            |((coMovingPath c u t z - U z) -
                (coMovingPath c u t y - U y)) +
              (coMovingPath c u t y - U y)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hey : epsilon / 2 < |coMovingPath c u t y - U y| := by
      linarith
    have hybase : z - r ≤ y := hy.1
    have hweight :
        Real.exp (2 * eta * (z - r)) ≤ Real.exp (2 * eta * y) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hybase (by positivity)
    have hsquare :
        (epsilon / 2) ^ 2 ≤ |coMovingPath c u t y - U y| ^ 2 := by
      nlinarith [abs_nonneg (coMovingPath c u t y - U y)]
    dsimp [C]
    exact mul_le_mul hweight hsquare (sq_nonneg _) (Real.exp_pos _).le
  have hconst_int :
      IntegrableOn (fun _y : ℝ => C) (Set.Icc (z - r) (z + r)) := by
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hrestricted_int : IntegrableOn
      (fun y : ℝ => Real.exp (2 * eta * y) *
        |coMovingPath c u t y - U y| ^ 2)
      (Set.Icc (z - r) (z + r)) := hint.integrableOn
  have hlower_restricted :
      (∫ _y : ℝ in Set.Icc (z - r) (z + r), C) ≤
        ∫ y : ℝ in Set.Icc (z - r) (z + r),
          Real.exp (2 * eta * y) *
            |coMovingPath c u t y - U y| ^ 2 :=
    MeasureTheory.setIntegral_mono_on hconst_int hrestricted_int
      measurableSet_Icc hpointwise
  have hrestricted_global :
      (∫ y : ℝ in Set.Icc (z - r) (z + r),
          Real.exp (2 * eta * y) *
            |coMovingPath c u t y - U y| ^ 2) ≤
        coMovingWeightedL2Energy eta c u U t := by
    exact MeasureTheory.setIntegral_le_integral hint
      (Eventually.of_forall fun y =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hinterval :
      (∫ _y : ℝ in Set.Icc (z - r) (z + r), C) = K := by
    rw [interval_constant_integral_fixed]
    · dsimp [K]
      ring
    · linarith
  rw [hinterval] at hlower_restricted
  exact (not_lt_of_ge (hlower_restricted.trans hrestricted_global)) hsmall_t
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem WholeLineCauchyCeilingRegime.of_nonpositive
    {p : CMParams} (hχ : p.χ ≤ 0) :
    WholeLineCauchyCeilingRegime p :=
  Or.inl hχ
end Chemotaxis.Paper1
end
end

section
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The target-capped KPP floor remains below a scalar KPP supersolution on
every finite left-half-line slab. -/
theorem leftHalfLine_ge_chiZeroKPPFloor
    {alpha T z₀ c M C L : ℝ} {q : ℝ → ℝ → ℝ}
    (halpha : 1 ≤ alpha) (hT : 0 < T) (hM : 0 ≤ M)
    (hC : 0 < C) (hCL : C < L) (hL1 : L < 1) (hLM : L ≤ M)
    (hcontq : Continuous (fun p : ℝ × ℝ => q p.1 p.2))
    (hqrange : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic z₀,
      q t x ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic z₀, C ≤ q 0 x)
    (hboundary : ∀ t ∈ Set.Icc (0 : ℝ) T, L ≤ q t z₀)
    (htimeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < z₀ →
      deriv (fun s : ℝ => q s x) t ≥
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          c * deriv (fun y : ℝ => q t y) x + reactionFun alpha (q t x)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic z₀,
      chiZeroKPPFloor C L (chiZeroKPPFloorRate alpha C L) t ≤ q t x := by
  let lam : ℝ := chiZeroKPPFloorRate alpha C L
  have hlam : 0 < lam := chiZeroKPPFloorRate_pos halpha hC hCL hL1
  apply leftHalfLine_ge_of_reaction_subsolution
      (b := chiZeroKPPFloor C L lam) halpha hT hM hcontq
  · unfold chiZeroKPPFloor
    fun_prop
  · exact hqrange
  · intro t ht
    constructor
    · exact hC.le.trans
        (chiZeroKPPFloor_ge_start hCL.le hlam.le ht.1)
    · exact (chiZeroKPPFloor_le_target hCL.le).trans hLM
  · simpa [lam] using hinit
  · intro t ht
    exact (chiZeroKPPFloor_le_target hCL.le).trans (hboundary t ht)
  · exact htimeq
  · exact hspace1q
  · exact hspace2q
  · intro t ht
    exact (chiZeroKPPFloor_hasDerivAt C L lam t).differentiableAt.hasDerivAt
  · exact hpdeq
  · intro t ht
    exact chiZeroKPPFloor_deriv_le_reaction halpha hC hCL.le hL1
      hlam.le ht.1.le
      (chiZeroKPPFloorRate_mul_gap_le halpha hC hCL hL1)
/-- A persistent fixed lateral floor `L` and a positive initial floor on the
left half-line force eventual convergence from below to every `L₀ < L`.
Only finite-slab comparison is used; no compactness or global floor enters. -/
theorem eventually_leftHalfLine_ge_of_fixed_boundary_kpp
    {alpha z₀ c M C L₀ L : ℝ} {q : ℝ → ℝ → ℝ}
    (halpha : 1 ≤ alpha) (hM : 0 ≤ M)
    (hC : 0 < C) (hCL : C < L) (hL1 : L < 1) (hLM : L ≤ M)
    (hL₀L : L₀ < L)
    (hcontq : Continuous (fun p : ℝ × ℝ => q p.1 p.2))
    (hqrange : ∀ t, 0 ≤ t → ∀ x ∈ Set.Iic z₀,
      q t x ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic z₀, C ≤ q 0 x)
    (hboundary : ∀ t, 0 ≤ t → L ≤ q t z₀)
    (htimeq : ∀ ⦃t x : ℝ⦄, 0 < t →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, 0 < t →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, 0 < t →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (hpdeq : ∀ ⦃t x : ℝ⦄, 0 < t → x < z₀ →
      deriv (fun s : ℝ => q s x) t ≥
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          c * deriv (fun y : ℝ => q t y) x + reactionFun alpha (q t x)) :
    ∃ S : ℝ, ∀ t, S ≤ t → ∀ x ∈ Set.Iic z₀, L₀ < q t x := by
  let lam : ℝ := chiZeroKPPFloorRate alpha C L
  have hlam : 0 < lam := chiZeroKPPFloorRate_pos halpha hC hCL hL1
  have htend : Tendsto (chiZeroKPPFloor C L lam) atTop (nhds L) :=
    chiZeroKPPFloor_tendsto_target hlam
  have hIoi : Set.Ioi L₀ ∈ nhds L := Ioi_mem_nhds hL₀L
  obtain ⟨S, hfloor⟩ := eventually_atTop.1 (htend.eventually hIoi)
  refine ⟨max S 0, ?_⟩
  intro t ht x hx
  have ht0 : 0 ≤ t := (le_max_right S 0).trans ht
  have hSt : S ≤ t := (le_max_left S 0).trans ht
  have hT : 0 < t + 1 := by linarith
  have hcomp := leftHalfLine_ge_chiZeroKPPFloor
    (T := t + 1) (q := q) halpha hT hM hC hCL hL1 hLM hcontq
    (fun s hs y hy => hqrange s hs.1 y hy) hinit
    (fun s hs => hboundary s hs.1)
    (fun _s _y hs => htimeq hs.1)
    (fun _s _y hs => hspace1q hs.1)
    (fun _s _y hs => hspace2q hs.1)
    (fun _s _y hs hy => hpdeq hs.1 hy)
  exact (hfloor t hSt).trans_le
    (hcomp t ⟨ht0, by linarith⟩ x hx)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- An arbitrary admissible constant ceiling is preserved by every recursive
datum and every canonical segment.  The larger construction clamp is supplied
independently by `wholeLineCauchyGlobalDatum_segment_bounds`. -/
theorem wholeLineCauchyGlobalDatum_segment_le_ceiling
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC1 : 1 ≤ C)
    (hmargin : 1 + max p.χ 0 * C ^ (p.m + p.γ - 1) ≤ C ^ p.α)
    (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ n,
      (∀ x, (wholeLineCauchyGlobalDatum p u₀ n).1 x ≤ C) ∧
      (∀ z x, (wholeLineCauchyGlobalSegment p u₀ n z).1 x ≤ C) := by
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ 0).1 x ≤ C := by
        simpa [wholeLineCauchyGlobalDatum] using hinit
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_stable_ceiling_Icc
        p hregime (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ 0)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        hC1 hmargin hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ 0) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
  | succ n ih =>
      let δ := wholeLineCauchyGlobalStep p u₀
      let zδ : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
        ⟨δ, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp [δ, wholeLineCauchyGlobalStep]
            linarith [wholeLineCauchyGlobalSegmentTime_pos p u₀]⟩
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ (n + 1)).1 x ≤ C := by
        intro x
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_stable_ceiling_Icc
        p hregime (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ (n + 1))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        hC1 hmargin hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- The glued canonical solution inherits any admissible constant ceiling. -/
theorem wholeLineCauchyGlobal_le_ceiling
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC1 : 1 ≤ C)
    (hmargin : 1 + max p.χ 0 * C ^ (p.m + p.γ - 1) ≤ C ^ p.α)
    (hinit : ∀ x, u₀.1 x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ C := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_le_ceiling
      p hregime u₀ hu₀ C hC1 hmargin hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  change (wholeLineCauchyGlobalBUC p u₀ t).1 x ≤ C
  rw [heq']
  exact hbound
/-- Proposition 1.1, equation (1.8), for the canonical solution in the
nonpositive-sensitivity branch. -/
theorem wholeLineCauchyGlobal_le_max_one_of_chi_nonpos
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (M : ℝ) (hinit : ∀ x, u₀.1 x ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ max 1 M := by
  let C : ℝ := max 1 M
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hmargin :
      1 + max p.χ 0 * C ^ (p.m + p.γ - 1) ≤ C ^ p.α := by
    have hpow : 1 ≤ C ^ p.α :=
      Real.one_le_rpow hC1 (zero_le_one.trans p.hα)
    simpa [max_eq_right hχ] using hpow
  apply wholeLineCauchyGlobal_le_ceiling p
    (WholeLineCauchyCeilingRegime.of_nonpositive hχ)
    u₀ hu₀ C hC1 hmargin
  · intro y
    exact (hinit y).trans (le_max_right _ _)
  · exact ht
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyExpCeiling_zero (C : ℝ) :
    wholeLineCauchyExpCeiling C 0 = C := by
  simp [wholeLineCauchyExpCeiling]
theorem wholeLineCauchyExpCeiling_one_le
    {C t : ℝ} (hC : 1 ≤ C) :
    1 ≤ wholeLineCauchyExpCeiling C t := by
  unfold wholeLineCauchyExpCeiling
  have hmul : 0 ≤ (C - 1) * Real.exp (-t) :=
    mul_nonneg (sub_nonneg.mpr hC) (Real.exp_nonneg _)
  linarith
theorem wholeLineCauchyExpCeiling_restart (C a s : ℝ) :
    wholeLineCauchyExpCeiling (wholeLineCauchyExpCeiling C a) s =
      wholeLineCauchyExpCeiling C (a + s) := by
  unfold wholeLineCauchyExpCeiling
  rw [Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_add]
  field_simp
  ring
/-- Time continuity passes the moving ceiling to the closed construction
endpoint. -/
theorem wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc
    (p : CMParams) (hχ : p.χ ≤ 0)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : 1 ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyExpCeiling C t := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  have hIco := wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Ico
    p hχ hM hT u₀ hsmall hstrip hC hinit
  have hjoint : Continuous (fun q : ℝ × ℝ =>
      (wholeLineBUCTrajectoryExtend hT.le U q.1).1 q.2) := by
    have hmap : Continuous
        (fun q : ℝ × ℝ => (Set.projIcc 0 T hT.le q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (wholeLineBUCTrajectory_jointContinuous U).comp hmap
  intro t ht x
  by_cases htT : t < T
  · simpa [U] using hIco t ⟨ht.1, htT⟩ x
  have hteq : t = T := by linarith [ht.2]
  subst t
  let f : ℝ → ℝ := fun s =>
    (wholeLineBUCTrajectoryExtend hT.le U s).1 x -
      wholeLineCauchyExpCeiling C s
  have hfcont : Continuous f := by
    have hucont : Continuous (fun s =>
        (wholeLineBUCTrajectoryExtend hT.le U s).1 x) :=
      hjoint.comp (continuous_id.prodMk continuous_const)
    have hbcont : Continuous (wholeLineCauchyExpCeiling C) := by
      unfold wholeLineCauchyExpCeiling
      fun_prop
    exact hucont.sub hbcont
  have hlim : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    hfcont.continuousAt.tendsto.mono_left inf_le_left
  have hleft : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have hposNhds : ∀ᶠ s in 𝓝 T, 0 < s := Ioi_mem_nhds hT
  have hpos : ∀ᶠ s in 𝓝[<] T, 0 < s :=
    hposNhds.filter_mono inf_le_left
  have hbound : ∀ᶠ s in 𝓝[<] T, f s ∈ Set.Iic 0 := by
    filter_upwards [hleft, hpos] with s hsT hs0
    exact sub_nonpos.mpr (by
      simpa [U] using hIco s ⟨hs0.le, hsT⟩ x)
  have hfT : f T ≤ 0 := Set.mem_Iic.mp
    (isClosed_Iic.mem_of_tendsto hlim hbound)
  have hfinal := sub_nonpos.mp hfT
  simpa [f, U] using hfinal
theorem wholeLineCauchyStepExpCeiling_one_le
    (p : CMParams) (u₀ : WholeLineBUC) {C : ℝ} (hC : 1 ≤ C) (n : ℕ) :
    1 ≤ wholeLineCauchyStepExpCeiling p u₀ C n :=
  wholeLineCauchyExpCeiling_one_le hC
theorem wholeLineCauchyStepExpCeiling_succ
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) :
    wholeLineCauchyExpCeiling
        (wholeLineCauchyStepExpCeiling p u₀ C n)
        (wholeLineCauchyGlobalStep p u₀) =
      wholeLineCauchyStepExpCeiling p u₀ C (n + 1) := by
  rw [wholeLineCauchyStepExpCeiling, wholeLineCauchyExpCeiling_restart]
  unfold wholeLineCauchyStepExpCeiling
  congr 1
  norm_num [Nat.cast_add, Nat.cast_one]
  ring
/-- The exponential ceiling is propagated through every recursive restart
datum and every complete canonical segment. -/
theorem wholeLineCauchyGlobalDatum_segment_le_expCeiling
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : 1 ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ n,
      (∀ x, (wholeLineCauchyGlobalDatum p u₀ n).1 x ≤
        wholeLineCauchyStepExpCeiling p u₀ C n) ∧
      (∀ z x, (wholeLineCauchyGlobalSegment p u₀ n z).1 x ≤
        wholeLineCauchyExpCeiling
          (wholeLineCauchyStepExpCeiling p u₀ C n) z.1) := by
  let hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hχ
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ 0).1 x ≤
            wholeLineCauchyStepExpCeiling p u₀ C 0 := by
        intro x
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyStepExpCeiling,
          wholeLineCauchyExpCeiling_zero] using
          hinit x
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc
        p hχ (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ 0)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepExpCeiling_one_le p u₀ hC 0) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ 0) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
  | succ n ih =>
      let δ := wholeLineCauchyGlobalStep p u₀
      let zδ : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
        ⟨δ, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp [δ, wholeLineCauchyGlobalStep]
            linarith [wholeLineCauchyGlobalSegmentTime_pos p u₀]⟩
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ (n + 1)).1 x ≤
            wholeLineCauchyStepExpCeiling p u₀ C (n + 1) := by
        intro x
        rw [← wholeLineCauchyStepExpCeiling_succ p u₀ C n]
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc
        p hχ (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ (n + 1))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepExpCeiling_one_le p u₀ hC (n + 1)) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- Quantitative global decay of the canonical solution toward the carrying
capacity ceiling `1`. -/
theorem wholeLineCauchyGlobal_le_expCeiling_of_chi_nonpos
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : 1 ≤ C) (hinit : ∀ x, u₀.1 x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ wholeLineCauchyExpCeiling C t := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let δ := wholeLineCauchyGlobalStep p u₀
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_le_expCeiling
      p hχ u₀ hu₀ C hC hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  have hrestart := wholeLineCauchyExpCeiling_restart C
    ((n : ℝ) * δ) q
  change (wholeLineCauchyGlobalBUC p u₀ t).1 x ≤
    wholeLineCauchyExpCeiling C t
  rw [heq']
  calc
    (wholeLineCauchyGlobalSegment p u₀ n z).1 x
        ≤ wholeLineCauchyExpCeiling
            (wholeLineCauchyStepExpCeiling p u₀ C n) q := hbound
    _ = wholeLineCauchyExpCeiling C (((n : ℝ) * δ) + q) := by
      simpa [wholeLineCauchyStepExpCeiling, δ] using hrestart
    _ = wholeLineCauchyExpCeiling C t := by
      congr 1
      dsimp [q, n, δ, wholeLineCauchyGlobalLocalTime]
      ring
theorem wholeLineCauchyGlobal_uniformLimsupLe_one_of_chi_nonpos
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x) :
    UniformLimsupLe (wholeLineCauchyGlobalU p u₀) 1 := by
  let C : ℝ := max 1 ‖u₀‖
  have hC : 1 ≤ C := le_max_left _ _
  have hinit : ∀ x, u₀.1 x ≤ C := by
    intro x
    exact (WholeLineBUC.apply_le_norm u₀ x).trans (le_max_right _ _)
  have hdecay : Tendsto (fun t : ℝ =>
      (C - 1) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  intro ε hε
  have hepsNhds : Set.Iio ε ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
  have hsmall : ∀ᶠ t : ℝ in atTop, (C - 1) * Real.exp (-t) < ε :=
    hdecay.eventually hepsNhds
  filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with t htε ht0
  intro x
  have hbound := wholeLineCauchyGlobal_le_expCeiling_of_chi_nonpos
    p hχ u₀ hu₀ C hC hinit ht0 x
  dsimp [wholeLineCauchyExpCeiling] at hbound
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- One-sided uniform positivity, pointwise strict positivity, and
continuity give a positive floor on every prescribed left half-line. -/
theorem exists_pos_floor_Iic_of_continuous_pos_of_strictlyPositiveAtLeft
    {f : ℝ → ℝ} (hcont : Continuous f) (hpos : ∀ x, 0 < f x)
    (hleft : StrictlyPositiveAtLeft f) (z₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Iic z₀, C ≤ f x := by
  rcases hleft with ⟨delta, hdelta, hdeltaEv⟩
  rcases eventually_atBot.1 hdeltaEv with ⟨A, hA⟩
  by_cases hzA : z₀ ≤ A
  · exact ⟨delta, hdelta, fun x hx => hA x (hx.trans hzA)⟩
  · have hAz : A ≤ z₀ := le_of_not_ge hzA
    obtain ⟨d, hd, hdle⟩ := isCompact_Icc.exists_forall_le'
      hcont.continuousOn (fun x _hx => hpos x)
    let C : ℝ := min delta d
    refine ⟨C, lt_min hdelta hd, ?_⟩
    intro x hx
    by_cases hxA : x ≤ A
    · exact (min_le_left delta d).trans (hA x hxA)
    · have hAx : A ≤ x := le_of_not_ge hxA
      exact (min_le_right delta d).trans (hdle x ⟨hAx, hx⟩)
/-- The canonical glued orbit preserves `StrictlyPositiveAtLeft` on every
nonnegative physical-time slice. -/
theorem wholeLineCauchyGlobal_strictlyPositiveAtLeft_of_posAtBot
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    {t : ℝ} (ht : 0 ≤ t) :
    StrictlyPositiveAtLeft (wholeLineCauchyGlobalU p u₀ t) := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hsegment :=
    (wholeLineCauchyGlobalDatum_segment_pos_and_left_of_posAtBot
      p hregime u₀ hu₀ hleft n).2.2 z
  have heq : wholeLineCauchyGlobalU p u₀ t =
      fun x => (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    funext x
    have hx := congrArg (fun w : WholeLineBUC => w.1 x)
      (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
    simpa [wholeLineCauchyGlobalU, n, q, z] using hx
  rw [heq]
  exact hsegment
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem solution
    (p : CMParams) (hchi : p.χ = 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    {c eta : ℝ} {U V : ℝ → ℝ}
    (heta : 0 < eta) (hTW : IsTravelingWave p c U V)
    (hweighted : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) U)
    (hmod : EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U) :
    UniformCoMovingLeftEquilibriumConvergence c
      (wholeLineCauchyGlobalU p u₀) := by
  let hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hchi.le
  intro epsilon hepsilon
  let e : ℝ := min (epsilon / 4) (1 / 4)
  let L₀ : ℝ := 1 - 2 * e
  let L : ℝ := 1 - e
  have he : 0 < e := by
    dsimp [e]
    exact lt_min (by positivity) (by norm_num)
  have he_eps : e ≤ epsilon / 4 := by
    dsimp [e]
    exact min_le_left _ _
  have he_quarter : e ≤ 1 / 4 := by
    dsimp [e]
    exact min_le_right _ _
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hL₀L : L₀ < L := by dsimp [L₀, L]; linarith
  have hL1 : L < 1 := by dsimp [L]; linarith
  have hUevent : ∀ᶠ z in atBot, 1 - e / 2 < U z := by
    have hnhds : Set.Ioi (1 - e / 2) ∈ nhds (1 : ℝ) :=
      Ioi_mem_nhds (by linarith)
    exact hTW.lim_neg_inf.1 hnhds
  rcases eventually_atBot.1 hUevent with ⟨z₀, hUz₀⟩
  obtain ⟨Tb, hboundaryClose⟩ :=
    eventually_coMovingPath_close_at_fixed_of_weightedL2_of_spatialModulus
      heta hweighted hmod z₀ (e / 2) (by positivity)
  let t₀ : ℝ := max Tb 1
  have ht₀ : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right Tb 1)
  let M : ℝ := max 1 ‖u₀‖
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left 1 ‖u₀‖)
  have hLM : L ≤ M := by
    exact (le_of_lt hL1).trans (le_max_left 1 ‖u₀‖)
  let q : ℝ → ℝ → ℝ := fun s x =>
    wholeLineCauchyGlobalU p u₀ (t₀ + max s 0)
      (x + c * (t₀ + max s 0))
  have hqcont : Continuous (fun r : ℝ × ℝ => q r.1 r.2) := by
    rw [continuous_iff_continuousAt]
    intro r
    have hphys : 0 < t₀ + max r.1 0 := by
      have : 0 ≤ max r.1 0 := le_max_right _ _
      linarith
    have hbase := wholeLineCauchyGlobalU_joint_hasFDerivAt_positive
      p hregime u₀ hu₀ hphys
        (x := r.2 + c * (t₀ + max r.1 0))
    have hmap : ContinuousAt
        (fun a : ℝ × ℝ =>
          (t₀ + max a.1 0, a.2 + c * (t₀ + max a.1 0))) r := by
      fun_prop
    simpa [q, Function.comp_def] using
      hbase.continuousAt.comp
        (f := fun a : ℝ × ℝ =>
          (t₀ + max a.1 0, a.2 + c * (t₀ + max a.1 0))) hmap
  have hqrange : ∀ s, 0 ≤ s → ∀ x ∈ Set.Iic z₀,
      q s x ∈ Set.Icc (0 : ℝ) M := by
    intro s hs x _hx
    have hphys : 0 ≤ t₀ + s := by linarith
    have hphysPos : 0 < t₀ + s := by linarith
    constructor
    · simpa [q, max_eq_left hs] using
        wholeLineCauchyGlobal_nonnegative p hregime u₀ hu₀ hphys
          (x + c * (t₀ + s))
    · simpa [q, M, max_eq_left hs] using
        wholeLineCauchyGlobal_le_max_one_of_chi_nonpos
          p hchi.le u₀ hu₀ ‖u₀‖
          (fun y => WholeLineBUC.apply_le_norm u₀ y) hphys
          (x + c * (t₀ + s))
  have hsliceLeft : StrictlyPositiveAtLeft (q 0) := by
    have hphysical := wholeLineCauchyGlobal_strictlyPositiveAtLeft_of_posAtBot
      p hregime u₀ hu₀ hleft ht₀.le
    simpa [q, max_eq_right (le_refl (0 : ℝ)), coMovingPath] using
      hphysical.shift (c * t₀)
  have hsliceCont : Continuous (q 0) := by
    have hC2 := wholeLineCauchyGlobal_coMovingRestart_contDiff_two
      p hregime u₀ hu₀ c t₀ (t := 0) (by simpa using ht₀)
    simpa [q, max_eq_right (le_refl (0 : ℝ))] using hC2.continuous
  have hslicePos : ∀ x, 0 < q 0 x := by
    intro x
    simpa [q, max_eq_right (le_refl (0 : ℝ))] using
      wholeLineCauchyGlobal_pos_of_posAtBot
        p hregime u₀ hu₀ hleft ht₀ (x + c * t₀)
  obtain ⟨Cbase, hCbase, hCbaseFloor⟩ :=
    exists_pos_floor_Iic_of_continuous_pos_of_strictlyPositiveAtLeft
      hsliceCont hslicePos hsliceLeft z₀
  let C : ℝ := min (Cbase / 2) (L / 2)
  have hC : 0 < C := by
    dsimp [C]
    exact lt_min (by positivity) (by positivity)
  have hCL : C < L := by
    have hCle : C ≤ L / 2 := by dsimp [C]; exact min_le_right _ _
    linarith
  have hinit : ∀ x ∈ Set.Iic z₀, C ≤ q 0 x := by
    intro x hx
    exact (min_le_left (Cbase / 2) (L / 2)).trans
      ((half_le_self hCbase.le).trans (hCbaseFloor x hx))
  have hboundary : ∀ s, 0 ≤ s → L ≤ q s z₀ := by
    intro s hs
    have htime : Tb ≤ t₀ + s := by
      exact (le_max_left Tb 1).trans (by linarith)
    have hclose := hboundaryClose (t₀ + s) htime
    have hUlower := hUz₀ z₀ le_rfl
    have hdiffLower : -(e / 2) <
        coMovingPath c (wholeLineCauchyGlobalU p u₀) (t₀ + s) z₀ - U z₀ :=
      (neg_lt_of_abs_lt hclose)
    change -(e / 2) <
      wholeLineCauchyGlobalU p u₀ (t₀ + s)
          (z₀ + c * (t₀ + s)) - U z₀ at hdiffLower
    have hraw : 1 - e ≤
        wholeLineCauchyGlobalU p u₀ (t₀ + s)
          (z₀ + c * (t₀ + s)) := by
      linarith
    simpa [L, q, max_eq_left hs] using hraw
  have htimeOp : ∀ ⦃s x : ℝ⦄, 0 < s →
      HasDerivAt (fun r : ℝ => q r x)
        (paperWaveOperator p c (q s) (q s) x) s := by
    intro s x hs
    have hphysical : 0 < t₀ + s := by linarith
    have hraw :=
      wholeLineCauchyGlobal_coMovingRestart_hasDerivAt_paperWaveOperator
        p hregime u₀ hu₀ c t₀ hphysical x
    have hev : (fun r : ℝ => q r x) =ᶠ[nhds s]
        fun r => wholeLineCauchyGlobalU p u₀ (t₀ + r)
          (x + c * (t₀ + r)) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      change 0 < r at hr
      simp [q, max_eq_left hr.le]
    have hcongr := hraw.congr_of_eventuallyEq hev
    simpa [q, max_eq_left hs.le] using hcongr
  have htimeq : ∀ ⦃s x : ℝ⦄, 0 < s →
      HasDerivAt (fun r : ℝ => q r x)
        (deriv (fun r : ℝ => q r x) s) s := by
    intro s x hs
    exact (htimeOp hs).differentiableAt.hasDerivAt
  have hsliceC2 : ∀ ⦃s : ℝ⦄, 0 < s → ContDiff ℝ 2 (q s) := by
    intro s hs
    have hphysical : 0 < t₀ + s := by linarith
    simpa [q, max_eq_left hs.le] using
      wholeLineCauchyGlobal_coMovingRestart_contDiff_two
        p hregime u₀ hu₀ c t₀ hphysical
  have hspace1q : ∀ ⦃s x : ℝ⦄, 0 < s →
      HasDerivAt (fun y : ℝ => q s y)
        (deriv (fun y : ℝ => q s y) x) x := by
    intro s x hs
    exact ((hsliceC2 hs).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hspace2q : ∀ ⦃s x : ℝ⦄, 0 < s →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q s z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q s z) y) x) x := by
    intro s x hs
    exact (hsliceC2 hs).differentiable_deriv_two.differentiableAt.hasDerivAt
  have hpdeq : ∀ ⦃s x : ℝ⦄, 0 < s → x < z₀ →
      deriv (fun r : ℝ => q r x) s ≥
        deriv (fun y : ℝ => deriv (fun z : ℝ => q s z) y) x +
          c * deriv (fun y : ℝ => q s y) x + reactionFun p.α (q s x) := by
    intro s x hs _hx
    have ht := (htimeOp (s := s) (x := x) hs).deriv
    have hiter : iteratedDeriv 2 (q s) x =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q s z) y) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    rw [ht]
    unfold paperWaveOperator reactionFun
    rw [hchi, hiter]
    ring_nf
    exact le_rfl
  obtain ⟨S, hfloor⟩ := eventually_leftHalfLine_ge_of_fixed_boundary_kpp
    p.hα hM hC hCL hL1 hLM hL₀L hqcont hqrange hinit hboundary
      htimeq hspace1q hspace2q hpdeq
  let S₀ : ℝ := max S 0
  have hS₀_nonneg : 0 ≤ S₀ := by
    dsimp [S₀]
    exact le_max_right S 0
  have hS_le : S ≤ S₀ := by
    dsimp [S₀]
    exact le_max_left S 0
  obtain ⟨Tup, hupper⟩ := eventually_atTop.1
    (wholeLineCauchyGlobal_uniformLimsupLe_one_of_chi_nonpos
      p hchi.le u₀ hu₀ e he)
  refine ⟨max 0 (-z₀), max (t₀ + S₀) Tup, ?_⟩
  intro t z ht _hz
  have htKPP : S ≤ t - t₀ := by
    have hS₀t : S₀ ≤ t - t₀ := by
      have := (le_max_left (t₀ + S₀) Tup).trans ht
      linarith
    exact hS_le.trans hS₀t
  have hrel0 : 0 ≤ t - t₀ := by
    have := (le_max_left (t₀ + S₀) Tup).trans ht
    linarith
  have hcut : -max 0 (-z₀) ≤ z₀ := by
    simpa using neg_le_neg (le_max_right (0 : ℝ) (-z₀))
  have hlower := hfloor (t - t₀) htKPP z
    (Set.mem_Iic.mpr (_hz.trans hcut))
  have huLower : 1 - 2 * e <
      wholeLineCauchyGlobalU p u₀ t (z + c * t) := by
    simpa [q, L₀, max_eq_left hrel0, coMovingPath] using hlower
  have htUpper : Tup ≤ t := (le_max_right (t₀ + S₀) Tup).trans ht
  have huUpper := hupper t htUpper (z + c * t)
  have habs :
      |wholeLineCauchyGlobalU p u₀ t (z + c * t) - 1| < epsilon := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [coMovingPath] using habs
