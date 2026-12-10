-- Prove2me | solution 1 for Mata2024.lemma3_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:02:41.905089+00:00
-- url     : https://prove2.me/submissions/f709234c-4efa-4f67-bc0f-298827b771a0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_76.hex_e2.Thm_Mata2024_Bridges_interiorCashValueAnalytic
import Theorems.hex_7e.hex_40.Thm_Mata2024_Bridges_interiorTerminalPayoffDerivative
import Theorems.hex_c2.hex_08.Thm_Mata2024_Bridges_exitOccupationLeftRightSlopeAgreement
import Theorems.hex_c7.hex_2b.Thm_Mata2024_Bridges_interiorExitDiscountContinuous
import Theorems.hex_fa.hex_73.Thm_Mata2024_Bridges_exitOccupationSlopeContinuous
import Theorems.hex_cf.hex_25.Thm_Mata2024_Bridges_barrierTerminalPayoffStartingLipschitz
import Theorems.hex_d7.hex_7c.Thm_Mata2024_Bridges_barrierValueInitialReserveClipping
import Theorems.hex_38.hex_5e.Thm_Mata2024_Bridges_positiveBarrierCashFromUnitMoment
import Theorems.hex_bd.hex_02.Thm_Mata2024_Bridges_zeroBarrierCashFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (b : ℝ) (hb : Eligible M b) :
  let f := fun x => barrierValue M q r β b x w;
    Continuous f ∧
    (∀ x < 0, HasDerivAt f β x) ∧
    (∀ x > b, HasDerivAt f 1 x) ∧
    (∀ x ∈ Ioo 0 b, HasDerivAt f
      (phiUp M (q+r) b x+β*phiDown M (q+r) b x+r*exitOccupation M (q+r) b x (rightSlope w)) x ∧
      exitOccupation M (q+r) b x (rightSlope w) = exitOccupation M (q+r) b x (leftSlope w)) ∧
    ContinuousOn (deriv f) (Ioo 0 b) := by
  dsimp only
  let f (x : ℝ) := barrierValue M q r β b x w
  let α := q+r
  let C := β*α/r
  have hα : 0<α := add_pos hq hr
  have hβ₀ : 0≤β := by linarith
  have hC : 0≤C := div_nonneg (mul_nonneg hβ₀ hα.le) hr.le
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have hb₀ : 0≤b := hb.elim (fun h => h.le) (fun h => h.1.symm.le)
  have hcashes (x : ℝ) : dividendNPV P α (barrier M b x)<⊤ ∧ injectionNPV P α (barrier M b x)<⊤ := by
    rcases hb with hh|⟨he,hBV⟩
    · exact (Mata2024.Bridges.positiveBarrierCashFromUnitMoment P F N hM.1 α hα b x hh).2
    · subst b
      exact (Mata2024.Bridges.zeroBarrierCashFromUnitMoment P F N hM.1 α hα x hBV).2
  let c (x : ℝ) := max 0 (min b x)
  have he (x : ℝ) : f x=f (c x)+max 0 (x-b)-β*max 0 (-x) :=
    Mata2024.Bridges.barrierValueInitialReserveClipping M q r β b x hb w
      (hcashes (c x)).1 (hcashes (c x)).2
  have hCash (hb' : 0<b) := Mata2024.Bridges.interiorCashValueAnalytic M hM α β b hα hβ₀ hb'
  have hin : ContinuousOn f (Icc 0 b) := by
    rcases lt_or_ge 0 b with pp|hh
    · have hL : LipschitzOnWith ⟨C/α,div_nonneg hC hα.le⟩
          (fun y => fullOccupation M α y (barrier M b y) w) (Icc 0 b) := by
        apply LipschitzOnWith.of_dist_le_mul
        intro x hx y hy
        let O (x : ℝ) := fullOccupation M α x (barrier M b x) w
        change |O x-O y|≤(C/α)*|x-y|
        rcases le_total x y with hxy|hyx
        · rw [abs_sub_comm (O x),abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
          have H := Mata2024.Bridges.barrierTerminalPayoffStartingLipschitz M α b x y C
            hα pp hx.1 hxy hy.2 hC w hw.1 hw.2.2.2.1
          exact H.trans_eq (by ring)
        · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
          have H := Mata2024.Bridges.barrierTerminalPayoffStartingLipschitz M α b y x C
            hα pp hy.1 hyx hx.2 hC w hw.1 hw.2.2.2.1
          exact H.trans_eq (by ring)
      exact (hCash pp).1.add (continuousOn_const.mul hL.continuousOn)
    · have hh' : b=0 := le_antisymm hh hb₀
      rw [hh',Icc_self]
      exact (Set.subsingleton_singleton).continuousOn f
  have himg : MapsTo c univ (Icc 0 b) :=
    fun x _ => ⟨le_max_left _ _,max_le hb₀ (min_le_left _ _)⟩
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hglobal : Continuous f := by
    have H : Continuous (fun x => f (c x)) := hin.comp_continuous hcc (fun x => himg (mem_univ x))
    have L : Continuous (fun x : ℝ => max 0 (x-b)) := continuous_const.max (continuous_id.sub continuous_const)
    have R : Continuous (fun x : ℝ => max 0 (-x)) := continuous_const.max continuous_id.neg
    have hF : f=(fun x => f (c x)+max 0 (x-b)-β*max 0 (-x)) := funext he
    rw [hF]
    exact (H.add L).sub (continuous_const.mul R)
  have hLow (x : ℝ) (hx : x<0) : HasDerivAt f β x := by
    have H := ((hasDerivAt_id x).const_mul β).const_add (f 0)
    have H' : HasDerivAt (fun y => f 0+β*y) β x := by simpa only [id_eq,mul_one] using H
    apply H'.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    have h : y<0 := hy
    rw [he y,show c y=0 by simp [c,min_eq_right (h.le.trans hb₀),max_eq_left h.le],
      max_eq_left (sub_nonpos.mpr (h.le.trans hb₀)),max_eq_right (neg_nonneg.mpr h.le)]
    ring
  have hHi (x : ℝ) (hx : b<x) : HasDerivAt f 1 x := by
    have H : HasDerivAt (fun y => f b+(y-b)) 1 x := ((hasDerivAt_id x).sub_const b).const_add (f b)
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have h : b<y := hy
    rw [he y,show c y=b by simp [c,min_eq_left h.le,max_eq_right hb₀],
      max_eq_right (sub_nonneg.mpr h.le),max_eq_left (neg_nonpos.mpr (hb₀.trans h.le))]
    ring
  let d (x : ℝ) := phiUp M α b x+β*phiDown M α b x+r*exitOccupation M α b x (rightSlope w)
  have hInt (x : ℝ) (hx : x∈Ioo 0 b) : HasDerivAt f (d x) x := by
    have H := (hCash (hx.1.trans hx.2)).2 x hx
    have W := Mata2024.Bridges.interiorTerminalPayoffDerivative M hM α b x C hα hx hC
      w hw.1 hw.2.2.1 hw.2.2.2.1
    exact H.add (W.const_mul r)
  refine ⟨hglobal,hLow,hHi,?_,?_⟩
  · intro x hx
    exact ⟨hInt x hx,Mata2024.Bridges.exitOccupationLeftRightSlopeAgreement M hM α b x C
      hα hx.1.le w hw.2.2.1 hw.2.2.2.1⟩
  · have H : ContinuousOn d (Ioo 0 b) := by
      intro x hx
      obtain ⟨A,B⟩ := Mata2024.Bridges.interiorExitDiscountContinuous M hM α b x hα hx
      have W := Mata2024.Bridges.exitOccupationSlopeContinuous M hM α b x C hα hx
        w hw.2.2.1 hw.2.2.2.1
      exact ((A.add (continuousAt_const.mul B)).add (continuousAt_const.mul W)).continuousWithinAt
    exact H.congr (fun x hx => (hInt x hx).deriv)
