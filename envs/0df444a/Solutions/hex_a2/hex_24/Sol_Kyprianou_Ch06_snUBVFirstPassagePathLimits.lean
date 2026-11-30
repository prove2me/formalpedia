-- Prove2me | solution 1 for Kyprianou.Ch06.snUBVFirstPassagePathLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:17:52.024583+00:00
-- url     : https://prove2.me/submissions/9e1a0c31-162d-4916-8a08-27854a53dc44

import Theorems.hex_4d.hex_46.Thm_Kyprianou_Ch06_snUBVKilledPassageSmallLevelSlope
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (psi : NNReal → Real) (Phi : NNReal → NNReal)
    (kill drift : NNReal) (ladderJump : Measure NNReal)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hUnboundedVariation : ¬ (sigma2 = 0 ∧
      (∫⁻ y in {y : Real | |y| < 1},
        ENNReal.ofReal |y| ∂nu) < ⊤))
    (hLaplace : ∀ (t lambda : NNReal),
      (∫ omega,
        Real.exp ((lambda : Real) * X t omega) ∂P) =
          Real.exp ((t : Real) * psi lambda))
    (hRightInverse : ∀ a : NNReal,
      psi (Phi a) = (a : Real))
    (hLadderMeasure : ladderJump {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real))
        ∂ladderJump) < ⊤)
    (hLadderExponent : ∀ a : NNReal,
      (Phi a : Real) = (kill : Real) +
        (drift : Real) * (a : Real) +
        (∫⁻ y : NNReal,
          ENNReal.ofReal
            (1 - Real.exp (-(a : Real) * (y : Real)))
          ∂ladderJump).toReal)
    (hPassageTransform : ∀ (a x : NNReal),
      (∫ omega,
        if firstEntranceTime X 0 (Set.Ioi (x : Real)) omega = ⊤
        then (0 : Real)
        else Real.exp (-(a : Real) *
          (↑((firstEntranceTime X 0
             (Set.Ioi (x : Real)) omega).untopD 0) : Real)) ∂P) =
        Real.exp (-(x : Real) * (Phi a : Real)))
    (hDriftZero : drift = 0) :
    (∀ᵐ omega ∂P, ∃ delta : NNReal, 0 < delta ∧
      ∀ x : NNReal, 0 < x → x < delta →
        firstEntranceTime X 0 (Set.Ioi (x : Real)) omega ≠ ⊤) ∧
    (∀ᵐ omega ∂P,
      Tendsto (fun x : NNReal =>
        (firstEntranceTime X 0 (Set.Ioi (x : Real))
          omega).untopD 0 / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ᵐ omega ∂P,
      ∀ M : Real, ∀ delta : NNReal, 0 < delta →
        ∃ t : NNReal, 0 < t ∧ t < delta ∧
          M < X t omega / (t : Real)) ∧
    IsRegularFor P X 0 (Set.Ioi 0) := by
  have hCore := snUBVKilledPassageSmallLevelSlope P X b sigma2 nu psi Phi kill drift ladderJump hX hTriplet hNoPositiveJumps hUnboundedVariation hLaplace hRightInverse hLadderMeasure hLadderExponent hPassageTransform hDriftZero
  obtain ⟨hSurv, hLim⟩ := hCore
  have hNear : ∀ᵐ w ∂P, ∀ M : ℝ, ∀ δ : NNReal, 0 < δ →
      ∃ t : NNReal, 0 < t ∧ t < δ ∧ M < X t w / (t : ℝ) := by
    filter_upwards [hSurv,hLim] with w hS hT
    intro M δ hδ
    obtain ⟨r,hr,hR⟩ := hS
    let C : NNReal := Real.toNNReal (max M 0 + 1)
    have hC : (C : ℝ) = max M 0 + 1 := Real.coe_toNNReal _ (by positivity)
    have hCp : 0 < C := by
      exact_mod_cast (show 0 < (C : ℝ) by rw [hC]; positivity)
    have hCM : M < (C : ℝ) := by rw [hC]; linarith [le_max_left M 0]
    have he : ∀ᶠ x : NNReal in nhdsWithin 0 (Ioi 0),
        (firstEntranceTime X 0 (Ioi (x : ℝ)) w).untopD 0 / x < 1 / C :=
      hT (eventually_lt_nhds (by positivity : (0 : NNReal) < 1 / C))
    have hrEv : ∀ᶠ x : NNReal in nhdsWithin 0 (Ioi 0), x < r :=
      nhdsWithin_le_nhds (eventually_lt_nhds hr)
    have hdEv : ∀ᶠ x : NNReal in nhdsWithin 0 (Ioi 0), x < δ * C :=
      nhdsWithin_le_nhds (eventually_lt_nhds (mul_pos hδ hCp))
    have hxev : ∀ᶠ x : NNReal in nhdsWithin 0 (Ioi 0),
        0 < x ∧ x < r ∧ x < δ * C :=
      eventually_mem_nhdsWithin.and (hrEv.and hdEv)
    obtain ⟨x, hxrate, hx, hxr, hxδ⟩ := (he.and hxev).exists
    have hfin := hR x hx hxr
    let T := firstEntranceTime X 0 (Ioi (x : ℝ)) w
    have hTfin : T ≠ ⊤ := hfin
    have hTlt : T.untopD 0 < x / C := by
      have hh := (div_lt_iff₀ hx).mp hxrate
      simpa [div_eq_mul_inv, mul_comm] using hh
    have hlt : T < ((x / C : NNReal) : WithTop NNReal) := by
      lift T to NNReal using hTfin with z hz
      change z < x / C at hTlt
      exact WithTop.coe_lt_coe.mpr hTlt
    change sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ (0 : ℝ) + X t w ∈ Ioi (x : ℝ)}) < _ at hlt
    obtain ⟨z, hz, hzlt⟩ := sInf_lt_iff.mp hlt
    obtain ⟨t, ht, rfl⟩ := hz
    have htlt : t < x / C := by
      change (t : WithTop NNReal) < ((x / C : NNReal) : WithTop NNReal) at hzlt
      exact WithTop.coe_lt_coe.mp hzlt
    have hxd : x / C < δ := (div_lt_iff₀ hCp).mpr hxδ
    have hxt : (C : ℝ) * (t : ℝ) < (x : ℝ) := by
      have hh := (lt_div_iff₀ hCp).mp htlt
      exact_mod_cast (show C * t < x by simpa [mul_comm] using hh)
    have hxw : (x : ℝ) < X t w := by simpa using ht.2
    refine ⟨t, ht.1, htlt.trans hxd, (lt_div_iff₀ (by exact_mod_cast ht.1)).mpr ?_⟩
    exact (mul_lt_mul_of_pos_right hCM (by exact_mod_cast ht.1)).trans (hxt.trans hxw)
  refine ⟨hSurv, hLim, hNear, ?_⟩
  have hzero : ∀ᵐ w ∂P, firstEntranceTime X 0 (Ioi 0) w = 0 := by
    filter_upwards [hNear] with w hw
    apply le_antisymm _ bot_le
    by_contra! hbad
    have hlt : ∃ δ : NNReal, 0 < δ ∧
        (δ : WithTop NNReal) < firstEntranceTime X 0 (Ioi 0) w := by
      by_cases ht : firstEntranceTime X 0 (Ioi 0) w = ⊤
      · exact ⟨1, by norm_num, by simp [ht]⟩
      · lift firstEntranceTime X 0 (Ioi 0) w to NNReal using ht with z hz
        obtain ⟨δ,hδ,hδz⟩ := exists_between (show (0 : NNReal) < z by
          change (0 : WithTop NNReal) < (z : WithTop NNReal) at hbad
          exact_mod_cast hbad)
        exact ⟨δ,hδ,by exact_mod_cast hδz⟩
    obtain ⟨δ,hδ,hδtau⟩ := hlt
    obtain ⟨t,ht,htδ,hx⟩ := hw 0 δ hδ
    have hx' : 0 < X t w := by simpa using (lt_div_iff₀ (show 0 < (t : ℝ) by exact_mod_cast ht)).mp hx
    have hle : firstEntranceTime X 0 (Ioi 0) w ≤ (t : WithTop NNReal) := by
      apply sInf_le
      exact ⟨t,⟨ht,by simpa using hx'⟩,rfl⟩
    exact (not_lt_of_ge hle) ((show (t : WithTop NNReal) < δ by exact_mod_cast htδ).trans hδtau)
  unfold IsRegularFor
  have hs : {w | firstEntranceTime X 0 (Ioi 0) w = 0} =ᵐ[P] univ := by
    filter_upwards [hzero] with w hw
    change (firstEntranceTime X 0 (Ioi 0) w = 0) = True
    simp [hw]
  rw [measure_congr hs, measure_univ]
