-- Prove2me | solution 1 for realRayLadderBernsteinTripletExistsForCompatibleClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:27:39.437135+00:00
-- url     : https://prove2.me/submissions/52ed5fa8-af39-4f1a-8533-d766fa028c9e

import Theorems.hex_d8.hex_70.Thm_actualLadderHeightHasGenuineKilledStoppedModelV1
import Theorems.hex_cc.hex_af.Thm_killedHeightLaplaceRateTransfersThroughStoppedPathLawV1
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b)) :
    ∃ (η d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ),
      IsKilledLaplaceTriplet η d Pi Φ ∧
      ∀ q : ℝ, 0 ≤ q → κ 0 (q:ℂ) = ((Φ q):ℂ) := by
  classical
  let Y (t : NNReal) (w : Ω) := runningMaximum X ((inverseLocalTime L t w).untopD 0) w
  let H (t : NNReal) (w : Ω) := (Y t w).toNNReal
  let D (w : Ω) := sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ)
  let W := WithTop NNReal × (NNReal → WithTop NNReal)
  let K (w : Ω) : W := (D w,fun t => if (t : WithTop NNReal) < D w then (H t w : WithTop NNReal) else ⊤)
  obtain ⟨hKm,Ω',m',Q,hQ,G,E,η,d,Pi,Φ,hKilled,hTrip,hLap,hZero,hRight,hK'm,hLaw⟩ :=
    actualLadderHeightHasGenuineKilledStoppedModelV1 P X F L hX hL hC hA hI
  letI : MeasurableSpace Ω' := m'
  letI : IsProbabilityMeasure Q := hQ
  let K' (w : Ω') : W := (E w,fun t => if (t : WithTop NNReal) < E w then (G t w : WithTop NNReal) else ⊤)
  change Measurable K at hKm
  change Measurable K' at hK'm
  change P.map K = Q.map K' at hLaw
  have hFin (r : NNReal) (w : Ω) : (r : WithTop NNReal) < D w ↔ inverseLocalTime L r w ≠ ⊤ := by
    constructor
    · intro hr
      obtain ⟨_,⟨u,_,rfl⟩,hu⟩ := lt_sSup_iff.mp hr
      exact ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le (show (u : WithTop NNReal) ∈
        ((fun t : NNReal => (t : WithTop NNReal)) '' {t | r < L t w}) from ⟨u,WithTop.coe_lt_coe.mp hu,rfl⟩))
    · intro h
      obtain ⟨_,⟨u,hu,rfl⟩,_⟩ := sInf_lt_iff.mp (lt_top_iff_ne_top.mpr h)
      exact (WithTop.coe_lt_coe.mpr hu).trans_le (le_sSup ⟨u,mem_univ _,rfl⟩)
  have hHY : ∀ᵐ w ∂P, ∀ t, (H t w : ℝ) = Y t w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hPath t
    let v := (inverseLocalTime L t w).untopD 0
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hPath r).1)
      (fun r => by
        rcases (hPath r).2 with hr | hr
        · subst r; exact ⟨X 0 w,by simp⟩
        · exact hr) v
    have hB : BddAbove ((fun u => X u w) '' Icc 0 v) :=
      ⟨b,fun y ⟨u,hu,e⟩ => e ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    apply Real.coe_toNNReal
    rw [← h0]
    exact le_csSup hB ⟨0,⟨le_rfl,bot_le⟩,rfl⟩
  have hActRate (q : ℝ) (hq : 0 ≤ q) :
      (∫ w, if ((1 : NNReal) : WithTop NNReal) < D w then Real.exp (-q*(H 1 w : ℝ)) else 0 ∂P) =
      Real.exp (-(κ 0 (q:ℂ)).re) := by
    have h := actualKilledHeightComplexLawRealRay P X L (κ 0) (by
      intro t b hb
      simpa using hκ 0 b (by simp) hb t)
    apply Eq.trans _ (by simpa using (h q hq).2 1)
    apply integral_congr_ae
    filter_upwards [hHY] with w hw
    by_cases hd : ((1 : NNReal) : WithTop NNReal) < D w
    · have ht := (hFin 1 w).mp hd
      simp only [hd,if_true,ht,if_false,hw,Y,neg_mul]
    · have ht : inverseLocalTime L 1 w = ⊤ := not_not.mp (fun e => hd ((hFin 1 w).mpr e))
      simp only [hd,if_false,ht,if_true]
  have hEq := killedHeightLaplaceRateTransfersThroughStoppedPathLawV1 P Q H G D E η d Pi Φ
    (fun q => (κ 0 (q : ℂ)).re) hKilled hTrip hLap hActRate hKm hK'm hLaw
  refine ⟨η,d,Pi,Φ,hTrip,?_⟩
  intro q hq
  have hReal := actualKilledHeightComplexLawRealRay P X L (κ 0) (by
    intro t b hb
    simpa using hκ 0 b (by simp) hb t)
  rw [(hReal q hq).1,hEq q hq]
