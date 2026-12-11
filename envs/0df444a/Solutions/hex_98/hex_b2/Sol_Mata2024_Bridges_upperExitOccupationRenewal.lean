-- Prove2me | solution 1 for Mata2024.Bridges.upperExitOccupationRenewal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:50.636014+00:00
-- url     : https://prove2.me/submissions/1af305b2-6fb0-4186-9128-33564d495b11

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_00.hex_90.Thm_Mata2024_Bridges_upperOccupationMeasurableVersions
import Theorems.hex_89.hex_86.Thm_Mata2024_Bridges_occupationOuterIntegrable
import Theorems.hex_a0.hex_c7.Thm_Mata2024_Bridges_rawReflectedRewardAllClocks
import Theorems.hex_f7.hex_a4.Thm_Mata2024_Bridges_stoppedFuturePreservesFullPathEvent
import Theorems.hex_37.hex_0f.Thm_Mata2024_Bridges_expectedCompetingExitRewardRestart
import Theorems.hex_4a.hex_6b.Thm_Mata2024_Bridges_shiftedFirstPassagesStopping
import Theorems.hex_48.hex_26.Thm_Mata2024_Bridges_rawShiftedLowerClockContinuity
import Theorems.hex_32.hex_08.Thm_Mata2024_Bridges_rawStrictBelowIgnoresTimeZero
import Theorems.hex_e0.hex_12.Thm_Mata2024_Bridges_upperExitRewardPath
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (α C b x : ℝ) (hα : 0 < α) (hC : 0 ≤ C) (hx : x∈Ioo 0 b)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖ ≤ C) (weak : Bool) :
    let A (z : ℝ) := occupation P α (upper M b z)
      (if weak then weakBelow (upper M b z) 0 else strictBelow (upper M b z) 0) f
    A x = exitOccupation M α b x f+phiUp M α b x*A b := by
  classical
  dsimp only
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let R (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  let U := firstAbove R b
  let D := firstBelow R 0
  let K (z : ℝ) := if weak then weakBelow (upper M b z) 0 else strictBelow (upper M b z) 0
  let O (Y : ℝ≥0→Ω→ℝ) (V : Ω→WithTop ℝ≥0) (ω : Ω) := ∫ t in Ici (0:ℝ),
    if (t.toNNReal:WithTop ℝ≥0)<V ω then Real.exp (-α*t)*f (Y t.toNNReal ω) else 0
  let A := O R (fun ω => min (U ω) (D ω))
  let B := O (upper M b x) (K x)
  let Btop := O (upper M b b) (K b)
  have hb : 0 < b := hx.1.trans hx.2
  obtain ⟨hU,hD⟩ := Mata2024.Bridges.shiftedFirstPassagesStopping M b x
  have hmU : Measurable (fun ω => (U ω : ℝ≥0∞)) := hU.measurable.mono hU.measurableSpace_le le_rfl
  have hmD : Measurable (fun ω => (D ω : ℝ≥0∞)) := hD.measurable.mono hD.measurableSpace_le le_rfl
  obtain ⟨V,Z,S,W,hmV,hmZ,hV,hZ,hSW⟩ := Mata2024.Bridges.upperOccupationMeasurableVersions M hM b hb
  have hI₁ : Integrable A P := Mata2024.Bridges.occupationOuterIntegrable P α hα R
    (fun p => x+V p) (fun ω => min (U ω) (D ω)) (fun ω => min (U ω) (D ω))
    f C hC hf hB (measurable_const.add hmV) (hmU.min hmD)
    (hV.mono (fun _ ho => ⟨fun t => congrArg (fun y => x+y) (ho t).symm,rfl⟩))
  have hI₂ : Integrable B P := by
    obtain ⟨hSm,hWm,hA⟩ := hSW x ⟨hx.1,hx.2.le⟩
    let L (p : Ω×ℝ) := min (x+V p) (b-Z p.2.toNNReal p.1)
    have hLm : Measurable L := (measurable_const.add hmV).min (measurable_const.sub hmZ)
    cases weak
    · exact Mata2024.Bridges.occupationOuterIntegrable P α hα (upper M b x) L _ (S x)
        f C hC hf hB hLm hSm (hA.mono (fun _ h => ⟨h.1,h.2.1⟩))
    · exact Mata2024.Bridges.occupationOuterIntegrable P α hα (upper M b x) L _ (W x)
        f C hC hf hB hLm hWm (hA.mono (fun _ h => ⟨h.1,h.2.2⟩))
  obtain ⟨G,E,hmG,hmE,hE,hG⟩ := Mata2024.Bridges.rawReflectedRewardAllClocks M b α hb f hf weak
  let τ (ω : Ω) : ℝ≥0 := (show ℝ≥0∞ from U ω).toNNReal
  have time (ω : Ω) (ht : U ω ≠ ⊤) : U ω = (τ ω : WithTop ℝ≥0) :=
    (ENNReal.coe_toNNReal ht).symm
  have hShift := Mata2024.Bridges.stoppedFuturePreservesFullPathEvent N U hU τ time E hmE hE
  have hW := (Mata2024.Bridges.rawShiftedLowerClockContinuity M hM x hx.1).mono (fun _ h => h.2)
  have hRaw : ∀ᵐ ω ∂P,
      let s := (U ω).untopD 0
      B ω = A ω+(if U ω<D ω then Noba2021.disc α (U ω) else 0)*
        G (fun t => M.X (s+t) ω-M.X s ω) := by
    filter_upwards [hShift,hW,M.levy.cadlag_ae] with ω hse hwe hc
    let X (t : ℝ≥0) := M.X t ω
    let s := (U ω).untopD 0
    have hx0 : X 0=0 := congrFun M.levy.start_zero ω
    let P' (t : ℝ≥0) := X (s+t)-X s
    have hPc := Noba2021.Bridges.cadlagTimeShift X hc s
    have hRaw' : weakBelow (fun t (_ : Unit) => x+X t) 0 () =
        Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 () := by
      exact hwe.trans (Mata2024.Bridges.rawStrictBelowIgnoresTimeZero M.X ω x 0 (by
        change 0 ≤ x+X 0; rw [hx0,add_zero]; exact hx.1.le))
    have J := Mata2024.Bridges.upperExitRewardPath α C b x hα hC hb ⟨hx.1,hx.2.le⟩ X hc hx0
      f hf hB weak hRaw' G (fun hu => hG P' hPc.1 hPc.2 (hse (ne_top_of_lt hu)))
    let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
    have hK : K x ω = (if weak then weakBelow Y 0 () else strictBelow Y 0 ()) := by
      cases weak <;> rfl
    have hu : U ω=Noba2021.firstAbove (fun t (_ : Unit) => x+X t) b () := rfl
    have hd : D ω=Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 () := rfl
    change B ω = A ω+(if U ω<D ω then Noba2021.disc α (U ω) else 0)*G P'
    dsimp only [B,A,O] 
    simp only [hK,hu,hd]
    convert J using 1
    all_goals
      first
      | rfl
      | apply setIntegral_congr_fun measurableSet_Ici
        intro t ht
        congr 1 <;> try rfl
        all_goals try exact Subsingleton.elim _ _
      | congr 1 <;> try rfl
        all_goals try exact Subsingleton.elim _ _
  have hTop : Btop =ᵐ[P] (fun ω => G (fun t => M.X t ω)) := by
    filter_upwards [hE,M.levy.cadlag_ae] with ω he hc
    let X (t : ℝ≥0) := M.X t ω
    have hx0 : X 0=0 := congrFun M.levy.start_zero ω
    have H (t : ℝ≥0) : 0 ≤ LevyExtrema.SBA.runSup X t :=
      ((Noba2021.Bridges.runningSupForCadlag X hc hx0).2.1 t).2
    have E (t : ℝ≥0) : upper M b b t ω = b-(LevyExtrema.SBA.runSup X t-X t) := by
      simp only [upper,Kyprianou.Ch03.reflectedSup,sub_self,X,max_eq_right (H t)]
    have Q := hG X hc hx0 he
    change Btop ω=G X
    rw [Q]
    dsimp only [Btop,O]
    have hK0 : K b ω = (if weak then weakBelow (upper M b b) 0 ω else strictBelow (upper M b b) 0 ω) := by
      cases weak <;> rfl
    have hK : (if weak then weakBelow (upper M b b) 0 ω else strictBelow (upper M b b) 0 ω) =
      (if weak then weakBelow (fun t (_ : Unit) => b-(LevyExtrema.SBA.runSup X t-X t)) 0 ()
        else strictBelow (fun t (_ : Unit) => b-(LevyExtrema.SBA.runSup X t-X t)) 0 ()) := by
      have hS : strictBelow (upper M b b) 0 ω =
          strictBelow (fun t (_ : Unit) => b-(LevyExtrema.SBA.runSup X t-X t)) 0 () := by
        unfold strictBelow
        simp_rw [E]
      have hW : weakBelow (upper M b b) 0 ω =
          weakBelow (fun t (_ : Unit) => b-(LevyExtrema.SBA.runSup X t-X t)) 0 () := by
        unfold weakBelow
        simp_rw [E]
      cases weak
      · exact hS
      · exact hW
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    dsimp only
    rw [E]
    simp only [hK0,hK]
    congr 1 <;> try rfl
    all_goals try exact Subsingleton.elim _ _
  have J := Mata2024.Bridges.expectedCompetingExitRewardRestart N U D hU hD α hα G hmG A B hI₁ hI₂ hRaw
  rw [← integral_congr_ae hTop] at J
  exact J
