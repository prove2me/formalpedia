-- Prove2me | solution 1 for Noba2021.Bridges.firstMarkCoordinateValueOnSplitPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:10.037626+00:00
-- url     : https://prove2.me/submissions/e13a8cca-2f33-4a53-9670-bfafc5ff9844

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_ff.Thm_Noba2021_Bridges_twoSidedExitBeforeCutoffAgrees
import Theorems.hex_fc.hex_66.Thm_Noba2021_Bridges_firstPositiveJumpClockOfCoreAndMarks
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (Y J : ℝ≥0 → ℝ) (s : ℝ≥0) (hs : 0 < s) (hY : IsCadlag Y)
    (hZ : IsCadlag (fun t => Y t+J t)) (hZ₀ : Y 0+J 0=0)
    (hBefore : ∀ t < s,J t=0) (hMark : 0 < J s)
    (hNo : ∀ t l : ℝ, 0 < t →
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y u.toNNReal) (𝓝[<] t) (𝓝 l) →
        Y t.toNNReal ≤ l)
    (hAt : Tendsto (fun u : ℝ => if u < 0 then 0 else Y u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y s)))
    (q a x : ℝ) (i : Bool) (p : ℝ → ℝ) (G : (ℝ≥0 → ℝ) → WithTop ℝ≥0)
    (hG : ∀ y : ℝ≥0 → ℝ, IsCadlag y → y 0=0 →
      let P (x : ℝ) := if x < 0 then 0 else y x.toNNReal
      (G y : ℝ≥0∞)=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
        {s : ℝ | 0 < s ∧ Function.leftLim P s < P s}))
    (V : (ℝ≥0 → ℝ) → ℝ)
    (hV : ∀ y : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt y (Ici t) t) →
      let u := firstAbove (fun t (_ : Unit) => x+y t) a ()
      let d := firstBelow (fun t (_ : Unit) => x+y t) 0 ()
      let τ := G y
      let K := if i then (if u < d then disc q u else 0)
               else (if d < u then disc q d else 0)
      V y = (if min u d < τ then K else 0)+
        (if τ ≤ min u d then disc q τ else 0)*p (x+y (τ.untopD 0))) :
    let u := firstAbove (fun t (_ : Unit) => x+Y t) a ()
    let d := firstBelow (fun t (_ : Unit) => x+Y t) 0 ()
    let K := if i then (if u < d then disc q u else 0)
             else (if d < u then disc q d else 0)
    V (fun t => Y t+J t) =
      (if min u d < (s:WithTop ℝ≥0) then K else 0)+
      (if (s:WithTop ℝ≥0) ≤ min u d then disc q (s:WithTop ℝ≥0)*p (x+Y s+J s) else 0) := by
  let Z (t : ℝ≥0) := Y t+J t
  have hCut : G Z=(s:WithTop ℝ≥0) := by
    have H := hG Z hZ hZ₀
    exact H.trans (Noba2021.Bridges.firstPositiveJumpClockOfCoreAndMarks Y J s hs hY hBefore hMark hNo hAt)
  let A (t : ℝ≥0) := x+Y t
  let B (t : ℝ≥0) := x+Z t
  let uA := firstAbove (fun t (_ : Unit) => A t) a ()
  let dA := firstBelow (fun t (_ : Unit) => A t) 0 ()
  let uB := firstAbove (fun t (_ : Unit) => B t) a ()
  let dB := firstBelow (fun t (_ : Unit) => B t) 0 ()
  let pay (u d : WithTop ℝ≥0) := if i then (if u < d then disc q u else 0)
    else (if d < u then disc q d else 0)
  have he (t : ℝ≥0) (ht : (t:WithTop ℝ≥0) < (s:WithTop ℝ≥0)) : A t=B t := by
    simp [A,B,Z,hBefore t (WithTop.coe_lt_coe.mp ht)]
  have H := Noba2021.Bridges.twoSidedExitBeforeCutoffAgrees A B a q (s:WithTop ℝ≥0) he
  have HV := hV Z (fun t => (hZ t).1)
  change V Z = (if min uA dA < (s:WithTop ℝ≥0) then pay uA dA else 0)+_
  change V Z = (if min uB dB < G Z then pay uB dB else 0)+
    (if G Z ≤ min uB dB then disc q (G Z) else 0)*p (x+Z ((G Z).untopD 0)) at HV
  rw [hCut,WithTop.untopD_coe] at HV
  rw [HV]
  by_cases hh : min uA dA < (s:WithTop ℝ≥0)
  · have hb : min uB dB < (s:WithTop ℝ≥0) := H.1.mp hh
    have hp : pay uB dB=pay uA dA := by
      cases i
      · exact (H.2 hh).2.symm
      · exact (H.2 hh).1.symm
    rw [if_pos hb,if_pos hh,if_neg hb.not_ge,if_neg hh.not_ge,zero_mul,hp]
  · have hb : ¬min uB dB < (s:WithTop ℝ≥0) := fun h => hh (H.1.mpr h)
    rw [if_neg hb,if_neg hh,if_pos (le_of_not_gt hb),if_pos (le_of_not_gt hh)]
    congr 2
    exact congrArg p (add_assoc x (Y s) (J s)).symm
