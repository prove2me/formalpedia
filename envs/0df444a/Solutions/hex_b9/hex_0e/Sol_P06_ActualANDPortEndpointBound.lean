-- Prove2me | solution 1 for P06_ActualANDPortEndpointBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:18:28.550054+00:00
-- url     : https://prove2.me/submissions/2dc79e2d-6a32-42d1-8ecf-b4111d415e4e

import Definitions.hex_84.hex_9c.Def_P06_ActualANDPortEndpointModel
import Theorems.hex_a6.hex_7d.Thm_P06_ActualIncidenceSplitSemantics

noncomputable section

open TreewidthEncoding
open TreewidthEncoding.ActualIncidenceSplit
open ActualPorts

theorem solution : ActualPorts.Statement := by
  classical
  intro V E W C _ _ _ _ source target inputPort outputPort clauses vs cs _ _ hvalid hexact k witness
    hsource houtput htarget hinjective
  let input : (Fin k → Bool) → V → Bool := fun x v =>
    if h : ∃ i, target (witness i) = v then x (Classical.choose h) else true
  have hinputSource (x : Fin k → Bool) (i : Fin k) :
      input x (source (witness i)) = true := by
    have hn : ¬ ∃ j, target (witness j) = source (witness i) := by
      rintro ⟨j, heq⟩
      have hr := htarget j
      rw [heq, hsource i] at hr
      cases hr
    simp [input, hn]
  have hinputTarget (x : Fin k → Bool) (i : Fin k) :
      input x (target (witness i)) = x i := by
    have hex : ∃ j, target (witness j) = target (witness i) := ⟨i, rfl⟩
    have heq : Classical.choose hex = i := hinjective (Classical.choose_spec hex)
    simp [input, hex, heq]
  apply and_projected_endpoint_count_le_separator_bits
    (leftMap vs cs clauses) (rightMap vs cs clauses) (separatorMap vs cs clauses)
    (fun l i => l ⟨inputPort (source (witness i)), hsource i⟩)
    (fun l i => l ⟨outputPort (witness i), houtput i⟩)
    (fun r i => r ⟨inputPort (target (witness i)), htarget i⟩)
  · intro l r hsat
    have hsem := P06_ActualIncidenceSplitSemantics vs cs clauses hvalid l r
    obtain ⟨a, ha, hl, hr⟩ := hsem.mp hsat
    have hand := (hexact (fun v => a (inputPort v)) (fun e => a (outputPort e))).mp
      ⟨a, ha, fun _ => rfl, fun _ => rfl⟩
    funext i
    have hlin := congrFun hl ⟨inputPort (source (witness i)), hsource i⟩
    have hlout := congrFun hl ⟨outputPort (witness i), houtput i⟩
    have hrin := congrFun hr ⟨inputPort (target (witness i)), htarget i⟩
    change a (inputPort (source (witness i))) = _ at hlin
    change a (outputPort (witness i)) = _ at hlout
    change a (inputPort (target (witness i))) = _ at hrin
    rw [← hlin, ← hlout, ← hrin]
    exact hand (witness i)
  · intro x
    obtain ⟨a, ha, hin, _⟩ :=
      (hexact (input x) (fun e => input x (source e) && input x (target e))).mpr
        (fun _ => rfl)
    let l := restrictLeft vs a
    let r := restrictRight vs a
    have hsem := P06_ActualIncidenceSplitSemantics vs cs clauses hvalid l r
    have hs := hsem.mpr ⟨a, ha, rfl, rfl⟩
    refine ⟨l, r, hs, ?_, ?_⟩
    · funext i
      change a (inputPort (source (witness i))) = true
      rw [hin]
      exact hinputSource x i
    · funext i
      change a (inputPort (target (witness i))) = x i
      rw [hin]
      exact hinputTarget x i
  · exact le_rfl

#print axioms solution
