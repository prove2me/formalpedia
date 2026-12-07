-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_positive_forward_restart_uses_decoder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:54:04.650488+00:00
-- url     : https://prove2.me/submissions/3d2c3086-0016-4348-8081-bd93b69adec2

import Theorems.hex_f4.hex_06.Thm_Kyprianou_Ch10_LampertiRepair_forward_lamperti_restarts_at_actual_positive_finite_state
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (kill : Ω → Mass) (w : Ω) (s : Time)
    (hm : Measurable (fun r : Time => X.path r w)) :
    let θ := Clock.inverse (Clock.reciprocal X.path w) (s : Mass)
    let τ := Levy.firstStrictNegative X.path w
    let a := θ.toNNReal
    let x := X.path a w
    let V := fun t => X.path a w - X.path (a+t) w
    let F (t : Time) (_ : Unit) := x - V t
    let k := kill w - θ
    (lampertiForward X kill w s ∈ Ioo (0 : Mass) ⊤ ↔
      θ ≠ ⊤ ∧ θ < τ ∧ 0 < x ∧ θ < kill w) ∧
    (lampertiForward X kill w s ∈ Ioo (0 : Mass) ⊤ →
      lampertiForward X kill w s = ENNReal.ofReal x ∧
      ∀ t : Time,
        let C := Clock.inverse (Clock.reciprocal F ()) (t : Mass)
        let l := Levy.firstStrictNegative F ()
        lampertiForward X kill w (s+t) =
          if k ≠ ⊤ ∧ k ≤ C then ⊤
          else if l ≠ ⊤ ∧ l ≤ C then 0
          else if C = ⊤ then ⊤
          else ENNReal.ofReal (F C.toNNReal ())) := by
  let θ := Clock.inverse (Clock.reciprocal X.path w) (s : Mass)
  let τ := Levy.firstStrictNegative X.path w
  let a := θ.toNNReal
  let x := X.path a w
  let V := fun t => X.path a w - X.path (a+t) w
  let F (t : Time) (_ : Unit) := x - V t
  let k := kill w - θ
  have hVal (hf : θ ≠ ⊤) (hn : θ < τ) (hk : θ < kill w) :
      lampertiForward X kill w s = ENNReal.ofReal x := by
    have Hk : ¬ (kill w ≠ ⊤ ∧ kill w ≤ θ) := fun H => hk.not_ge H.2
    have Hτ : ¬ (τ ≠ ⊤ ∧ τ ≤ θ) := fun H => hn.not_ge H.2
    simp [lampertiForward, θ,τ,x,a,Hk,Hτ,hf]
  have hFacts : lampertiForward X kill w s ∈ Ioo (0 : Mass) ⊤ →
      θ ≠ ⊤ ∧ θ < τ ∧ 0 < x ∧ θ < kill w := by
    intro hy
    obtain ⟨b,hb,hk,hτ,hx,_,_⟩ := Kyprianou.Ch10.LampertiRepair.forward_lamperti_restarts_at_actual_positive_finite_state X hX kill w s hm hy
    have he : a = b := by simp [a,θ,hb]
    exact ⟨by rw [show θ = (b : Mass) from hb]; exact ENNReal.coe_ne_top,
      by rw [show θ = (b : Mass) from hb]; exact hτ,by change 0 < X.path a w; rwa [he],
      by rw [show θ = (b : Mass) from hb]; exact hk⟩
  refine ⟨⟨hFacts,?_⟩,?_⟩
  · rintro ⟨hf,hn,hp,hk⟩
    rw [hVal hf hn hk]
    exact ⟨ENNReal.ofReal_pos.mpr hp,ENNReal.ofReal_lt_top⟩
  · intro hAlive
    obtain ⟨hf,hn,hp,hk⟩ := hFacts hAlive
    refine ⟨hVal hf hn hk,?_⟩
    intro t
    obtain ⟨b,hb,_,_,_,_,H⟩ := Kyprianou.Ch10.LampertiRepair.forward_lamperti_restarts_at_actual_positive_finite_state X hX kill w s hm hAlive
    have he : a = b := by simp [a,θ,hb]
    have hA : (a : Mass) = θ := ENNReal.coe_toNNReal hf
    have hF (r : Time) : F r () = X.path (a+r) w := by simp [F,x,V]
    have hClock : Clock.reciprocal F () = Clock.reciprocal (fun r => X.path (a+r)) w := by
      funext r
      simp only [Clock.reciprocal,hF]
    have hCut : Levy.firstStrictNegative F () = Levy.firstStrictNegative (fun r => X.path (a+r)) w := by
      simp only [Levy.firstStrictNegative,hF]
    change lampertiForward X kill w (s+t) =
      (if k ≠ ⊤ ∧ k ≤ Clock.inverse (Clock.reciprocal F ()) (t : Mass) then ⊤
       else if Levy.firstStrictNegative F () ≠ ⊤ ∧
           Levy.firstStrictNegative F () ≤ Clock.inverse (Clock.reciprocal F ()) (t : Mass) then 0
       else if Clock.inverse (Clock.reciprocal F ()) (t : Mass) = ⊤ then ⊤
       else ENNReal.ofReal (F (Clock.inverse (Clock.reciprocal F ()) (t : Mass)).toNNReal ()))
    rw [hClock,hCut,hF,show k = kill w - (a : Mass) by simp only [k,hA],he]
    exact H t
