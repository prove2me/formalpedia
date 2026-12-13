-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finiteJumpRefractionExists
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:51:17.312149+00:00
-- url     : https://prove2.me/submissions/f28b8b3b-e2b3-4e92-9141-e52a485a874f

import Mathlib
import Theorems.hex_ad.hex_28.Thm_RefractedLevy2010_Bridges_positiveDriftSegment
import Theorems.hex_81.hex_91.Thm_RefractedLevy2010_Bridges_glueRefractionAtJump

open MeasureTheory Set

noncomputable section

def RefractedLevy2010.Bridges.finiteJumpLoss : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (a,j)::l, t => if t < a then 0 else j + finiteJumpLoss l (t-a)

def RefractedLevy2010.Bridges.positiveDriftPath (d δ b x t : ℝ) : ℝ :=
  x+d*t-δ*max 0 (t-max 0 ((b-x)/d))

def RefractedLevy2010.Bridges.finiteJumpRefracted (d δ b : ℝ) : List (ℝ × ℝ) → ℝ → ℝ → ℝ
  | [], x, t => positiveDriftPath d δ b x t
  | (a,j)::l, x, t =>
      if t<a then positiveDriftPath d δ b x t
      else finiteJumpRefracted d δ b l (positiveDriftPath d δ b x a-j) (t-a)

open RefractedLevy2010.Bridges

private theorem finitePathCorrect (d δ b : ℝ) (hδ : 0 < δ) (hd : δ < d)
    (js : List (ℝ × ℝ)) (hj : ∀ S ∈ js, 0 ≤ S.1) (x : ℝ) :
    let w := finiteJumpRefracted d δ b js x
    Measurable w ∧ ∀ t ≥ 0,
      w t = x + d*t - finiteJumpLoss js t - δ *
        ∫ s in (0 : ℝ)..t, if b < w s then (1 : ℝ) else 0 := by
  induction js generalizing x with
  | nil =>
    have H := positiveDriftSegment d δ b x hδ hd
    exact ⟨H.2.2.measurable,fun t ht => by
      simp only [finiteJumpRefracted,finiteJumpLoss,sub_zero]
      exact H.1 t ht⟩
  | cons a js ih =>
    obtain ⟨a,j⟩ := a
    have ha : 0 ≤ a := hj (a,j) List.mem_cons_self
    have hjs : ∀ S ∈ js, 0 ≤ S.1 := fun S hS => hj S (List.mem_cons_of_mem _ hS)
    let u := positiveDriftPath d δ b x
    let v := finiteJumpRefracted d δ b js (u a - j)
    let F : ℝ → ℝ := fun t => x+d*t-finiteJumpLoss ((a,j)::js) t
    have hE (s : ℝ) (hs : 0 ≤ s) : u s = x+d*s-δ *
        ∫ r in (0 : ℝ)..s, if b < u r then (1 : ℝ) else 0 := (positiveDriftSegment d δ b x hδ hd).1 s hs
    have hLate : Measurable v ∧ ∀ s ≥ 0, v s = u a - j + d*s - finiteJumpLoss js s - δ *
        ∫ t in (0 : ℝ)..s, if b < v t then (1 : ℝ) else 0 := ih hjs (u a - j)
    have hu : Measurable u := (positiveDriftSegment d δ b x hδ hd).2.2.measurable
    have hv : Measurable (fun t : ℝ => v (t-a)) := hLate.1.comp (measurable_id.sub measurable_const)
    change Measurable (fun t => if t<a then u t else v (t-a)) ∧ _
    apply glueRefractionAtJump F u (fun t => v (t-a)) δ a b ha hu hv
    · intro t ht
      simpa [F,finiteJumpLoss,ht.2] using hE t ht.1
    · intro t ht
      have hInt : (∫ s in a..t, if b < v (s-a) then (1 : ℝ) else 0) =
          ∫ s in (0 : ℝ)..(t-a), if b < v s then (1 : ℝ) else 0 := by
        simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
          (f := fun s => if b < v s then (1 : ℝ) else 0) (a := a) (b := t) a
      rw [hInt,hLate.2 (t-a) (sub_nonneg.mpr ht),hE a ha]
      simp only [F,finiteJumpLoss,if_neg (not_lt.mpr ht)]
      ring

theorem solution (d δ b : ℝ) (hδ : 0 < δ) (hd : δ < d)
    (loss : List (ℝ × ℝ) → ℝ → ℝ)
    (hNil : ∀ t, loss [] t = 0)
    (hCons : ∀ a j js t, loss ((a,j)::js) t = if t<a then 0 else j + loss js (t-a))
    (js : List (ℝ × ℝ)) (hj : ∀ S ∈ js, 0 ≤ S.1) (x : ℝ) :
    ∃ w : ℝ → ℝ, Measurable w ∧ ∀ t ≥ 0, w t = x+d*t-loss js t-δ *
      ∫ s in (0 : ℝ)..t, if b < w s then (1 : ℝ) else 0 := by
  have he (L : List (ℝ × ℝ)) : ∀ t, loss L t = finiteJumpLoss L t := by
    induction L with
    | nil => exact hNil
    | cons a js ih =>
      intro t
      obtain ⟨a,j⟩ := a
      rw [hCons,finiteJumpLoss,ih]
  have H := finitePathCorrect d δ b hδ hd js hj x
  refine ⟨finiteJumpRefracted d δ b js x,H.1,fun t ht => ?_⟩
  simpa only [he js t] using H.2 t ht
