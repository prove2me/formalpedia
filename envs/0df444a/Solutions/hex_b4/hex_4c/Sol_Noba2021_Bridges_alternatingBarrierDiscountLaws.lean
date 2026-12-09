-- Prove2me | solution 1 for Noba2021.Bridges.alternatingBarrierDiscountLaws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:38:40.226992+00:00
-- url     : https://prove2.me/submissions/f90f7d22-b29a-41f1-968f-b940d60af95a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_07.hex_58.Thm_Noba2021_Bridges_signedRestartDrawdownRenewal
import Theorems.hex_1b.hex_f3.Thm_Noba2021_Bridges_lowerReflectedUpperStopping
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0 < q) (ha : 0 < a) :
    let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    ∃ U D : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsStoppingTime F (U n) ∧ IsStoppingTime F (D n)) ∧ U 0 = firstAbove (lower M x) a ∧
      (∀ n, (∀ ω, U n ω = ⊤ → D n ω = ⊤) ∧ (∀ ω, D n ω = ⊤ → U (n+1) ω = ⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω = (s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
          (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω = (s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∫ ω, disc q (D n ω) ∂P) = nu M q a*(∫ ω, disc q (U n ω) ∂P) ∧
        (∫ ω, disc q (U (n+1) ω) ∂P) = nuX M q 0 a*(∫ ω, disc q (D n ω) ∂P)) := by
  dsimp only
  classical
  let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
  let Stop := {τ : Ω → WithTop ℝ≥0 // IsStoppingTime F τ}
  have H (s : Stop) (m : ℝ) := Noba2021.Bridges.signedRestartDrawdownRenewal M s.1 s.2 q a m hq ha.le
  let step (s : Stop) (m : ℝ) : Stop := ⟨(H s m).choose,(H s m).choose_spec.1⟩
  let U₀ : Stop := ⟨firstAbove (lower M x) a,Noba2021.Bridges.lowerReflectedUpperStopping M a x⟩
  let U' (n : ℕ) : Stop := Nat.rec U₀ (fun _ s => step (step s 1) (-1)) n
  let D' (n : ℕ) : Stop := step (U' n) 1
  let U (n : ℕ) := (U' n).1
  let D (n : ℕ) := (D' n).1
  have hn : (∫ ω, disc q (A (fun u => M.X u ω)) ∂P) = nu M q a := by
    unfold nu
    apply integral_congr_ae
    filter_upwards [M.levy.cadlag_ae] with ω ho
    congr 1
    unfold A upper Kyprianou.Ch03.reflectedSup firstAbove firstBelow
    congr 1
    ext z
    constructor
    · rintro ⟨t,ht,h,rfl⟩
      refine ⟨t,ht,?_,rfl⟩
      have hh := ((Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω)
        ho (congrFun M.levy.start_zero ω)).2.1 t).2
      change a-(max (a-a) (LevyExtrema.SBA.runSup (fun u => M.X u ω) t)-M.X t ω)<0
      rw [sub_self,max_eq_right hh]
      linarith
    · rintro ⟨t,ht,h,rfl⟩
      refine ⟨t,ht,?_,rfl⟩
      have hh := ((Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω)
        ho (congrFun M.levy.start_zero ω)).2.1 t).2
      change a-(max (a-a) (LevyExtrema.SBA.runSup (fun u => M.X u ω) t)-M.X t ω)<0 at h
      rw [sub_self,max_eq_right hh] at h
      change a < LevyExtrema.SBA.runSup (fun u => M.X u ω) t-M.X t ω
      linarith
  have hnx : (∫ ω, disc q (A (fun u => -M.X u ω)) ∂P) = nuX M q 0 a := by
    unfold nuX
    apply integral_congr_ae
    filter_upwards [M.levy.cadlag_ae] with ω ho
    have hC : IsCadlag (fun t => -M.X t ω) := by
      intro t
      obtain ⟨v,hv⟩ := (ho t).2
      exact ⟨(ho t).1.neg,⟨-v,hv.neg⟩⟩
    have h0 : -M.X 0 ω = 0 := by simp [M.levy.start_zero]
    have hh (t : ℝ≥0) : 0 ≤ LevyExtrema.SBA.runSup (fun u => -M.X u ω) t :=
      ((Noba2021.Bridges.runningSupForCadlag _ hC h0).2.1 t).2
    have he : (fun t (_ : Unit) => LevyExtrema.SBA.runSup (fun u => -M.X u ω) t - (-M.X t ω)) =
        fun t _ => lower M 0 t ω := by
      funext t uu
      unfold lower Kyprianou.Ch03.reflectedInf
      rw [max_eq_right (hh t),sub_neg_eq_add]
    change disc q (A (fun u => -M.X u ω)) = disc q (firstAbove (lower M 0) a ω)
    unfold A
    rw [he]
    rfl
  refine ⟨U,D,fun n => ⟨(U' n).2,(D' n).2⟩,rfl,?_⟩
  intro n
  obtain ⟨_,hInfD,hPathD,hExpD⟩ := (H (U' n) 1).choose_spec
  obtain ⟨_,hInfU,hPathU,hExpU⟩ := (H (D' n) (-1)).choose_spec
  refine ⟨hInfD,hInfU,?_,?_,?_,?_⟩
  · simpa only [one_mul] using hPathD
  · simpa only [neg_one_mul] using hPathU
  · change (∫ ω, disc q (D n ω) ∂P) =
        (∫ ω, disc q (U n ω) ∂P)*(∫ ω, disc q (A (fun u => (1:ℝ)*M.X u ω)) ∂P) at hExpD
    simp only [one_mul,hn] at hExpD
    exact hExpD.trans (mul_comm _ _)
  · change (∫ ω, disc q (U (n+1) ω) ∂P) =
        (∫ ω, disc q (D n ω) ∂P)*(∫ ω, disc q (A (fun u => (-1:ℝ)*M.X u ω)) ∂P) at hExpU
    simp only [neg_one_mul,hnx] at hExpU
    exact hExpU.trans (mul_comm _ _)
