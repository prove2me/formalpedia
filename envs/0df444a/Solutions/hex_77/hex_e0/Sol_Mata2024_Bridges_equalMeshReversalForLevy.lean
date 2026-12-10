-- Prove2me | solution 1 for Mata2024.Bridges.equalMeshReversalForLevy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:48:22.276215+00:00
-- url     : https://prove2.me/submissions/f7398f99-7d33-4fab-91d3-278091f08702

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (n : ℕ) (δ : ℝ≥0) :
    let V (ω : Ω) (k : Fin n) :=
      M.X ((((k.val+1:ℕ):ℝ≥0))*δ) ω-M.X ((k.val:ℝ≥0)*δ) ω
    P.map (fun ω i => V ω i.rev) = P.map V := by
  dsimp only
  let V (ω : Ω) (k : Fin n) := M.X ((((k.val+1:ℕ):ℝ≥0))*δ) ω-M.X ((k.val:ℝ≥0)*δ) ω
  let t (a : Fin (n+1)) := (a.val:ℝ≥0)*δ
  have ht : Monotone t := fun a b hab => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
  have hi : iIndepFun (fun k ω => V ω k) P := M.levy.indep_increments n t ht
  have hr : Injective (Fin.rev : Fin n→Fin n) := fun x y h => by
    simpa only [Fin.rev_rev] using congrArg Fin.rev h
  have hj : iIndepFun (fun k : Fin n => fun ω => V ω k.rev) P := hi.precomp hr
  have hmX (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  have hm (k : Fin n) : AEMeasurable (fun ω => V ω k) P :=
    ((hmX (((k.val+1:ℕ):ℝ≥0)*δ)).sub (hmX ((k.val:ℝ≥0)*δ))).aemeasurable
  have he (k : Fin n) : P.map (fun ω => V ω k) = P.map (M.X δ) := by
    have H := (M.levy.stationary_increments ((k.val:ℝ≥0)*δ) δ).map_eq
    change P.map (fun ω => M.X ((k.val:ℝ≥0)*δ+δ) ω-M.X ((k.val:ℝ≥0)*δ) ω) =
      P.map (fun ω => M.X δ ω-M.X 0 ω) at H
    rw [M.levy.start_zero] at H
    simpa only [V,Nat.cast_succ,add_mul,one_mul,sub_zero] using H
  have h₁ : P.map V = Measure.pi (fun i : Fin n => P.map (fun ω => V ω i)) :=
    iIndepFun.map_fun_eq_pi_map (β:=fun _ : Fin n => ℝ) (f:=fun i ω => V ω i) hm hi
  have h₂ : P.map (fun ω i => V ω i.rev) = Measure.pi (fun i : Fin n => P.map (fun ω => V ω i.rev)) :=
    iIndepFun.map_fun_eq_pi_map (β:=fun _ : Fin n => ℝ) (f:=fun i ω => V ω i.rev) (fun i => hm i.rev) hj
  change P.map (fun ω i => V ω i.rev) = P.map V
  rw [h₂,h₁]
  simp_rw [he]
