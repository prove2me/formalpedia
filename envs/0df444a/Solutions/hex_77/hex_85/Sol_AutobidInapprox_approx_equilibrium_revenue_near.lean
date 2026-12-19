-- Prove2me | solution 1 for AutobidInapprox.approx_equilibrium_revenue_near
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:09:42.421233+00:00
-- url     : https://prove2.me/submissions/4e024d2a-66b7-46d4-9d2d-63fb341927db

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_ff.hex_bf.Thm_AutobidInapprox_approx_equilibrium_near_exact

noncomputable section
open Classical
open AutobidInapprox

namespace AERN

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

theorem continuous_fold_max (j : S) (s : Finset N) :
    Continuous (fun m : N → ℝ => s.fold max 0 (fun i' => m i' * I.val i' j)) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact ((continuous_apply a).mul continuous_const).max ih

theorem continuous_revenue :
    Continuous fun z : (N → ℝ) × (N → S → ℝ) => I.revenue z.1 z.2 := by
  have hp : ∀ i j, Continuous fun z : (N → ℝ) × (N → S → ℝ) => I.price z.1 i j := fun i j => by
    unfold Instance.price Instance.highestOther Instance.bid
    exact continuous_const.max ((continuous_fold_max I j _).comp continuous_fst)
  unfold Instance.revenue
  fun_prop

end AERN

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ δ → ∀ m x, I.IsApproxEquilibrium β m x →
      ∃ m' x', I.IsEquilibrium m' x' ∧ |I.revenue m x - I.revenue m' x'| ≤ ε := by
  set box : Set ((N → ℝ) × (N → S → ℝ)) := (Set.univ.pi fun _ : N => Set.Icc (1 : ℝ) I.M) ×ˢ
      (Set.univ.pi fun _ : N => Set.univ.pi fun _ : S => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have huc := hbox.uniformContinuousOn_of_continuous (AERN.continuous_revenue I).continuousOn
  obtain ⟨η, hη, hηc⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  obtain ⟨δ, hδ, hnear⟩ := approx_equilibrium_near_exact I hV hNR (η / 2) (by positivity)
  refine ⟨δ, hδ, fun β h0 h1 m x ha => ?_⟩
  obtain ⟨m', x', heq, hm, hx⟩ := hnear β h0 h1 m x ha
  refine ⟨m', x', heq, ?_⟩
  have hin : (m, x) ∈ box := ⟨fun i _ => ha.1 i, fun i _ j _ => ha.2.1 i j⟩
  have hin' : (m', x') ∈ box := ⟨fun i _ => heq.1 i, fun i _ j _ => heq.2.1 i j⟩
  have hd : dist (m, x) (m', x') < η := by
    have h2 : dist (m, x) (m', x') ≤ η / 2 := by
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
        rw [Real.dist_eq]; exact hm i
      · refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
        refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
        rw [Real.dist_eq]; exact hx i j
    linarith
  have := hηc _ hin _ hin' hd
  rw [Real.dist_eq] at this
  exact this.le
