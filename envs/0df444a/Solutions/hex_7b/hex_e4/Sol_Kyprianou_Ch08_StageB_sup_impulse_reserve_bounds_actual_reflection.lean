-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sup_impulse_reserve_bounds_actual_reflection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:44:39.066319+00:00
-- url     : https://prove2.me/submissions/0fcdc3d3-7221-4011-b777-b4337292f9b3

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_a8.hex_63.Thm_Kyprianou_Ch08_StageB_barrier_grid_lags_reference_level_by_one_step
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal Topology

private theorem strict_upper_attain {Ω : Type} (X : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (k : ℝ) (t : ℝ≥0) (ht : tauPlus X k ω ≤ (t : WithTop ℝ≥0))
    (hrc : ∀ s : ℝ≥0, ContinuousWithinAt (fun r => X r ω) (Ici s) s) :
    ∃ r : ℝ≥0, r ≤ t ∧ k ≤ X r ω := by
  let A : Set ℝ≥0 := {s | 0 < s ∧ k < X s ω}
  have hform : tauPlus X k ω = ⨅ r ∈ A, (r : WithTop ℝ≥0) := by
    apply le_antisymm
    · refine le_iInf fun r => le_iInf fun hr => sInf_le ?_
      exact ⟨r, hr.1, rfl, hr.2⟩
    · refine le_sInf ?_
      rintro _ ⟨r, hr, rfl, hkr⟩
      exact iInf_le_of_le r (iInf_le _ (show r ∈ A from ⟨hr, hkr⟩))
  have hA : A.Nonempty := by
    have hlt : (⨅ r ∈ A, (r : WithTop ℝ≥0)) < ⊤ := by
      rw [← hform]
      exact ht.trans_lt (WithTop.coe_lt_top _)
    obtain ⟨r, h⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hr, _⟩ := iInf_lt_iff.mp h
    exact ⟨r, hr⟩
  have hbd : BddBelow A := ⟨0, fun _ _ => zero_le⟩
  have htinf : ((sInf A : ℝ≥0) : WithTop ℝ≥0) = tauPlus X k ω :=
    (WithTop.coe_sInf hA hbd).trans hform.symm
  refine ⟨sInf A, WithTop.coe_le_coe.mp (htinf ▸ ht), ?_⟩
  have hh := ((hrc (sInf A)).mono (show A ⊆ Ici (sInf A) from
    fun _ hs => csInf_le hbd hs)).mem_closure (csInf_mem_closure hA hbd)
    (t := Ici k) (fun _ hs => hs.2.le)
  simpa only [isClosed_Ici.closure_eq, mem_Ici] using hh

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (x a d : ℝ) (hx : 0 ≤ x) (hd : 0 < d) (h0 : X 0 ω = 0)
    (hrc : ∀ s : ℝ≥0, ContinuousWithinAt (fun r => X r ω) (Ici s) s)
    (hbdd : ∀ t : ℝ≥0, BddAbove {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = X u ω}) :
    ∀ t : ℝ≥0,
      a - reflectAtSup X x t ω ≤ supImpulseReserve X x a d t ω ∧
      supImpulseReserve X x a d t ω ≤ a - reflectAtSup X x t ω + d ∧
      ∀ k : ℕ, 0 < k →
        supImpulseReserve X x a d t ω ≤ supImpulseReserve X x a ((k : ℝ) * d) t ω := by
  intro t
  let C := fun v : ℝ => tauPlus X (x + v) ω ≤ (t : WithTop ℝ≥0)
  let u := max x (runningSup X t ω) - x
  have hu : 0 ≤ u := sub_nonneg.mpr (le_max_left _ _)
  have hC (v : ℝ) (hv : 0 ≤ v) (hvu : v < u) : C v := by
    have htmax : x + v < max x (runningSup X t ω) := by linarith [show u = _ from rfl]
    have htS : x + v < runningSup X t ω := by
      rcases lt_max_iff.mp htmax with h | h
      · linarith
      · exact h
    have hS : {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = X u ω}.Nonempty := ⟨X t ω, t, le_rfl, rfl⟩
    obtain ⟨_, ⟨s, hst, rfl⟩, hs⟩ := exists_lt_of_lt_csSup hS htS
    have hs0 : 0 < s := by
      by_contra! h
      have he : s = 0 := le_antisymm h zero_le
      rw [he, h0] at hs
      linarith
    have hs' : tauPlus X (x + v) ω ≤ (s : WithTop ℝ≥0) :=
      sInf_le ⟨s, hs0, rfl, hs⟩
    exact hs'.trans (WithTop.coe_le_coe.mpr hst)
  have hCU (v : ℝ) (hv : C v) : v ≤ u := by
    obtain ⟨s, hs, hvs⟩ := strict_upper_attain X ω (x + v) t hv hrc
    have hss : X s ω ≤ runningSup X t ω := le_csSup (hbdd t) ⟨s, hs, rfl⟩
    have hmx := le_max_right x (runningSup X t ω)
    dsimp [u]
    linarith
  obtain ⟨_, hl, hu', hc⟩ := barrier_grid_lags_reference_level_by_one_step C u d hu hd hC hCU
  change supImpulsePayments X x d t ω ≤ u at hl
  change u - d ≤ supImpulsePayments X x d t ω at hu'
  unfold supImpulseReserve reflectAtSup
  dsimp [u] at hl hu'
  refine ⟨by linarith, by linarith, ?_⟩
  intro k hk
  have hh : supImpulsePayments X x ((k : ℝ) * d) t ω ≤ supImpulsePayments X x d t ω :=
    hc k hk
  linarith
