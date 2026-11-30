-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.gridMaximumAndEpochLimitV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:52:50.267116+00:00
-- url     : https://prove2.me/submissions/367875ce-fb75-4d2d-b724-e17def4b7bdc

import Theorems.hex_39.hex_cc.Thm_Kyprianou_Ch06_Bridges_tendstoUniqueCompletedMaximiserV2
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A finite-grid maximum converges to the completed supremum whenever every
strict-prior time can be approximated from the right by grid points. -/
theorem solution (f : NNReal → Real) (e G : NNReal)
    (u : Nat → NNReal) (S : Nat → Set NNReal)
    (hS : ∀ n, S n ⊆ Icc 0 e)
    (hu : ∀ n, u n ∈ S n)
    (hmax : ∀ n t, t ∈ S n → f t ≤ f (u n))
    (hb : BddAbove (f '' Icc 0 e))
    (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hdense : ∀ t : NNReal, t < e → ∃ v : Nat → NNReal,
      (∀ᶠ n in atTop, v n ∈ S n ∧ t ≤ v n) ∧ Tendsto v atTop (𝓝 t))
    (hprior : ∀ eps : Real, 0 < eps → ∃ t : NNReal,
      t < e ∧ sSup (f '' Icc 0 e) - eps < f t)
    (hunique : ∀ r : NNReal, r ≤ e →
      (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
        |(v : Real) - (r : Real)| < eps ∧ sSup (f '' Icc 0 e) - eps < f v) → r = G) :
    Tendsto (fun n => f (u n)) atTop (𝓝 (sSup (f '' Icc 0 e))) ∧
    Tendsto u atTop (𝓝 G) := by
  let high := sSup (f '' Icc 0 e)
  have hupper (n : Nat) : f (u n) ≤ high :=
    le_csSup hb ⟨u n,hS n (hu n),rfl⟩
  have hlim : Tendsto (fun n => f (u n)) atTop (𝓝 high) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨t,hte,ht⟩ := hprior (high-a) (sub_pos.mpr ha)
      have hat : a < f t := by
        change high - (high-a) < f t at ht
        simpa using ht
      obtain ⟨v,hv,hvl⟩ := hdense t hte
      have hw : Tendsto v atTop (𝓝[Ici t] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hvl,hv.mono (fun _ h => h.2)⟩
      have hfv : Tendsto (fun n => f (v n)) atTop (𝓝 (f t)) :=
        (show Tendsto f (𝓝[Ici t] t) (𝓝 (f t)) from hrc t).comp hw
      filter_upwards [hv,(tendsto_order.mp hfv).1 a hat] with n hn hval
      exact hval.trans_le (hmax n (v n) hn.1)
    · intro b hb'
      exact Filter.Eventually.of_forall fun n => (hupper n).trans_lt hb'
  exact ⟨hlim,Kyprianou.Ch06.Bridges.tendstoUniqueCompletedMaximiserV2
    f e G high u (fun n => (hS n (hu n)).2) hlim hunique⟩
