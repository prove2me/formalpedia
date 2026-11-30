-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalUniqueCompletedEpochContactV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:37:48.172555+00:00
-- url     : https://prove2.me/submissions/ef9fcb5b-b5fb-44eb-a6e3-8d71773948ef

import Theorems.hex_ae.hex_d5.Thm_Kyprianou_Ch06_Bridges_completedGraphMaximiserExistsV2
import Theorems.hex_69.hex_fc.Thm_Kyprianou_Ch06_Bridges_uniqueCompletedMaximiserEqualsLastContactV2
import Theorems.hex_33.hex_20.Thm_Kyprianou_Ch06_Bridges_strictGridHorizonLimitV2
import Mathlib.Data.NNReal.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Basic
open Filter Set Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- A unique completed maximum has the canonical strict-prior contact
epoch at a positive left-continuous horizon. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (e : NNReal) (he : 0 < e)
    (hr : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hl : ContinuousWithinAt (fun u => X u w) (Iio e) e)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hu : Set.Subsingleton {r : NNReal | r ≤ e ∧
      ∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
        |(v : Real)-(r : Real)| < eps ∧ runningMaximum X e w-eps < X v w}) :
    let S := {r : NNReal | r ≤ e ∧
      ∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
        |(v : Real)-(r : Real)| < eps ∧ runningMaximum X e w-eps < X v w}
    sSup S ∈ S ∧ (∀ r ∈ S, r = sSup S) ∧
      lastEpochAtRunningMaximum X e w = sSup S := by
  dsimp only
  let f := fun t => X t w
  let S := {r : NNReal | r ≤ e ∧
    ∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
      |(v : Real)-(r : Real)| < eps ∧ runningMaximum X e w-eps < X v w}
  obtain ⟨⟨r,hrS⟩,_⟩ := Bridges.completedGraphMaximiserExistsV2 f e (hb e)
  have hrS' : r ∈ S := hrS
  have hS : S = {r} := by
    ext z
    constructor
    · intro hz
      exact mem_singleton_iff.mpr (hu hz hrS')
    · intro hz
      rcases mem_singleton_iff.mp hz with rfl
      exact hrS'
  have hs : sSup S = r := by rw [hS]; simp
  have hmem : sSup S ∈ S := hs.symm ▸ hrS'
  have huniq : ∀ z ∈ S, z = sSup S := fun z hz => hu hz hmem
  let d (n : Nat) : NNReal := 1 / ((n+1 : Nat) : NNReal)
  have hd (n : Nat) : 0 < d n := by dsimp [d]; positivity
  have hdl : Tendsto d atTop (𝓝 0) := by
    simpa [d] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
  obtain ⟨hidx,hend⟩ := Bridges.strictGridHorizonLimitV2 d hd hdl e he
  let N := fun n => Nat.ceil ((e : Real)/(d n : Real))-1
  have hleft : Tendsto (fun n => f ((N n : NNReal)*d n)) atTop (𝓝 (f e)) :=
    hl.tendsto.comp hend
  have hp : ∀ eps : Real, 0 < eps → ∃ t : NNReal, t < e ∧
      runningMaximum X e w-eps < f t := by
    intro eps heps
    have hne : (f '' Icc 0 e).Nonempty := ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩
    have ha : sSup (f '' Icc 0 e)-eps < sSup (f '' Icc 0 e) := sub_lt_self _ heps
    obtain ⟨y,hy,hylt⟩ := (lt_csSup_iff (hb e) hne).mp ha
    obtain ⟨t,ht,rfl⟩ := hy
    rcases lt_or_eq_of_le ht.2 with hte | rfl
    · exact ⟨t,hte,hylt⟩
    · have hev := (tendsto_order.mp hleft).1 _ hylt
      obtain ⟨n,hn⟩ := hev.exists
      exact ⟨(N n : NNReal)*d n,(hidx n _).mp le_rfl,hn⟩
  refine ⟨hmem,huniq,?_⟩
  exact Bridges.uniqueCompletedMaximiserEqualsLastContactV2 X w e (sSup S)
    hr hb hmem.1 hmem.2 (fun z hz ha => huniq z ⟨hz,ha⟩) hp
