-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.noContactStrictBelowBaselineV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:16:12.664594+00:00
-- url     : https://prove2.me/submissions/1a9094af-e7c1-48ac-90d4-fd847c711e90

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Order.Monotone
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- A right-continuous path without a maximum contact after a given baseline
time stays strictly below the running maximum at that baseline. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (a t : NNReal) (hat : a < t)
    (hRC : ∀ r, ContinuousWithinAt (fun u => X u w) (Ici r) r)
    (hb : ∀ r, BddAbove ((fun u : NNReal => X u w) '' Icc 0 r))
    (hNo : ∀ r, a < r → r ≤ t → X r w ≠ runningMaximum X r w) :
    X t w < runningMaximum X a w := by
  let M := runningMaximum X a w
  have hprior (u : NNReal) (hu : u ≤ a) : X u w ≤ M :=
    le_csSup (hb a) ⟨u, ⟨zero_le, hu⟩, rfl⟩
  have hupper (v : NNReal) (hv : v ≤ t) : X v w ≤ M := by
    by_contra! hvbad
    let c := (M + X v w) / 2
    have hcM : M < c := by dsimp [c]; linarith
    have hcv : c ≤ X v w := by dsimp [c]; linarith
    let S := {u : NNReal | u ≤ v ∧ c ≤ X u w}
    have hne : S.Nonempty := ⟨v, le_rfl, hcv⟩
    have hbd : BddBelow S := ⟨0, fun _ _ => zero_le⟩
    let r := sInf S
    have hrle : r ≤ v := csInf_le hbd ⟨le_rfl, hcv⟩
    have hrcl : r ∈ closure S := csInf_mem_closure hne hbd
    haveI : (nhdsWithin r S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hrcl
    have hsub : S ⊆ Ici r := fun u hu => csInf_le hbd hu
    have hlim : Tendsto (fun u => X u w) (nhdsWithin r S) (𝓝 (X r w)) :=
      (hRC r).mono hsub
    have hcr : c ≤ X r w := isClosed_Ici.mem_of_tendsto hlim
      (by filter_upwards [self_mem_nhdsWithin (s := S)] with u hu; exact hu.2)
    have har : a < r := lt_of_not_ge fun hra =>
      (not_lt_of_ge ((hcr.trans (hprior r hra)))) hcM
    have hmax : X r w = runningMaximum X r w := by
      unfold runningMaximum
      apply le_antisymm (le_csSup (hb r) ⟨r, ⟨zero_le, le_rfl⟩, rfl⟩)
      apply csSup_le (show ((fun u => X u w) '' Icc 0 r).Nonempty from
        ⟨X r w, ⟨r, ⟨zero_le, le_rfl⟩, rfl⟩⟩)
      rintro _ ⟨u, hu, rfl⟩
      rcases lt_or_eq_of_le hu.2 with hu' | rfl
      · have huc : X u w < c := by
          by_contra! hcu
          exact (not_lt_of_ge (csInf_le hbd (show u ∈ S from
            ⟨hu.2.trans hrle, hcu⟩))) hu'
        exact huc.le.trans hcr
      · exact le_rfl
    exact hNo r har (hrle.trans hv) hmax
  apply lt_of_le_of_ne (hupper t le_rfl)
  intro heq
  have htmax : X t w = runningMaximum X t w := by
    unfold runningMaximum
    apply le_antisymm (le_csSup (hb t) ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)
    apply csSup_le (show ((fun u => X u w) '' Icc 0 t).Nonempty from
      ⟨X t w, ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩⟩)
    rintro _ ⟨u, hu, rfl⟩
    exact (hupper u hu.2).trans_eq heq.symm
  exact hNo t hat le_rfl htmax
