-- Prove2me | solution 1 for KLP2012.Bridges.coerciveStrictMinimum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:19:45.882951+00:00
-- url     : https://prove2.me/submissions/e8967592-a5ce-4da1-8c05-48342403247a

import Mathlib
open Set Filter
open scoped Topology
noncomputable section

theorem solution (H : ℝ → ℝ) (hC : ContinuousOn H (Ici 0))
    (hS : StrictConvexOn ℝ (Ici 0) H) (hT : Tendsto H atTop atTop) :
    let S : Set ℝ := {b | 0≤b ∧ ∀ x≥0,H b≤H x}
    IsGreatest S (sSup S) ∧ 0 ≤ sSup S ∧
      ∀ x ≥ 0, x ≠ sSup S → H (sSup S)<H x := by
  intro S
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hT.eventually_ge_atTop (H 0))
  let T := max R 0
  have hT0 : 0≤T := le_max_right _ _
  have hTR : R≤T := le_max_left _ _
  have hSub : Icc (0:ℝ) T ⊆ Ici 0 := fun _ hx=>hx.1
  obtain ⟨b,hb,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,hT0⟩ (hC.mono hSub)
  have hMin (x : ℝ) (hx : 0≤x) : H b≤H x := by
    by_cases hh : x≤T
    · exact hmin ⟨hx,hh⟩
    · exact (hmin (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT0⟩)).trans
        (hR x (hTR.trans (le_of_not_ge hh)))
  have hbS : b∈S := ⟨hb.1,hMin⟩
  have hMb : IsMinOn H (Ici 0) b := hMin
  have uniq (c : ℝ) (hc : c∈S) : b=c :=
    hS.eq_of_isMinOn hMb hc.2 hb.1 hc.1
  have Hgreat : IsGreatest S b := ⟨hbS,fun c hc=>(uniq c hc).ge⟩
  rw [Hgreat.csSup_eq]
  refine ⟨Hgreat,hb.1,fun x hx hxne=>lt_of_le_of_ne (hMin x hx) ?_⟩
  intro hEq
  exact hxne (uniq x ⟨hx,fun y hy=>hEq ▸ hMin y hy⟩).symm
