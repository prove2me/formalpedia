-- Prove2me | solution 1 for ReputationExit.stackelberg_maximizer_exists_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:20:56.975484+00:00
-- url     : https://prove2.me/submissions/02d5b92d-ec50-4259-9f6a-c1c04412995d

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false



namespace ReputationExit.FMXAux

open Set

theorem finite_main {R Y : Type*} (E : Env R Y) (hfin : E.C.Finite) (δ : ℝ) :
    (∃ c : E.C, E.IsLowerStackelbergAction δ c ∧ E.lowerStackelberg δ = E.lowerResp δ c) ∧
    (∃ c : E.C, E.IsUpperStackelbergAction δ c ∧ E.upperStackelberg δ = E.upperResp δ c) := by
  haveI : Finite E.C := hfin.to_subtype
  haveI : Nonempty E.C := ⟨E.zero⟩
  constructor
  · obtain ⟨c, hc⟩ := Finite.exists_max (E.lowerResp δ)
    refine ⟨c, hc, le_antisymm (ciSup_le hc) (le_ciSup (Set.finite_range _).bddAbove c)⟩
  · obtain ⟨c, hc⟩ := Finite.exists_max (E.upperResp δ)
    refine ⟨c, hc, le_antisymm (ciSup_le hc) (le_ciSup (Set.finite_range _).bddAbove c)⟩

end ReputationExit.FMXAux


open Set ReputationExit in
theorem solution {R Y : Type*} (E : Env R Y) (hfin : E.C.Finite) (δ : ℝ) :
    (∃ c : E.C, E.IsLowerStackelbergAction δ c ∧ E.lowerStackelberg δ = E.lowerResp δ c) ∧
    (∃ c : E.C, E.IsUpperStackelbergAction δ c ∧ E.upperStackelberg δ = E.upperResp δ c) :=
  ReputationExit.FMXAux.finite_main E hfin δ
