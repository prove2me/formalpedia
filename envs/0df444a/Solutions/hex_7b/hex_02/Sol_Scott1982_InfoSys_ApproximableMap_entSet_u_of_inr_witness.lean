-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.entSet_u_of_inr_witness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:18:21.187162+00:00
-- url     : https://prove2.me/submissions/8a93725c-c25f-4379-a981-8789555e805b

import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_c5.hex_6d.Def_Scott1982_Proposition64

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
set_option linter.unusedSectionVars false
open Scott1982.InfoSys.ApproximableMap
variable {C : InfoSys γ}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution {u u' : Finset (SumToken α β)} {w : Finset β}
    (hrne : rhtFinset u ≠ ∅) (hinr : (inrMap A B).rel w u')
    (huw : B.EntSet (rhtFinset u) w) (hu : SumCon A B u)
    (hl : lftFinset u = ∅) :
    (sumSystem A B).EntSet u u' := by
  intro p hp
  have ⟨hw, hu', hl', hEnt⟩ := hinr
  cases p with
  | bot => exact ⟨hu, trivial⟩
  | right y =>
    have hy : y ∈ rhtFinset u' := (mem_rhtFinset).2 hp
    have hBy : B.Ent w y := hEnt y hy
    have hBy' : B.Ent (rhtFinset u) y :=
      B.ent_trans (rht_mem_Con_of_SumCon_lft_empty A B hu hl) hw huw hBy
    exact ⟨hu, ⟨hrne, hBy'⟩⟩
  | left x =>
    exact False.elim (by
      have : x ∈ lftFinset u' := (mem_lftFinset).2 hp
      rw [hl'] at this; exact Finset.notMem_empty _ this)
end Scott1982.InfoSys.ApproximableMap
