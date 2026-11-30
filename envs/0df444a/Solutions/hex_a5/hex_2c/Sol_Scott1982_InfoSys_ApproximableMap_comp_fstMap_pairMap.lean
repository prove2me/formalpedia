-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.comp_fstMap_pairMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:15:40.809508+00:00
-- url     : https://prove2.me/submissions/64d41668-d5d3-45ee-be98-2a69c62fee27

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
import Theorems.hex_06.hex_17.Thm_Scott1982_InfoSys_fstFinset_liftLeft
import Theorems.hex_e2.hex_1f.Thm_Scott1982_InfoSys_sndFinset_liftLeft
import Theorems.hex_bf.hex_b7.Thm_Scott1982_InfoSys_ProdCon_liftLeft
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty
import Theorems.hex_29.hex_49.Thm_Scott1982_InfoSys_entSet_empty
import Theorems.hex_e3.hex_99.Thm_Scott1982_InfoSys_proposition_2_3_iii

section
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
namespace ApproximableMap
variable {C : InfoSys γ}
private theorem rel_bot_subset {D : InfoSys β} {s : Finset γ} {w : Finset β}
    (g : ApproximableMap C D) (hs : s ∈ C.Con)
    (hg : g.rel s (∅ : Finset β)) (hw : w ⊆ ({D.bot} : Finset β)) :
    g.rel s w := by
  have hwCon : w ∈ D.Con := D.con_subset (D.con_sing D.bot) hw
  have hEnt : D.EntSet (∅ : Finset β) w := by
    intro y hy
    have : y = D.bot := Finset.mem_singleton.mp (hw hy)
    subst this
    exact D.ent_bot D.con_empty
  exact g.mono hg (proposition_2_3_iii C hs) hEnt hs hwCon
end ApproximableMap
end InfoSys
end Scott1982
end

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
open Scott1982.InfoSys.ApproximableMap
variable {C : InfoSys γ}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap C A) (g : ApproximableMap C B) :
    comp (fstMap A B) (pairMap A B f g) = f := by
  refine ApproximableMap.ext fun s v => ?_
  constructor
  · rintro ⟨u, ⟨hf, hg⟩, ⟨hu, hv, hEnt⟩⟩
    exact f.mono hf (proposition_2_3_iii C (f.rel_dom hf)) hEnt (f.rel_dom hf) hv
  · intro hf
    refine ⟨liftLeft A B v, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [fstFinset_liftLeft]
        exact hf
      · have hs : s ∈ C.Con := f.rel_dom hf
        have hg0 : g.rel s (∅ : Finset β) :=
          g.mono g.empty_rel (C.entSet_empty s) (B.entSet_empty ∅) hs B.con_empty
        exact rel_bot_subset g hs hg0 (sndFinset_liftLeft A B v)
    · refine ⟨ProdCon_liftLeft A B (f.rel_cod hf), f.rel_cod hf, ?_⟩
      rw [fstFinset_liftLeft]
      exact proposition_2_3_iii A (f.rel_cod hf)
end Scott1982.InfoSys.ApproximableMap
