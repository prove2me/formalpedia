-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.fixChain_toElement_le_fix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:24:22.029624+00:00
-- url     : https://prove2.me/submissions/be6f7de0-06b2-481f-9199-51afe74641fc

import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Definitions.hex_2a.hex_b8.Def_Scott1982_Proposition54
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_39.hex_0d.Def_Scott1982_Proposition74
import Theorems.hex_cb.hex_87.Thm_Scott1982_InfoSys_ApproximableMap_proposition_7_4_ii
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_5e.hex_6d.Thm_Scott1982_Constructive_subset_funion_right
import Theorems.hex_c8.hex_c9.Thm_Scott1982_InfoSys_ApproximableMap_comp_toElement
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
import Theorems.hex_4a.hex_57.Thm_Scott1982_InfoSys_ApproximableMap_toElement_mono
import Theorems.hex_e5.hex_a5.Thm_Scott1982_InfoSys_botElement_le
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty
import Theorems.hex_29.hex_49.Thm_Scott1982_InfoSys_entSet_empty
import Theorems.hex_23.hex_05.Thm_Scott1982_InfoSys_mem_approxMap_toElement
import Theorems.hex_be.hex_b9.Thm_Scott1982_InfoSys_proposition_2_3_ii
import Theorems.hex_e3.hex_99.Thm_Scott1982_InfoSys_proposition_2_3_iii
import Theorems.hex_bd.hex_f1.Thm_Scott1982_InfoSys_subset_closure
attribute [local simp] Scott1982.Constructive.mem_funion
attribute [local simp] Scott1982.InfoSys.ApproximableMap.mem_toElement


section
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
namespace ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
private theorem closure_empty_eq_bot :
    A.closure (∅ : Finset α) A.con_empty = A.botElement := by
  apply le_antisymm
  · intro a ha
    exact A.ent_trans (A.con_sing A.bot) A.con_empty (A.entSet_empty _) ha
  · intro a ha
    exact A.ent_trans A.con_empty (A.con_sing A.bot)
      (fun x hx => by
        have : x = A.bot := Finset.mem_singleton.mp hx
        subst this
        exact A.ent_bot A.con_empty)
      ha
end ApproximableMap
end InfoSys
end Scott1982
end

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A A) (g : ApproximableMap B B)
    (h : ApproximableMap A B)
    (hcomm : comp h f = comp g h)
    (hstrict : h.toElement A.botElement = B.botElement)
    {w : Finset (FunToken A A)}
    (hw : ↑w ⊆ (approxMap_toElement A A f).carrier) {n : Nat} {u : Finset α}
    (hchain : FixChain A w n u) :
    h.toElement (A.closure u (fixChain_con A hchain)) ≤ fixElement B g := by
  induction n generalizing u with
  | zero =>
    have hu : u = ∅ := hchain
    subst hu
    simpa [closure_empty_eq_bot A, hstrict] using
      (botElement_le B (fixElement B g))
  | succ n ih =>
    obtain ⟨u0, hu0, hu0C, huC, hEnt⟩ := hchain
    have ih' := ih hu0
    obtain ⟨_, s, hs, hIn, hOut⟩ := hEnt
    have hps : ∀ q ∈ s, f.rel q.val.1 q.val.2 := fun q hq => by
      simpa [mem_approxMap_toElement] using hw (Finset.mem_coe.2 (hs hq))
    have hin : funInputUnion A A s ∈ A.Con :=
      A.con_subset
        (proposition_2_3_ii A hu0C (entSet_inputUnion_of_ent A A hIn))
        (subset_funion_right _ _)
    have hrel : f.rel (funInputUnion A A s) (funOutputUnion A A s) :=
      rel_input_output_union A A f s hps hin
    have hrel' : f.rel u0 (funOutputUnion A A s) :=
      f.mono hrel (entSet_inputUnion_of_ent A A hIn)
        (proposition_2_3_iii A (f.rel_cod hrel)) hu0C (f.rel_cod hrel)
    have hrel'' : f.rel u0 u :=
      f.mono hrel' (proposition_2_3_iii A hu0C) hOut hu0C huC
    have huf : A.closure u huC ≤ f.toElement (A.closure u0 hu0C) := by
      intro a ha
      have hsub : ↑u ⊆ (f.toElement (A.closure u0 hu0C)).carrier := by
        intro b hb
        have hsing : f.rel u0 {b} :=
          f.mono hrel'' (proposition_2_3_iii A hu0C)
            (fun z hz => by
              rw [Finset.mem_singleton] at hz; subst hz
              exact A.ent_refl huC hb)
            hu0C (A.con_sing b)
        refine ⟨u0, fun z hz => A.subset_closure hu0C hz, hsing⟩
      exact (f.toElement (A.closure u0 hu0C)).closed u a hsub ha
    have hhuf : h.toElement (A.closure u huC) ≤
        h.toElement (f.toElement (A.closure u0 hu0C)) :=
      toElement_mono h huf
    have hcomm' : h.toElement (f.toElement (A.closure u0 hu0C)) =
        g.toElement (h.toElement (A.closure u0 hu0C)) := by
      rw [← comp_toElement, hcomm, comp_toElement]
    have hgle : g.toElement (h.toElement (A.closure u0 hu0C)) ≤
        g.toElement (fixElement B g) :=
      toElement_mono g ih'
    have hfixg : g.toElement (fixElement B g) = fixElement B g :=
      proposition_7_4_ii B g
    calc
      h.toElement (A.closure u huC) ≤ h.toElement (f.toElement (A.closure u0 hu0C)) := hhuf
      _ = g.toElement (h.toElement (A.closure u0 hu0C)) := hcomm'
      _ ≤ g.toElement (fixElement B g) := hgle
      _ = fixElement B g := hfixg
end Scott1982.InfoSys.ApproximableMap
