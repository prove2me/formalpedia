-- Prove2me | solution 1 for Scott1982.InfoSys.condMap_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:23:18.190132+00:00
-- url     : https://prove2.me/submissions/af11fcb4-6311-4fd1-bddb-191040f3e50e

import Mathlib.Data.Multiset.MapFold
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d2.hex_aa.Def_Scott1982_Factoid25
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7f.hex_52.Def_Scott1982_Factoid75
import Theorems.hex_80.hex_fb.Thm_Scott1982_InfoSys_entSet_singleton_tru_of_ent_tru
import Theorems.hex_b0.hex_c9.Thm_Scott1982_InfoSys_entSet_singleton_fls_of_ent_fls
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty
import Theorems.hex_29.hex_49.Thm_Scott1982_InfoSys_entSet_empty
import Theorems.hex_e3.hex_99.Thm_Scott1982_InfoSys_proposition_2_3_iii
import Theorems.hex_bd.hex_f1.Thm_Scott1982_InfoSys_subset_closure


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
open ApproximableMap
namespace Scott1982.InfoSys
theorem _root_.solution (f : ApproximableMap boolSystem A) (hf : IsStrict boolSystem A f) :
    f = condMap A (f.toElement boolTrue) (f.toElement boolFalse) := by
  refine ApproximableMap.ext fun u v => ?_
  constructor
  · intro hrel
    refine ⟨f.rel_dom hrel, f.rel_cod hrel, ?_, ?_, ?_⟩
    · intro hEmp
      have hsub : ↑u ⊆ boolSystem.botElement.carrier := fun t ht =>
        emptyEntails_mem_botElement boolSystem (hEmp t (Finset.mem_coe.1 ht))
      have hout : ↑v ⊆ (f.toElement boolSystem.botElement).carrier := by
        intro y hy
        refine ⟨u, hsub, f.mono hrel (proposition_2_3_iii boolSystem (f.rel_dom hrel))
          (fun z hz => by
            have : z = y := Finset.mem_singleton.mp hz
            subst this
            exact A.ent_refl (f.rel_cod hrel) (Finset.mem_coe.1 hy))
          (f.rel_dom hrel) (A.con_sing y)⟩
      rw [hf] at hout
      exact fun y hy => mem_botElement_emptyEntails A (hout (Finset.mem_coe.2 hy))
    · intro hTru y hy
      have hEntU : boolSystem.EntSet {BoolToken.tru} u :=
        entSet_singleton_tru_of_ent_tru (f.rel_dom hrel) hTru
      refine ⟨{BoolToken.tru}, ?_, ?_⟩
      · exact boolSystem.subset_closure (boolSystem.con_sing _)
      · exact f.mono hrel hEntU
          (fun z hz => by
            have : z = y := Finset.mem_singleton.mp hz
            subst this
            exact A.ent_refl (f.rel_cod hrel) (Finset.mem_coe.1 hy))
          (boolSystem.con_sing _) (A.con_sing y)
    · intro hFls y hy
      have hEntU : boolSystem.EntSet {BoolToken.fls} u :=
        entSet_singleton_fls_of_ent_fls (f.rel_dom hrel) hFls
      refine ⟨{BoolToken.fls}, ?_, ?_⟩
      · exact boolSystem.subset_closure (boolSystem.con_sing _)
      · exact f.mono hrel hEntU
          (fun z hz => by
            have : z = y := Finset.mem_singleton.mp hz
            subst this
            exact A.ent_refl (f.rel_cod hrel) (Finset.mem_coe.1 hy))
          (boolSystem.con_sing _) (A.con_sing y)
  · intro ⟨hu, hv, hE, ht, hfl⟩
    rcases boolCon_trichotomy hu with hEmp | hTru | hFls
    · have hrel0 : f.rel u ∅ :=
        f.mono f.empty_rel (boolSystem.entSet_empty u) (A.entSet_empty ∅) hu A.con_empty
      exact f.mono hrel0 (proposition_2_3_iii boolSystem hu) (hE hEmp) hu hv
    · have hsub : ↑v ⊆ (f.toElement boolTrue).carrier := ht hTru
      obtain ⟨w, hw, hrelw⟩ := exists_rel_of_subset_image f boolTrue v hsub
      have hEntW : boolSystem.EntSet {BoolToken.tru} w := fun t ht' =>
        hw (Finset.mem_coe.2 ht')
      have hrelTru : f.rel {BoolToken.tru} v :=
        f.mono hrelw hEntW (proposition_2_3_iii A (f.rel_cod hrelw))
          (boolSystem.con_sing _) (f.rel_cod hrelw)
      have hEntU : boolSystem.EntSet u {BoolToken.tru} := fun t ht' => by
        have : t = .tru := Finset.mem_singleton.mp ht'
        subst this; exact hTru
      exact f.mono hrelTru hEntU (proposition_2_3_iii A hv) hu hv
    · have hsub : ↑v ⊆ (f.toElement boolFalse).carrier := hfl hFls
      obtain ⟨w, hw, hrelw⟩ := exists_rel_of_subset_image f boolFalse v hsub
      have hEntW : boolSystem.EntSet {BoolToken.fls} w := fun t ht' =>
        hw (Finset.mem_coe.2 ht')
      have hrelFls : f.rel {BoolToken.fls} v :=
        f.mono hrelw hEntW (proposition_2_3_iii A (f.rel_cod hrelw))
          (boolSystem.con_sing _) (f.rel_cod hrelw)
      have hEntU : boolSystem.EntSet u {BoolToken.fls} := fun t ht' => by
        have : t = .fls := Finset.mem_singleton.mp ht'
        subst this; exact hFls
      exact f.mono hrelFls hEntU (proposition_2_3_iii A hv) hu hv
end Scott1982.InfoSys
