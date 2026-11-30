-- Prove2me | solution 1 for BDD.SemanticEquiv.equivalence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T07:24:39.095738+00:00
-- url     : https://prove2.me/submissions/81126f07-5d2d-4cc3-9d2e-b858dbba8a17

import Definitions.hex_74.hex_81.Def_Bdd_Reduce
import Definitions.hex_b8.hex_3a.Def_Bdd_Apply
import Definitions.hex_6d.hex_2f.Def_Bdd_Relabel
import Definitions.hex_fa.hex_14.Def_Bdd_Choice
import Definitions.hex_c4.hex_51.Def_Bdd_Restrict
import Definitions.hex_de.hex_83.Def_Bdd_Evaluate
import Definitions.hex_38.hex_d8.Def_Bdd_Sim
import Definitions.hex_d8.hex_5d.Def_Bdd_Size
import Definitions.hex_32.hex_c0.Def_Bdd_Count
import Definitions.hex_8a.hex_57.Def_Bdd_BDD
import Theorems.hex_59.hex_d1.Thm_BDD_denotation_eq_of_denotation_eq
import Theorems.hex_c1.hex_86.Thm_Lift_olift_evaluate
import Theorems.hex_1d.hex_31.Thm_Lift_olift_olift
import Theorems.hex_50.hex_20.Thm_Nary_restrict_const
import Theorems.hex_6d.hex_c4.Thm_Reduce_oreduce_evaluate
import Theorems.hex_f9.hex_fa.Thm_Relabel_orelabel_id
attribute [local simp] Lift.olift_evaluate
attribute [local simp] Lift.olift_olift
attribute [local simp] Nary.restrict_const
attribute [local simp] Reduce.oreduce_evaluate
attribute [local simp] Relabel.orelabel_id



set_option autoImplicit true
attribute [local implicit_reducible] OBdd Bdd.Ordered Lift.olift Relabel.orelabel Reduce.oreduce
open BDD
attribute [local implicit_reducible] lift
attribute [local implicit_reducible] denotation
namespace BDD
namespace SemanticEquiv
theorem _root_.solution : Equivalence SemanticEquiv :=
  { refl := fun _ ↦ rfl,
    symm := fun h ↦ Eq.symm (denotation_eq_of_denotation_eq (by omega) (by omega) h),
    trans := by
      intro B C D hBC hCD
      simp_all only [SemanticEquiv]
      let m := max (max B.nvars C.nvars) D.nvars
      apply denotation_eq_of_denotation_eq (n := m) (by omega) (by omega)
      trans C.denotation (by omega)
      · exact denotation_eq_of_denotation_eq .refl (by omega) hBC
      · exact denotation_eq_of_denotation_eq .refl (by omega) hCD
  }
end SemanticEquiv
end BDD
