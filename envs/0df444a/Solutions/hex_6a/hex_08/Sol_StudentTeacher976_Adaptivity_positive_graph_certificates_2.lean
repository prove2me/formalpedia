-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.positive_graph_certificates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:35:01.95436+00:00
-- url     : https://prove2.me/submissions/dbf19ef0-dfe9-4b99-9dfc-58585c59a546

import Theorems.hex_60.hex_71.Thm_StudentTeacher976_Adaptivity_bounded_relation_positive_graph_certificates
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (hgraph : ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)∈StudentTeacher976.Adaptivity.Sigma (i+1)) :
    ∃ (c : Polynomial ℕ) (V : Word → Word → Word → Prop),
      {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
      ∀ x y,R x y ↔ ∃ z,z.length=c.eval x.length ∧ V x y z :=
  bounded_relation_positive_graph_certificates i R P.answerBound P.bounded hgraph
