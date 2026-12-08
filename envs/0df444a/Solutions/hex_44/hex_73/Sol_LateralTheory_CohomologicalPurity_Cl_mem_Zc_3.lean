-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.Cl.mem_Zc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:09:51.034193+00:00
-- url     : https://prove2.me/submissions/9e0170c9-d2d8-47c8-90e5-9e984a059ec5

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
theorem solution {R : Type} [CommRing R] {K : Cx R} {X : Scheme.{0}} {U : X.Opens} {n : ℤ} (a : Sec (K.X n) X) :
    a ∈ Zc K U n ↔ Sec.res U.ι a = 0 ∧ Sec.map (K.d n (n + 1)) a = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Sec.res; try unfold Sec.map; try unfold K.d; first | tauto | simp_all | grind | aesop)
