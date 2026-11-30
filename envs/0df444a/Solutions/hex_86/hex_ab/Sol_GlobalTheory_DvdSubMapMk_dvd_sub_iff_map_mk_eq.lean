-- Prove2me | solution 1 for GlobalTheory.DvdSubMapMk.dvd_sub_iff_map_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:05:12.83634+00:00
-- url     : https://prove2.me/submissions/510d650f-6671-4def-b0f1-a3e090289fe9

import Mathlib
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubIffMapMkEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2 u_3
open GlobalTheory GlobalTheory.DvdSubMapMk
namespace GlobalTheory.DvdSubMapMk
theorem _root_.solution {R : Type u_1} [inst : CommRing R] {p : Type u_2} {q : Type u_3}
    (a : R) (A B : Matrix p q R) :
    (∀ (i : p) (j : q), a ∣ (A - B) i j) ↔
      Matrix.map A (⇑(Ideal.Quotient.mk (Ideal.span {a})) : R → R ⧸ Ideal.span {a}) =
        Matrix.map B (⇑(Ideal.Quotient.mk (Ideal.span {a})) : R → R ⧸ Ideal.span {a}) := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    Matrix.sub_apply]
end GlobalTheory.DvdSubMapMk
