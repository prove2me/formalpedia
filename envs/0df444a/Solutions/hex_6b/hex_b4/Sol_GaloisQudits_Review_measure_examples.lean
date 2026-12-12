-- Prove2me | solution 1 for GaloisQudits.Review.measure_examples
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T07:34:18.909655+00:00
-- url     : https://prove2.me/submissions/e74c12b6-c607-42ef-b986-82844a9cf135

import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

open GaloisQudits.Review

set_option autoImplicit false

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {s : ℕ} (B BX : Module.Basis (Fin s) (ZMod 2) F) :
    LinearIndependent (ZMod 2) (fun i => DB B (BX i)) ∧
    Submodule.span (ZMod 2) (Set.range fun i => DB B (BX i)) = ⊤ ∧
    (∀ (i : Fin s) (j : Fin 2) (t : Fin s),
      DBvec (fun _ : Fin 2 => B) (BX i • (fun _ => (1 : F))) (j, t) = DB B (BX i) t) := by
  let e := B.repr.trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin s))
  let coords := BX.map e
  refine ⟨coords.linearIndependent, coords.span_eq, ?_⟩
  intro i j t
  change DB B (BX i * 1) t = DB B (BX i) t
  rw [mul_one]
