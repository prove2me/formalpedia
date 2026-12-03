-- Prove2me | solution 1 for GlobalTheory.UCls.torus_eqvGen_main
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:26:07.674704+00:00
-- url     : https://prove2.me/submissions/98bc0f80-bf23-400d-8754-f83ce4f234b0

import Mathlib
import Theorems.hex_fb.hex_a8.Thm_GlobalTheory_UCls_tEquiv_of_eqvGen
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_5d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivalenceGeneratedTorusRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls

theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r M : ℕ) (G : Matrix (Fin r) (Fin r) E) (L : Set (Fin r → E)) (a b : {t : RA (maximalRealSubfield E) E // IsTA (IsCMField.complexConj E) t}), Relation.EqvGen (fun a b : {t : RA (maximalRealSubfield E) E // IsTA (IsCMField.complexConj E) t} => TEquiv (IsCMField.complexConj E) G L M a.1 b.1) a b → TEquiv (IsCMField.complexConj E) G L M a.1 b.1 := by
  intro E instField instNumberField instCM r M G L a b h
  exact GlobalTheory.UCls.tEquiv_of_eqvGen
    (F := maximalRealSubfield E) (c := IsCMField.complexConj E)
    (G := G) (L := L) (M := M) a b h
