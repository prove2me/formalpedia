-- Prove2me | solution 1 for KTUnitary.Synth.corollary_7_16
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T17:10:24.061665+00:00
-- url     : https://prove2.me/submissions/4c4670bf-9f88-4c34-94ba-fe434148953d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_35.hex_a9.Def_KTUnitary_Synth_EFIPair
import Definitions.hex_52.hex_e7.Def_KTUnitary_Synth_unitaryPALL
import Definitions.hex_03.hex_0a.Def_KTUnitary_Synth_BPP
import Definitions.hex_9d.hex_3b.Def_KTUnitary_Synth_NEXP
import Theorems.hex_56.hex_59.Thm_KTUnitary_Synth_theorem_7_14
import Theorems.hex_53.hex_5b.Thm_KTUnitary_Synth_corollary_7_11

set_option autoImplicit false
open QAlgorithms.Complexity QAdvFew.PoQOracle
open KTUnitary.Synth

/-- **Corollary 7.16** from EFI pairs: Theorem 7.14 gives `unitaryP^L ≠ unitaryPSPACE^L`,
Corollary 7.11 turns that into `unitaryP^ALL ≠ unitaryALL` or `BPP^L ≠ NEXP^L`, and
the first disjunct is flipped to the target's orientation. -/
theorem solution (L : Oracle) (hEFI : Nonempty (EFIPair L)) :
    (Set.univ : Set ULang) ≠ unitaryPALL ∨ BPP L ≠ NEXP L := by
  have hsep : unitaryP (emb L) ≠ unitaryPSPACE (emb L) :=
    KTUnitary.Synth.theorem_7_14 L hEFI
  rcases KTUnitary.Synth.corollary_7_11 L hsep with h | h
  · exact Or.inl (Ne.symm h)
  · exact Or.inr h
