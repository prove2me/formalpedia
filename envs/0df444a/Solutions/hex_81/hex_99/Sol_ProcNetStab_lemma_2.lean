-- Prove2me | solution 1 for ProcNetStab.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T13:56:00.392014+00:00
-- url     : https://prove2.me/submissions/d2a13b21-5ea8-43d6-99b7-ae8143fe4f3a

import Mathlib
import Definitions.hex_a0.hex_86.Def_ProcNetStab_Rationalizable
import Definitions.hex_73.hex_bd.Def_ProcNetStab_KWARPS
import Theorems.hex_9b.hex_e6.Thm_ProcNetStab_theorem_1
namespace ProcNetStab

/-- **Lemma 2 (Sufficiency)** (Chiong, Qi, *Stability of Procurement Networks* (authors'
manuscript, 2025), Lemma 2, p.14; proof pp.OA-2–OA-7): when the observed network `g` satisfies
`k`-WARPS, there are preferences satisfying `k`-anonymity with respect to which `g` is pairwise
stable. -/
theorem _root_.solution {V T : Type*} (L : V → T) (g : SimpleGraph V) (k : ℕ) (hW : KWARPS L g k) :
    Rationalizable L g k := by
  first
  | exact (((ProcNetStab.theorem_1 L g k)).mpr hW)
  | (intros; exact (((ProcNetStab.theorem_1 L g k)).mpr hW))
  | (apply ProcNetStab.theorem_1 <;> first | assumption | infer_instance)

end ProcNetStab
