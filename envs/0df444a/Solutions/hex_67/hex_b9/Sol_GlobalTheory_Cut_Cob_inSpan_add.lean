-- Prove2me | solution 1 for GlobalTheory.Cut.Cob.inSpan_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:45:18.131792+00:00
-- url     : https://prove2.me/submissions/ff2b1fa5-5849-4c40-a391-893ffb0ad811

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Definitions.hex_76.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe
import Theorems.hex_33.hex_10.Thm_GlobalTheory_Cut_Cob_inSpan_of_fintype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Cob
variable {D : D7} {i : D.nd.Loc} {X' : Type} {T' : Subalgebra (D.nd.O i) (X' → D.nd.O i)}
  {rep : X' → (GE D.nd →* MatN D.nd i)}
namespace GlobalTheory.Cut.Cob
theorem _root_.solution {a b : X' → MatN D.nd i} (ha : InSpan D.nd i T' rep a) (hb : InSpan D.nd i T' rep b) :
    InSpan D.nd i T' rep (a + b) := by
  obtain ⟨m, f, g, hf, rfl⟩ := ha
  obtain ⟨m', f', g', hf', rfl⟩ := hb
  have := inSpan_of_fintype (T' := T') (rep := rep) (Sum.elim f f') (Sum.elim g g') (by rintro (k | k); exacts [hf k, hf' k])
  rw [Fintype.sum_sum_type] at this
  exact this
end GlobalTheory.Cut.Cob
