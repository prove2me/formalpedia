-- Prove2me | solution 1 for GlobalTheory.Cut.Check.mem_ccOff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:52:41.117596+00:00
-- url     : https://prove2.me/submissions/753abb07-e00d-4370-854b-2ae8ab127569

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Check
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc)
namespace GlobalTheory.Cut.Check
theorem _root_.solution {Xs : Set (D.nd.X i)} {π : D.nd.X i} {f : D.nd.X i → D.nd.O i} (hf : f ∈ D.nd.T i)
    (h : ∀ x ∈ Xs, x ∉ D.nd.Z i → f x = 0) : f π ∈ ccOff i Xs π :=
  Ideal.subset_span ⟨f, hf, h, rfl⟩
end GlobalTheory.Cut.Check
