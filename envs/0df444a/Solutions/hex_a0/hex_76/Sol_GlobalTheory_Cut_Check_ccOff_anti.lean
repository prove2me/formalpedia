-- Prove2me | solution 1 for GlobalTheory.Cut.Check.ccOff_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:57:59.10025+00:00
-- url     : https://prove2.me/submissions/97e7e3f0-a47d-4227-9ad7-325c6688a9fb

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
theorem _root_.solution {Xs Xs' : Set (D.nd.X i)} (h : Xs ⊆ Xs') (π : D.nd.X i) : ccOff i Xs' π ≤ ccOff i Xs π :=
  Ideal.span_mono (by
    rintro _ ⟨f, hf, h0, rfl⟩
    exact ⟨f, hf, fun x hx => h0 x (h hx), rfl⟩)
end GlobalTheory.Cut.Check
