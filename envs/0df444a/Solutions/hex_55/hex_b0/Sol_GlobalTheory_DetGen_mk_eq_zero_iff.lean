-- Prove2me | solution 1 for GlobalTheory.DetGen.mk_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:36:38.070752+00:00
-- url     : https://prove2.me/submissions/45cf66fc-c552-4986-b17f-d8bf5effdab9

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open IsDiscreteValuationRing
open GlobalTheory GlobalTheory.DetGen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
omit [IsDiscreteValuationRing O]
namespace GlobalTheory.DetGen
theorem _root_.solution {k : ℕ} (y : Fin k → FractionRing O) :
    (Submodule.Quotient.mk y : KOG O k) = 0 ↔ ∀ i, ∃ a, algebraMap O (FractionRing O) a = y i := by
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨u, rfl⟩ i
    exact ⟨u i, rfl⟩
  · intro h
    choose u hu using h
    exact ⟨u, funext hu⟩
end GlobalTheory.DetGen
