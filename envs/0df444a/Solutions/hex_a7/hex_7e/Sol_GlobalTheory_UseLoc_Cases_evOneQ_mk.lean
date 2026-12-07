-- Prove2me | solution 1 for GlobalTheory.UseLoc.Cases.evOneQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:37:12.738612+00:00
-- url     : https://prove2.me/submissions/11f7c0f3-66cf-49cd-bfd3-7b9f41bcf463

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistedCharacterCocycleOfTorsionLocalCocyc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.Cases
variable {O : Type} [CommRing O]
variable {LL : Type} [Field LL] [Algebra O LL]
namespace GlobalTheory.UseLoc.Cases
theorem _root_.solution (v : Fin 1 → LL) :
    evOneQ (O := O) LL (Submodule.Quotient.mk v) = Submodule.Quotient.mk (v 0) := rfl
end GlobalTheory.UseLoc.Cases
