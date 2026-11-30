-- Prove2me | solution 1 for GlobalTheory.SelmerLevel.divComp_inc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:36:07.212911+00:00
-- url     : https://prove2.me/submissions/4ed1e49e-13c2-4c44-90d7-236060cc2a57

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
variable {O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O'] [Algebra O O']
  [FaithfulSMul O O'] [Module.Finite O O'] {ι : Type} [Fintype ι] (b : Module.Basis ι O O')
attribute [local instance] FractionRing.liftAlgebra
namespace GlobalTheory.SelmerLevel
theorem _root_.solution {r : ℕ} (y : Fin r → FractionRing O) (j : Fin r) :
    (divComp b r).inc (fun j => Submodule.Quotient.mk (y j)) j =
      Submodule.Quotient.mk (algebraMap (FractionRing O) (FractionRing O') (y j)) := rfl
end GlobalTheory.SelmerLevel
