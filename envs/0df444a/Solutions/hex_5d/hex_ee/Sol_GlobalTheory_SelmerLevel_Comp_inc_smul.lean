-- Prove2me | solution 1 for GlobalTheory.SelmerLevel.Comp.inc_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:53:26.879016+00:00
-- url     : https://prove2.me/submissions/dc5cb67a-5eac-42de-8877-a19b7d0008af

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
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type} [Fintype ι]
  (b : Module.Basis ι O O')
variable {b} {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A']
open GlobalTheory.SelmerLevel.Comp
variable (S : Comp b A A')
namespace GlobalTheory.SelmerLevel.Comp
theorem _root_.solution (o : O) (x : A) : S.inc (o • x) = algebraMap O O' o • S.inc x := by
  refine S.ext_p fun a => ?_
  rw [S.p_inc', S.p_inc, Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply,
    smul_eq_mul, smul_smul, mul_comm]
end GlobalTheory.SelmerLevel.Comp
