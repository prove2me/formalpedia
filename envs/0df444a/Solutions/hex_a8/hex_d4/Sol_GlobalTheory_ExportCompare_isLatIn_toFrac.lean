-- Prove2me | solution 1 for GlobalTheory.ExportCompare.isLatIn_toFrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:07:38.550422+00:00
-- url     : https://prove2.me/submissions/6cca490d-f489-4de3-9724-688c9c2376b5

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Theorems.hex_c4.hex_b1.Thm_GlobalTheory_ExportCompare_isLatIn_iff
import Theorems.hex_f2.hex_0c.Thm_GlobalTheory_ExportCompare_isLatIn_map_iff
import Theorems.hex_28.hex_1d.Thm_GlobalTheory_ExportCompare_toFrac_injective
import Theorems.hex_7c.hex_07.Thm_GlobalTheory_ExportCompare_span_frac_eq
import Theorems.hex_21.hex_09.Thm_GlobalTheory_ExportCompare_jointSpan_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
variable (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra (X.O i) O']
variable (k : ℕ) [Algebra (X.Ok i k) O'] [IsScalarTower (X.O i) (X.Ok i k) O']
namespace GlobalTheory.ExportCompare
theorem _root_.solution (hi : Function.Injective (algebraMap (X.Ok i k) O')) [Module.Finite (X.Ok i k) O']
    (M : Submodule O' (O' ⊗[X.O i] Y.Fm i j b)) :
    ToricLatticeDenominators.IsLatIn (ToricLatticeDenominators.invariantSpanBaseChange Y i j b O') (M.map (toFrac _ _ O')) ↔
      Formalism.MainNotions.IntegralHeckeForms.IsLatIn M (((Formalism.MainNotions.IntegralHeckeForms.V0 Y i j b).restrictScalars (X.O i)).baseChange O') := by
  have := X.Ok_fin i k
  have : Module.Finite (X.O i) O' := Module.Finite.trans (X.Ok i k) O'
  have hi' : Function.Injective (algebraMap (X.O i) O') := by
    rw [IsScalarTower.algebraMap_eq (X.O i) (X.Ok i k) O']
    exact hi.comp (X.Ok_inj i k)
  rw [isLatIn_iff, ToricLatticeDenominators.invariantSpanBaseChange, span_frac_eq _ _ _ hi', jointSpan_eq,
    isLatIn_map_iff _ (toFrac_injective _ _ _)]
end GlobalTheory.ExportCompare
