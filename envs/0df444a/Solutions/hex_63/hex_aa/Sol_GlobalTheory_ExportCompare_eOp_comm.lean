-- Prove2me | solution 1 for GlobalTheory.ExportCompare.eOp_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:44:54.173887+00:00
-- url     : https://prove2.me/submissions/5ba83435-8748-43e0-a771-b5123f02b246

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries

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
namespace GlobalTheory.ExportCompare
theorem _root_.solution (g : G0g N) (x : Y.Fm i j b) :
    ToricLatticeDenominators.eOp Y i j b (Y.actG i j b g x) = Y.actG i j b g (ToricLatticeDenominators.eOp Y i j b x) := by
  have h := congrArg (MonoidAlgebra.lift (FractionRing (X.O i))
    (Module.End (FractionRing (X.O i)) (Y.Fm i j b)) (G0g N)
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (Y.actG i j b)))
    (Y.eAlg_central i b (MonoidAlgebra.of _ _ g))
  rw [map_mul, map_mul, MonoidAlgebra.lift_of] at h
  exact LinearMap.congr_fun h x
end GlobalTheory.ExportCompare
