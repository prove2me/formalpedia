-- Prove2me | solution 1 for GlobalTheory.T.isAdelicGlueVector_of_selfDual_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:00:06.310488+00:00
-- url     : https://prove2.me/submissions/3ad5c1d1-a461-4a50-a3f0-83f64e00b3e8

import Mathlib
import Definitions.hex_17.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAdelicGlueVectorOfSelfDualPrimitive
import Mathlib
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Definitions.hex_8f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAdelicGlueVectorOfSelfDualPrimitiveStatement
import Theorems.hex_f6.hex_4a.Thm_GlobalTheory_AdIsom_SelfDualGlue_isGlueVec_of_isSDIn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (Y X : HSp D) (ι : X.V →ₗ[D.host.E] Y.V) (z : Y.V), IsLine Y X ι z u → ∀ (L₀ : Lat X) (x₀ : X.V), Submodule.IsLattice D.host.E L₀ → IsSDIn Y (flatSp Y X ι z) (glueLat Y X ι z u L₀ x₀) → IsPrim Y z (glueLat Y X ι z u L₀ x₀) → IsGlueVec X u L₀ (vA X x₀) := by
  first | exact @GlobalTheory.AdIsom.SelfDualGlue.isGlueVec_of_isSDIn | exact GlobalTheory.AdIsom.SelfDualGlue.isGlueVec_of_isSDIn | (intros; apply GlobalTheory.AdIsom.SelfDualGlue.isGlueVec_of_isSDIn <;> assumption)
end _root_.GlobalTheory.T
