-- Prove2me | solution 1 for GlobalTheory.RightEnd.aeval_smInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:20:08.735507+00:00
-- url     : https://prove2.me/submissions/4c024c61-bf6f-419c-9c12-b6a3c3788ef2

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
import Theorems.hex_41.hex_72.Thm_GlobalTheory_RightEnd_map_aeval
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.RightEnd
theorem _root_.solution [TopologicalSpace G] [IsTopologicalGroup G] (P : Subgroup G) (σ : Representation ℂ P V)
    (z : P) (hz : ∀ y : G, y * z = z * y) (q : ℂ[X]) (h : aeval (σ z) q = 0) :
    aeval (smInd P σ z) q = 0 := by
  refine LinearMap.ext fun x => Subtype.ext (Subtype.ext (funext fun l => ?_))
  let ev : smoothPart (ind P σ) →ₗ[ℂ] V :=
    { toFun := fun x => x.1.1 l
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := map_aeval ev (smInd P σ z) (σ z) (fun y => by
    show y.1.1 (l * z) = _
    rw [hz]
    exact y.1.2 z l) q x
  rw [h] at this
  exact this
end GlobalTheory.RightEnd
