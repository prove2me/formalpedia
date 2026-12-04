-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.subquotMap_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:53:12.986557+00:00
-- url     : https://prove2.me/submissions/4f6a541b-5b53-4d09-bd93-e17fe9bcaffa

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_2a.hex_44.Thm_GroundTheory_PAdicHodge_PhiModule_IsPure_hom_eq_zero
import Theorems.hex_0c.hex_85.Thm_GroundTheory_PAdicHodge_PhiModule_isEquivariant_subquotMap
import Theorems.hex_21.hex_9c.Thm_GroundTheory_PAdicHodge_PhiModule_finite_subquot
import Theorems.hex_a7.hex_aa.Thm_GroundTheory_PAdicHodge_PhiModule_free_subquot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {F : FrobeniusLift K}
variable {A B : Type*} [AddCommGroup A] [Module (Robba K) A] [Module.Free (Robba K) A]
  [Module.Finite (Robba K) A] [AddCommGroup B] [Module (Robba K) B] [Module.Free (Robba K) B]
  [Module.Finite (Robba K) B]
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution {Φ : M →ₛₗ[F.phi] M} {P X Z Y : Submodule (Robba K) M}
    (hP : IsStable Φ P) (hX : IsStable Φ X) (hZ : IsStable Φ Z) (hY : IsStable Φ Y)
    [Module.IsTorsionFree (Robba K) (M ⧸ P)] [Module.IsTorsionFree (Robba K) (M ⧸ X)]
    [Module.IsTorsionFree (Robba K) (M ⧸ Z)] [Module.IsTorsionFree (Robba K) (M ⧸ Y)]
    (hXY : X ≤ Y) (hPZ : P ≤ Z) {s t : ℚ} (hs : IsPureSubquot F Φ P X hP hX s)
    (ht : IsPureSubquot F Φ Z Y hZ hY t) (hst : s < t) : subquotMap hXY hPZ = 0 := by
  have := free_subquot (N := P) (N' := X)
  have := finite_subquot (N := P) (N' := X)
  have := free_subquot (N := Z) (N' := Y)
  have := finite_subquot (N := Z) (N' := Y)
  exact IsPure.hom_eq_zero hs ht hst (isEquivariant_subquotMap hP hX hZ hY hXY hPZ)
end GroundTheory.PAdicHodge.PhiModule
