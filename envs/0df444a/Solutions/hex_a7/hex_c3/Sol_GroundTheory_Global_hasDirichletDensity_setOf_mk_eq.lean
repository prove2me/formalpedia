-- Prove2me | solution 1 for GroundTheory.Global.hasDirichletDensity_setOf_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:09:08.48854+00:00
-- url     : https://prove2.me/submissions/cce1b335-398d-4023-bf3f-c3940219a5b5

import Mathlib
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
import Theorems.hex_a3.hex_11.Thm_GroundTheory_Global_hasDirichletDensity_setOf_map_eq
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open GroundTheory GroundTheory.Global
open IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {H : Subgroup (IdeleGroup K)}
    (hH : IsOpen (H : Set (IdeleGroup K))) (hK : (IdeleGroup.diagonal K).range ≤ H) [H.FiniteIndex]
    (c : IdeleGroup K ⧸ H) :
    {v : HeightOneSpectrum (𝓞 K) | ∀ π : (v.adicCompletion K)ˣ,
      Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
        ((finiteEmbedding v π : IdeleGroup K) : IdeleGroup K ⧸ H) = c}.HasDirichletDensity
      (1 / Nat.card (IdeleGroup K ⧸ H)) := by
  have : Finite (IdeleGroup K ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : CommGroup (IdeleGroup K ⧸ H) := QuotientGroup.Quotient.commGroup H
  let q : IdeleGroup K →* IdeleGroup K ⧸ H :=
    { toFun := fun x ↦ (x : IdeleGroup K ⧸ H)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hker : q.ker = H := by
    ext x
    exact QuotientGroup.eq_one_iff x
  have hH' : IsOpen (q.ker : Set (IdeleGroup K)) := by rw [hker]; exact hH
  have hK' : (IdeleGroup.diagonal K).range ≤ q.ker := by rw [hker]; exact hK
  exact hasDirichletDensity_setOf_map_eq q hH' hK' QuotientGroup.mk_surjective c
end GroundTheory.Global
