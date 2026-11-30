-- Prove2me | solution 1 for UpperTheory.Cb.FilteredPoints.cof_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:57:30.96643+00:00
-- url     : https://prove2.me/submissions/61ec3b41-8a88-4e5b-9c65-610652ea63cc

import Mathlib
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Definitions.hex_01.hex_00.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SepClosedPointFilteredEtaleColimit
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open UpperTheory UpperTheory.Cb UpperTheory.Cb.FilteredPoints
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]
namespace UpperTheory.Cb.FilteredPoints
theorem _root_.solution (X : Pt R Ω) (E : Type) [CommRing E] [Algebra X.A E] [Algebra.Etale X.A E]
    (ψ : E →+* Ω) (h : ψ.comp (algebraMap X.A E) = X.ψ.toRingHom) :
    ∃ (Y : Pt R Ω) (g : X ⟶ Y) (φ : E →+* Y.A),
      φ.comp (algebraMap X.A E) = g.1.toRingHom ∧ Y.ψ.toRingHom.comp φ = ψ := by
  letI : Algebra R E := ((algebraMap X.A E).comp (algebraMap R X.A)).toAlgebra
  haveI : IsScalarTower R X.A E := .of_algebraMap_eq' rfl
  haveI : Algebra.Etale R E := Algebra.Etale.comp R X.A E
  let ψ' : E →ₐ[R] Ω :=
    { ψ with
      commutes' := fun r => by
        have := RingHom.congr_fun h (algebraMap R X.A r)
        simpa [IsScalarTower.algebraMap_apply R X.A E] using this }
  obtain ⟨Y, e, he⟩ := exists_pt E ψ'
  refine ⟨Y, ⟨e.toAlgHom.comp (IsScalarTower.toAlgHom R X.A E), fun x => ?_⟩,
    e.toAlgHom.toRingHom, rfl, ?_⟩
  · have := RingHom.congr_fun h x
    simpa [he, ψ'] using this
  · ext x
    exact he x
end UpperTheory.Cb.FilteredPoints
