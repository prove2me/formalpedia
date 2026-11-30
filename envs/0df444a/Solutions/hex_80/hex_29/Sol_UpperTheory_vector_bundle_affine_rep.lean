-- Prove2me | solution 1 for UpperTheory.vector_bundle_affine_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:58.694172+00:00
-- url     : https://prove2.me/submissions/ff2ecdd0-5083-4f40-8496-4dae2ede3e30

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_58.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedByUnits
import Definitions.hex_9c.hex_06.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_VectorBundleAffineRep
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_2b.hex_42.Thm_LateralTheory_E_t_E6Cut_map_varIdeal
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_54.hex_b9.Thm_UpperTheory_represented_by_units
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
namespace UpperTheory
theorem _root_.solution :
    ∀ (D : Type) [CommRing D] (d : ℕ) (U : (Spec (CommRingCat.of (MvPolynomial (Fin d) D))).Opens), IsCompl' (varIdeal (RingHom.id (MvPolynomial (Fin d) D))) U → ∃ φ : (Vec D d).psh ⟶ yoneda.obj (U : Scheme.{0}), (∀ (T : Scheme.{0}) (x : (Vec D d).obj Γ(T, ⊤)), φ.app (op T) x ≫ U.ι = specOf (ringOf ((Vec.toAff d).app _ x))) ∧ ∀ T : Scheme.{0}, IsAffine T → Function.Bijective (φ.app (op T)) := by
  intro D _ d U hU
  refine UpperTheory.represented_by_units (varIdeal (RingHom.id (MvPolynomial (Fin d) D))) U hU (Vec D d).psh
    (fun T x => ringOf ((Vec.toAff d).app Γ(T, ⊤) x)) ?_ ?_ ?_
  · intro T T' f x
    exact ringOf_map D f.appTop.hom ((Vec.toAff d).app Γ(T, ⊤) x)
  · intro T x
    rw [map_varIdeal, ← x.2]
    congr 2
    funext j
    simp [ringOf, Vec.toAff]
  · intro T ξ hξ
    rw [map_varIdeal] at hξ
    refine ⟨⟨(ξ.comp MvPolynomial.C, fun j => ξ (MvPolynomial.X j)), hξ⟩, ?_, ?_⟩
    · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp [ringOf, Vec.toAff]
      · simp [ringOf, Vec.toAff]
    · intro y hy
      subst hy
      refine Subtype.ext (Prod.ext ?_ ?_)
      · ext c
        simp [ringOf, Vec.toAff]
      · funext j
        simp [ringOf, Vec.toAff]
end UpperTheory
