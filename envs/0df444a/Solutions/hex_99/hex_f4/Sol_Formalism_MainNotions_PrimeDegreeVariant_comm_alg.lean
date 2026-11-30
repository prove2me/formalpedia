-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.comm_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:26:50.00595+00:00
-- url     : https://prove2.me/submissions/fd17f757-f147-46f4-b2dd-603a14229b7e

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (G0g D.nd) V) (σ : Representation ℂ (G0g D.nd) W) (T : V →ₗ[ℂ] W)
    (h : ∀ g x, T (ρ g x) = σ g (T x)) (a : MonoidAlgebra ℂ (G0g D.nd)) :
    ∀ x, T (ρ.asAlgebraHom a x) = σ.asAlgebraHom a (T x) := by
  refine MonoidAlgebra.induction_on
    (motive := fun a => ∀ x, T (ρ.asAlgebraHom a x) = σ.asAlgebraHom a (T x)) a ?_ ?_ ?_
  · intro m x
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    exact h m x
  · intro a b ha hb x
    have ha' := ha x
    have hb' := hb x
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha', hb']
  · intro r a ha x
    have ha' := ha x
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul, ha']
end Formalism.MainNotions.PrimeDegreeVariant
