-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.adj_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:38:37.737841+00:00
-- url     : https://prove2.me/submissions/e837212d-c889-4ecc-9d5f-30f0bfde1e29

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant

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
theorem _root_.solution {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (G0g D.nd) V) (σ : Representation ℂ (G0g D.nd) W)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hσ : ∀ g x, ‖σ g x‖ = ‖x‖) (T : V →ₗ[ℂ] W)
    (h : ∀ g x, T (ρ g x) = σ g (T x)) (g : G0g D.nd) (y : W) :
    LinearMap.adjoint T (σ g y) = ρ g (LinearMap.adjoint T y) := by
  have hρi := (LinearMap.norm_map_iff_inner_map_map (ρ g)).1 (hρ g)
  have hσi := (LinearMap.norm_map_iff_inner_map_map (σ g)).1 (hσ g)
  apply ext_inner_left ℂ
  intro x
  have hρinv : ρ g (ρ g⁻¹ x) = x := by
    show (ρ g * ρ g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hσinv : σ g (σ g⁻¹ (T x)) = T x := by
    show (σ g * σ g⁻¹) (T x) = T x
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [LinearMap.adjoint_inner_right]
  conv_lhs => rw [← hσinv]
  conv_rhs => rw [← hρinv]
  rw [hσi, hρi, LinearMap.adjoint_inner_right, h]
end Formalism.MainNotions.PrimeDegreeVariant
