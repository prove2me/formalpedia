-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.eig_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:41:18.053885+00:00
-- url     : https://prove2.me/submissions/7d7e0314-81ca-41e4-9ec2-81198e66281f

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
theorem _root_.solution {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
    (S : RowSide D EE) (μ : D.what₂.Tup) (hs : Function.Surjective (S.iotaQ μ)) (x : EE) (hx : x ≠ 0) (c : ℂ)
    (h : S.iota μ (S.thetaUp μ x) = c • x) : c ≠ 0 := by
  rintro rfl
  rw [zero_smul] at h
  have ht : LinearMap.adjoint (S.iota μ) = S.thetaUp μ := rfl
  have h1 : S.thetaUp μ x = 0 := by
    have h0 := LinearMap.adjoint_inner_left (S.iota μ) (S.thetaUp μ x) x
    rw [ht, h, inner_zero_right, inner_self_eq_zero] at h0
    exact h0
  obtain ⟨q, hq⟩ := hs x
  have hq' : S.iota μ (q : S.Amb μ) = x := hq
  have h2 := LinearMap.adjoint_inner_left (S.iota μ) (q : S.Amb μ) x
  rw [ht, h1, inner_zero_left, hq'] at h2
  exact hx (inner_self_eq_zero.mp h2.symm)
end Formalism.MainNotions.PrimeDegreeVariant
