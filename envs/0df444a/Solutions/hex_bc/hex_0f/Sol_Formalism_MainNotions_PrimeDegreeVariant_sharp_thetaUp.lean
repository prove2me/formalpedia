-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.sharp_thetaUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:06.674204+00:00
-- url     : https://prove2.me/submissions/a6b4e4b2-b078-4991-b76a-c1d6ab85d298

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_b6.hex_89.Thm_Formalism_MainNotions_PrimeDegreeVariant_sharp_downTo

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
theorem _root_.solution (D : D7) (μ : D.what₂.Tup) : (RowSide.sharp D).thetaUp μ = D.what₂.thetaUp μ := by
  have hi : (RowSide.sharp D).iota μ = D.what₂.iota μ := by
    show (D.what₂.multZero μ).toLinearEquiv.toLinearMap ∘ₗ (RowSide.sharp D).downTo μ D.R.m ∘ₗ
        (D.what₂.multTop μ).symm.toLinearEquiv.toLinearMap =
      (D.what₂.multZero μ).toLinearEquiv.toLinearMap ∘ₗ D.what₂.downTo μ D.R.m ∘ₗ
        (D.what₂.multTop μ).symm.toLinearEquiv.toLinearMap
    rw [sharp_downTo]
    all_goals rfl
  show LinearMap.adjoint ((RowSide.sharp D).iota μ) = LinearMap.adjoint (D.what₂.iota μ)
  rw [hi]
  all_goals rfl
end Formalism.MainNotions.PrimeDegreeVariant
