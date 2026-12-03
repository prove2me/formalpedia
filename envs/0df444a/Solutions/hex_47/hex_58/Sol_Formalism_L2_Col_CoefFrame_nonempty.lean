-- Prove2me | solution 1 for Formalism.L2.Col.CoefFrame.nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:21:42.11624+00:00
-- url     : https://prove2.me/submissions/32866396-a62c-4606-b166-d3eb1b51a759

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [Field L] (ι : K →+* L)
namespace Formalism.L2.Col
namespace CoefFrame
theorem _root_.solution [NumberField K] [NumberField L] : Nonempty (CoefFrame ι) := by
  let _ : Algebra K L := ι.toAlgebra
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra, eq_ratCast (algebraMap ℚ L) q, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
  haveI : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let b := Module.finBasis K L
  refine ⟨⟨Module.finrank K L, b, (b.equivFun.toLinearMap : L →ₗ[K] (Fin _ → K)).toAddMonoidHom, fun y => ?_,
    fun a y => ?_⟩⟩
  · conv_lhs => rw [← b.sum_equivFun y]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    rfl
  · change b.equivFun (ι a * y) = a • b.equivFun y
    rw [← map_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
end CoefFrame
end Formalism.L2.Col
