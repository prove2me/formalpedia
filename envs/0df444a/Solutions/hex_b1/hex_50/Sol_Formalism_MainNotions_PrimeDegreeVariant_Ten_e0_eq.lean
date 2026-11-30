-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.Ten.e0_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:02:35.079363+00:00
-- url     : https://prove2.me/submissions/9a069cf7-27a9-4c40-b165-d8b488b39371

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
attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.factG
attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.neZeroG
open Formalism.MainNotions.PrimeDegreeVariant.Ten
namespace Formalism.MainNotions.PrimeDegreeVariant.Ten
theorem _root_.solution (D : D7) [DecidableEq (Σ k : Fin 2, D.nd.PlG k)] : D.ntypes.e0 = eGood (ESer D) (goodVec D) := by
  classical
  ext g
  rw [eGood, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  show (∑ᶠ a : (∀ kv : (Σ k : Fin 2, D.nd.PlG k), (Fin D.R.r → ZMod (D.host.g kv.1))), _) = _
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : goodVec D p
  · rw [if_pos hp]; exact (if_pos hp).trans rfl
  · rw [if_neg hp]; exact (if_neg hp).trans rfl
end Formalism.MainNotions.PrimeDegreeVariant.Ten
