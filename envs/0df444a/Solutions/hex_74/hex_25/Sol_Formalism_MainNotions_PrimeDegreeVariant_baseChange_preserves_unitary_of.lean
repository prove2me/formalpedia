-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.baseChange_preserves_unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:51:01.327896+00:00
-- url     : https://prove2.me/submissions/82c23759-01b1-4e86-982c-7b5b375650df

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_b0.hex_f8.Thm_Formalism_MainNotions_PrimeDegreeVariant_adj_equiv
import Theorems.hex_e6.hex_79.Thm_Formalism_MainNotions_PrimeDegreeVariant_iota_equiv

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
theorem _root_.solution (Y : Prov D X) (hA : IsometricActionCond Y) (hB : MultiplicityEquivariance Y) (hth : ThetaEquivarianceCond Y) : Conclusion1 Y := by
  obtain ⟨hE, hAmb, hMt, hMj⟩ := hA
  refine ⟨hE, hAmb, hMt, hMj, fun μ g x => iota_equiv Y hB μ g x, fun μ g x => ?_, hth, fun μ j hj g x => ?_⟩
  · exact adj_equiv (Y.actAmb μ) Y.actEE (hAmb μ).1 hE (Y.sK.iota μ) (iota_equiv Y hB μ) g x
  · exact adj_equiv (Y.MtK μ j).act (Y.MjK j).act (hMt μ j hj).1 (hMj j hj).1 (Y.thK μ j) (hth μ j hj) g x
end Formalism.MainNotions.PrimeDegreeVariant
