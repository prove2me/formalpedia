-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.natCast_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:17:45.906704+00:00
-- url     : https://prove2.me/submissions/fc57b7e2-47e2-4d77-93c2-da78c3f61b07

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
variable (I : Formalism.MainNotions.S.AutInst)
namespace Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
theorem _root_.solution (k : ℕ) {l : Fin I.n → I.E} (hl : l ∈ I.L) : (k : I.E) • l ∈ I.L := by
  rw [Nat.cast_smul_eq_nsmul]
  exact I.L.nsmul_mem hl k
end Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
