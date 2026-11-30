-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.AdmissibleVectors.inG_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:14:33.465381+00:00
-- url     : https://prove2.me/submissions/ab9aa1bf-1fca-4747-8bb8-66c79048a461

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_35.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_HasDerivAtDS
import Theorems.hex_8b.hex_39.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_inG_zero
import Theorems.hex_7e.hex_f9.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_inG_add
import Theorems.hex_3b.hex_af.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_inG_rsmul
import Theorems.hex_4a.hex_8d.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_inG_gen
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.L2.SG.Pf.admitted.AdmissibleVectors
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.L2.SG.Pf.admitted.AdmissibleVectors
theorem _root_.solution (z : Fin n × Fin n → ℝ) : inG ε (∑ p, ((z p : ℝ) : ℂ) • gen ε p) :=
  Finset.sum_induction _ (inG ε) (fun _ _ h1 h2 => inG_add h1 h2) inG_zero
    (fun p _ => inG_rsmul (z p) (inG_gen p))
end Formalism.L2.SG.Pf.admitted.AdmissibleVectors
