-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.TorusPowerExponential.am_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:32.697127+00:00
-- url     : https://prove2.me/submissions/d0a05409-0728-42a5-a52a-1bb99217973f

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
import Theorems.hex_c3.hex_52.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_gen_inG
import Theorems.hex_5e.hex_7e.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_lgen
import Theorems.hex_ae.hex_39.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_trace_re
import Theorems.hex_57.hex_3f.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_conj_inG
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
open Formalism.L2.SG.Pf.admitted.TorusPowerExponential
variable {n : ℕ}
namespace Formalism.L2.SG.Pf.admitted.TorusPowerExponential
theorem _root_.solution {ε : Fin n → Bool} (g : UJ ε) (p : Fin n × Fin n) :
    am g p = ∑ q, ((zc g p q : ℝ) : ℂ) • gen ε q := by
  have hre : ∀ q, ((trace (am g p * gen ε q)).re : ℂ) = trace (am g p * gen ε q) := fun q =>
    trace_re (conj_inG g (gen_inG ε p)) (gen_inG ε q)
  rw [← neg_neg (am g p), ← lgen ε (am g p), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← neg_smul]
  congr 1
  unfold zc
  push_cast
  rw [hre]
end Formalism.L2.SG.Pf.admitted.TorusPowerExponential
