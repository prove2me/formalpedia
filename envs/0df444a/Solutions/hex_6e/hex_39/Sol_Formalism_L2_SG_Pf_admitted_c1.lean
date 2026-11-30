-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:30:55.487992+00:00
-- url     : https://prove2.me/submissions/21cca5da-f8b0-4b34-86cf-3c7ba79ed5a2

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_35.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_HasDerivAtDS
import Theorems.hex_c6.hex_8c.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_hasDerivAt_dS
import Theorems.hex_10.hex_e0.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_dS_mem
import Theorems.hex_78.hex_71.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_dS_lin
import Theorems.hex_f6.hex_63.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_dS_skew
import Theorems.hex_da.hex_e5.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_dS_conj
import Theorems.hex_c7.hex_35.Thm_Formalism_L2_SG_Pf_admitted_AdmissibleVectors_dS_mv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
namespace Formalism.L2.SG.Pf.admitted
theorem _root_.solution : CalculusOnSmoothVectors := by
  intro n ε H _ _ _ σ hσ w
  exact
    { der := fun X hX v hv => AdmissibleVectors.hasDerivAt_dS hσ w hv hX
      mem := fun X hX v hv => AdmissibleVectors.dS_mem hσ w hv hX
      lin := fun z v hv => AdmissibleVectors.dS_lin hσ w z hv
      skew := fun X hX u hu v hv => AdmissibleVectors.dS_skew hσ w hX hu hv
      conj := fun g X hX v hv => AdmissibleVectors.dS_conj hσ w g hX hv
      mv := fun X hX v hv => AdmissibleVectors.dS_mv hσ w hX hv }
end Formalism.L2.SG.Pf.admitted
