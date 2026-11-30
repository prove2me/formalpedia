-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.TorusPowerExponential.cas_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:25.883008+00:00
-- url     : https://prove2.me/submissions/39b38b30-3d01-42a7-9244-2655e8c29bad

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
import Theorems.hex_c3.hex_52.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_gen_inG
import Theorems.hex_ed.hex_e6.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_dS_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
namespace Formalism.L2.SG.Pf.admitted.TorusPowerExponential
theorem _root_.solution (hC : Calc ε σ D) (c : ℂ) {v : H} (hv : v ∈ D) :
    Cas ε σ (c • v) = c • Cas ε σ v := by
  unfold Cas
  rw [smul_neg, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hg := gen_inG ε p
  rw [dS_smul hC hg c hv, dS_smul hC hg c (hC.mem _ hg v hv), smul_comm]
end Formalism.L2.SG.Pf.admitted.TorusPowerExponential
