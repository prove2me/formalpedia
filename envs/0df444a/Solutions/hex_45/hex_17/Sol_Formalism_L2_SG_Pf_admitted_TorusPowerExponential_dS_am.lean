-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.TorusPowerExponential.dS_am
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:53.874334+00:00
-- url     : https://prove2.me/submissions/4de65bb2-8f20-4f17-8fb8-5409996f6474

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
import Theorems.hex_83.hex_3b.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_am_eq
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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
namespace Formalism.L2.SG.Pf.admitted.TorusPowerExponential
theorem _root_.solution (hC : Calc ε σ D) (g : UJ ε) (p : Fin n × Fin n) {y : H} (hy : y ∈ D) :
    dS σ (umat g * gen ε p * umat g⁻¹) y = ∑ r, ((zc g p r : ℝ) : ℂ) • dS σ (gen ε r) y := by
  rw [show umat g * gen ε p * umat g⁻¹ = am g p from rfl, am_eq]
  exact hC.lin _ y hy
end Formalism.L2.SG.Pf.admitted.TorusPowerExponential
