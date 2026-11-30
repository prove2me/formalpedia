-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.TorusPowerExponential.dS_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:39.486247+00:00
-- url     : https://prove2.me/submissions/1cd9f996-70cb-4962-b5b5-7a8935c2785a

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add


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
theorem _root_.solution (hC : Calc ε σ D) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) {u v : H} (hu : u ∈ D)
    (hv : v ∈ D) : dS σ X (u + v) = dS σ X u + dS σ X v := by
  have h := (hC.der X hX u hu).add (hC.der X hX v hv)
  have e : (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (u + v)) =
      fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) u + σ (NormedSpace.exp ((t : ℂ) • X)) v := by
    funext t
    exact map_add _ _ _
  show deriv (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (u + v)) 0 = _
  rw [e]
  exact h.deriv
end Formalism.L2.SG.Pf.admitted.TorusPowerExponential
