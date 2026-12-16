-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_concrete
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:03:41.102284+00:00
-- url     : https://prove2.me/submissions/25c9c138-9908-48b2-bc2f-74998b88251c

import Mathlib
import Theorems.hex_a5.hex_db.Thm_Chemotaxis_Paper3_intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
/-- The faithful constants use exactly the discrete unit-interval Neumann
critical spectrum. -/
theorem intervalDomainMSectorialPaper3Constants_usesCriticalSpectrum
    (p : CM2Params) (M0 uBar vLower : ℝ) :
    Paper3ConstantsUsesCriticalSpectrum unitIntervalNeumannSpectrum p
      (intervalDomainMSectorialPaper3Constants p M0 uBar vLower) := by
  intro uStar _huStar
  rfl
@[simp] theorem intervalDomainMSectorialStabilityNorms_c1Distance
    (f g : intervalDomainM.Point → ℝ) :
    intervalDomainMSectorialStabilityNorms.c1Distance f g =
      intervalDomainSectorialC1Distance f g := rfl
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE

theorem solution
    (p : CM2Params) (M0 uBar vLower : ℝ) :
    Theorem_2_2_EventualExponentialStability
      intervalDomainM p unitIntervalNeumannSpectrum
        intervalDomainMSectorialStabilityNorms
        (intervalDomainMSectorialPaper3Constants p M0 uBar vLower) :=
  intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum p
    (intervalDomainMSectorialPaper3Constants p M0 uBar vLower)
    (intervalDomainMSectorialPaper3Constants_usesCriticalSpectrum
      p M0 uBar vLower)
