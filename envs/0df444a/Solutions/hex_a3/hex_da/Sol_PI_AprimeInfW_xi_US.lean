-- Prove2me | solution 1 for PI.AprimeInfW.xi_US
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:10.334808+00:00
-- url     : https://prove2.me/submissions/9dd78705-cb4c-4b4a-9bac-3e5a8b9a7c09

import Mathlib
import Definitions.hex_66.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
import Definitions.hex_79.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix
variable {n k m : ℕ} (ε : Fin n → Bool) (S : Finset (Fin n)) (eS : Fin k ≃ {i // i ∈ S})
  (eU : Fin m ≃ {i // i ∉ S}) {η : Type} [Fintype η] (H : EuclideanSpace ℝ η →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)
namespace PI.AprimeInfW
theorem _root_.solution (z) (a : Fin m) (b : Fin k) :
    xiF ε S eS eU H z (eU a) (eS b) = -(sgn ε (eU a) * sgn ε (eS b)) * star (r2 * cpx z.1 b a) := by
  simp [xiF, (eU a).2, (eS b).2]
end PI.AprimeInfW
