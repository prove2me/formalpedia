-- Prove2me | solution 1 for PI.BICNZ.lim_psi_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:46:16.381098+00:00
-- url     : https://prove2.me/submissions/b1c57385-ac96-425c-8891-6aa452dc86f0

import Definitions.hex_0a.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_MeasurableTripleProduct
import Definitions.hex_82.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_LimRightLimit
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_cb.hex_51.Thm_Formalism_QuantumDeterminants_unitary_weyl_normal_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
variable {k r : ℕ}
namespace PI.BICNZ
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {H M : Mat k r} (hH : H ∈ UWset k r z)
    (hM : M ∈ Nset k r) :
    psi k r z cStd (H⁻¹ * M * H⁻¹⁻¹) = Complex.exp (Complex.I * ((lam k r z M : ℝ) : ℂ)) := by
  unfold psi
  rw [(Formalism.QuantumDeterminants.unitary_weyl_normal_holds k r z hz _ (Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hH) M hM).2]
  rfl
end PI.BICNZ
