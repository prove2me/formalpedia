-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isIntegrallyClosed_chart_01fc0143be1d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:37:08.079532+00:00
-- url     : https://prove2.me/submissions/0807981a-2634-41b9-9686-2b871e37d2e6

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Theorems.hex_ef.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_ne_zero_of_generic_5326028a3b37
import Theorems.hex_d0.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_injective_chart_9e5bcd92a30d
import Theorems.hex_cd.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_adjoin_chart_eq_c63f4fa08934

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (k : Fin (D + 1)) : IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range fun i => l i / l k)) := by
  have hr : (aeval (R := ℚ) (fun i : {i // i ≠ k} => l i / l k)).range =
      Algebra.adjoin ℚ (Set.range fun i => l i / l k) := by
    rw [← Algebra.adjoin_range_eq_range_aeval, adjoin_chart_eq (ne_zero_of_generic hgen) k]
  let e := (AlgEquiv.ofInjective _ (injective_chart hgen k)).trans (Subalgebra.equivOfEq _ _ hr)
  have : UniqueFactorizationMonoid (Algebra.adjoin ℚ (Set.range fun i => l i / l k)) :=
    e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  infer_instance
end GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
