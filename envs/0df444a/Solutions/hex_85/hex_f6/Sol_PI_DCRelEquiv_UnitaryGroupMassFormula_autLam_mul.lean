-- Prove2me | solution 1 for PI.DCRelEquiv.UnitaryGroupMassFormula.autLam_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:34:29.392652+00:00
-- url     : https://prove2.me/submissions/6eb314d4-f20b-427c-a347-2a041916fb19

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.DCRelEquiv.UnitaryGroupMassFormula
theorem _root_.solution {n m : S.V ≃ₗ[E] S.V} (hn : IsAutLam S Λ n) (hm : IsAutLam S Λ m) :
    IsAutLam S Λ (n * m) := by
  unfold IsAutLam at hn hm ⊢
  exact ⟨Subgroup.mul_mem _ hn.1 hm.1, by rw [gmap_mul', hm.2, hn.2]⟩
end PI.DCRelEquiv.UnitaryGroupMassFormula
