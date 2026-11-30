-- Prove2me | solution 1 for CompanionTheory.D.Upq.QuotSetU.isClosed_Sset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:08:19.629796+00:00
-- url     : https://prove2.me/submissions/0548c50a-425d-4d12-bb74-a3a0a8fafe7b

import Mathlib
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_76.hex_29.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_SGroup
import Theorems.hex_0f.hex_5c.Thm_CompanionTheory_D_Upq_QuotSetU_isClosed_Nset
import Theorems.hex_b9.hex_bc.Thm_CompanionTheory_D_Upq_QuotSetU_mem_Sset_iff
import Theorems.hex_fb.hex_c0.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_inv_eq_UH
import Theorems.hex_e0.hex_8d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_weyl_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.QuotSetU
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW
variable {k r : ℕ}
local notation "𝕄" => Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ
variable {z : Fin (2 * r + k + 1) → ℂ}
namespace CompanionTheory.D.Upq.QuotSetU
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) : IsClosed (Sset k r z) := by
  haveI : CompactSpace (UWset k r z) := isCompact_iff_compactSpace.1 (unitary_weyl_compact k r z hz hT)
  have hc : Continuous fun p : UWset k r z × 𝕄 => Hpk k r * (p.1 : 𝕄)ᴴ * Hpk k r * p.2 :=
    (((continuous_const.matrix_mul
      (continuous_subtype_val.comp continuous_fst).matrix_conjTranspose).matrix_mul
        continuous_const).matrix_mul continuous_snd)
  have hT' : IsClosed {p : UWset k r z × 𝕄 | Hpk k r * (p.1 : 𝕄)ᴴ * Hpk k r * p.2 ∈ Nset k r} :=
    isClosed_Nset.preimage hc
  have e : Sset k r z = Prod.snd '' {p : UWset k r z × 𝕄 |
      Hpk k r * (p.1 : 𝕄)ᴴ * Hpk k r * p.2 ∈ Nset k r} := by
    ext g
    rw [mem_Sset_iff]
    constructor
    · rintro ⟨h, hh, hm⟩
      refine ⟨(⟨h, hh⟩, g), ?_, rfl⟩
      show Hpk k r * hᴴ * Hpk k r * g ∈ Nset k r
      rw [← inv_eq_UH hh.1]; exact hm
    · rintro ⟨⟨⟨h, hh⟩, g'⟩, hm, rfl⟩
      refine ⟨h, hh, ?_⟩
      show h⁻¹ * g' ∈ Nset k r
      rw [inv_eq_UH hh.1]; exact hm
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hT'
end CompanionTheory.D.Upq.QuotSetU
