-- Prove2me | solution 1 for PIW.NormChiNBi.hA_inAt_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:39:32.455161+00:00
-- url     : https://prove2.me/submissions/24903919-ff54-4a9d-beae-4a6f05c52245

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
import Theorems.hex_52.hex_66.Thm_PIW_NormChiNBi_hA_smul_left
import Theorems.hex_89.hex_18.Thm_PIW_NormChiNBi_hA_int
import Theorems.hex_04.hex_68.Thm_PIW_NormChiNBi_hA_mL_left
import Theorems.hex_56.hex_a8.Thm_PIW_NormChiNBi_bezout_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)
namespace PIW.NormChiNBi
theorem _root_.solution {g : ℕ} {δ w : VA I} (hδ : InAt I g g δ) (hδL : δ ∈ I.Lf) (hw : w ∈ I.Lf) :
    ∃ t ∈ IntAf I.F I.E, hA I δ w = (g : I.E ⊗[I.F] Af I.F) * t := by
  obtain ⟨c, hc, hcδ⟩ := hδ
  obtain ⟨t₁, ht₁, e₁⟩ := hA_mL_left I g hcδ hw
  rw [hA_smul_left, map_natCast] at e₁
  obtain ⟨u, v, huv⟩ := bezout_cast I hc
  refine ⟨u * t₁ + v * hA I δ w,
    add_mem (mul_mem (intCast_mem _ u) ht₁) (mul_mem (intCast_mem _ v) (hA_int I hδL hw)), ?_⟩
  linear_combination (-hA I δ w) * huv + (u : I.E ⊗[I.F] Af I.F) * e₁
end PIW.NormChiNBi
