-- Prove2me | solution 1 for PIW.NormChiNBi.hA_mL_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:31:34.331574+00:00
-- url     : https://prove2.me/submissions/89044077-d28c-41d1-a01a-03444d8b816c

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
import Theorems.hex_bf.hex_ce.Thm_PIW_NormChiNBi_hA_add_right
import Theorems.hex_c4.hex_f8.Thm_PIW_NormChiNBi_hA_zero_right
import Theorems.hex_29.hex_20.Thm_PIW_NormChiNBi_hA_smul_right
import Theorems.hex_89.hex_18.Thm_PIW_NormChiNBi_hA_int
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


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
theorem _root_.solution (m : ℕ) {δ w : VA I} (hδ : δ ∈ mL I m) (hw : w ∈ I.Lf) :
    ∃ t ∈ IntAf I.F I.E, hA I w δ = (m : I.E ⊗[I.F] Af I.F) * t := by
  have hδ' : δ ∈ Submodule.span (IntAf I.F I.E)
      {y | ∃ x ∈ I.Lf, y = (m : I.E ⊗[I.F] Af I.F) • x} := hδ
  clear hδ
  induction hδ' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨hA I w x, hA_int I hw hx, by rw [hA_smul_right]⟩
  | zero => exact ⟨0, zero_mem _, by rw [hA_zero_right, mul_zero]⟩
  | add u v _ _ hu hv =>
    obtain ⟨t₁, ht₁, e₁⟩ := hu
    obtain ⟨t₂, ht₂, e₂⟩ := hv
    exact ⟨t₁ + t₂, add_mem ht₁ ht₂, by rw [hA_add_right, e₁, e₂, mul_add]⟩
  | smul c u _ hu =>
    obtain ⟨t, ht, e⟩ := hu
    exact ⟨c * t, mul_mem c.2 ht, by rw [Subring.smul_def, hA_smul_right, e]; ring⟩
end PIW.NormChiNBi
