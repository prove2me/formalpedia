-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gfStab_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:14:41.530396+00:00
-- url     : https://prove2.me/submissions/5481d8a7-8c2e-4ee6-97dc-51d2b8b1a5d2

import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum
import Definitions.hex_70.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_FixOfPos
import Theorems.hex_38.hex_a4.Thm_PI_UnitaryGroupMassFormula_GsFr_omW_UW
import Theorems.hex_18.hex_13.Thm_P2M_PI_UnitaryGroupMassFormula_GsFr_omW__UW_818839f23400
import Theorems.hex_31.hex_b8.Thm_PI_UnitaryGroupMassFormula_GsFr_fix_of_pos
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (hC : StabCore) : GfStab := by
  intro k r z z' hk hr hz hz' D0 y hy α hα β hβ hay
  have Wz' := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z'
  have hH := Formalism.QuantumDeterminants.hpkFacts k r
  have hy2 := hy
  have hay2 := hay
  obtain ⟨_, _, ⟨t, ht, hom⟩, ⟨t', ht', hom'⟩, _⟩ := hy2
  obtain ⟨_, _, ⟨s, hs, hos⟩, ⟨s', hs', hos'⟩, _⟩ := hay2
  refine hC k r z z' hk hr hz hz' D0 y hy α hα β hβ ?_ ?_ hay
  · rw [omW_UW hz hα hβ, hom, mulVec_smul] at hos
    have hαu : herm (Hpk k r) (α *ᵥ D0.nu) (α *ᵥ D0.nu) = 1 := by
      rw [Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH hα.1]; exact D0.nu_unit
    exact fix_of_pos D0.nu_unit hαu ht hs hos
  · rw [omW'_UW hz hz' hα hβ, hom', mulVec_smul] at hos'
    have hβu : herm (Hpk k r) (β⁻¹ *ᵥ D0.nu') (β⁻¹ *ᵥ D0.nu') = 1 := by
      rw [Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH (Wz'.inv_mem β hβ).1]; exact D0.nu'_unit
    exact fix_of_pos D0.nu'_unit hβu ht' hs' hos'
end PI.UnitaryGroupMassFormula.GsFr
