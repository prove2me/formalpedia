-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.aeval_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:15:17.503497+00:00
-- url     : https://prove2.me/submissions/aaf78d3a-b70b-48bc-a6b4-4eafba8ddbfe

import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
import Theorems.hex_ac.hex_15.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_aeval_int
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal Polynomial
open scoped TensorProduct
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {r s : ℕ}
namespace PositivityTheory.ThKG.CayleyTransformDarboux
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] {C : Module.End ℂ M} {V : Submodule ℂ M} (h : ∀ x ∈ V, C x ∈ V)
    (p : ℂ[X]) {x : M} (hx : x ∈ V) : aeval C p x ∈ V := by
  have := aeval_int (C := C.restrict h) (C' := C) V.subtype (fun _ => rfl) p ⟨x, hx⟩
  rw [show aeval C p x = _ from this.symm]
  exact Subtype.mem _
end PositivityTheory.ThKG.CayleyTransformDarboux
