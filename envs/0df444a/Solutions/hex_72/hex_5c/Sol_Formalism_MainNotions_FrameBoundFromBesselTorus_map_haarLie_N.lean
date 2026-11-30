-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.map_haarLie_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:30:41.494216+00:00
-- url     : https://prove2.me/submissions/3089fd98-879e-41d0-b300-09c1094bc1e4

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Theorems.hex_5f.hex_a4.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_det_scE_ne
import Theorems.hex_20.hex_77.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_continuous_expL
import Theorems.hex_41.hex_e9.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cjT_expL
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (κN : ENNReal) :
    (haarLie (Nset k r) κN).map (cjT k r κ τ) =
      haarLie (Nset k r) (κN * ENNReal.ofReal (deltaN k r κ τ)) := by
  have hA := det_scE_ne (k := k) (r := r) hκ hτ
  have e : cjT k r κ τ ∘ expL (Nset k r) = expL (Nset k r) ∘ ((scE k r κ τ).restrict (scE_mem hκ hτ)) :=
    funext (cjT_expL hκ hτ)
  have h0 : haarLie (Nset k r) κN = κN • (volume : Measure (lieE (Nset k r))).map (expL (Nset k r)) := rfl
  have h1 : haarLie (Nset k r) (κN * ENNReal.ofReal (deltaN k r κ τ)) =
      (κN * ENNReal.ofReal (deltaN k r κ τ)) • (volume : Measure (lieE (Nset k r))).map (expL (Nset k r)) := rfl
  rw [h0, h1, Measure.map_smul, Measure.map_map measurable_cjT (continuous_expL _).measurable, e,
    ← Measure.map_map (continuous_expL _).measurable
      ((scE k r κ τ).restrict (scE_mem hκ hτ)).continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hA, Measure.map_smul, smul_smul, deltaN,
    dif_pos (scE_mem hκ hτ)]
end Formalism.MainNotions.FrameBoundFromBesselTorus
