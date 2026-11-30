-- Prove2me | solution 1 for GlobalTheory.SnMass.NEntry.tri_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:16:28.106999+00:00
-- url     : https://prove2.me/submissions/31c5c1e3-67f0-442a-a2a3-70d8ee265390

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Definitions.hex_0d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentCoordinates
import Theorems.hex_0f.hex_69.Thm_GlobalTheory_SnMass_NEntry_unip_NB
import Theorems.hex_78.hex_fe.Thm_GlobalTheory_SnMass_NEntry_unip_NS
import Theorems.hex_28.hex_1d.Thm_GlobalTheory_SnMass_NEntry_cj_mp
import Theorems.hex_66.hex_de.Thm_GlobalTheory_SnMass_NEntry_cont_tri
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.SnMass
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.NEntry
variable {k r : ℕ}
namespace GlobalTheory.SnMass.NEntry
theorem _root_.solution (x : UT r → ℂ) : MeasurePreserving (tri (k := k) x) volume volume := by
  have hI : (volume : Measure ((UT r → ℂ) × (Fin r → ℝ))).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant
  exact ((unip_NB (k := k) x).1.comp cj_mp.1).skew_product (g := fun B v => shift x B + (v + NS x v))
    (cont_tri.comp (Continuous.prodMk_right x)).snd.measurable
    (Filter.Eventually.of_forall fun B => ((measurePreserving_add_left volume (shift x B)).comp (unip_NS x).1).map_eq)
end GlobalTheory.SnMass.NEntry
