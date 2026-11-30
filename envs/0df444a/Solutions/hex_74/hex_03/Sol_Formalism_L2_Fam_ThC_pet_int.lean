-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.pet_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:01:15.901269+00:00
-- url     : https://prove2.me/submissions/19b66c53-48b4-445b-b87e-293b35714136

import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_b2.hex_d1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BaseFormAnisotropicOrthogonalSingle
import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Theorems.hex_92.hex_a1.Thm_Formalism_L2_Fam_ThC_mem_afC
import Theorems.hex_3c.hex_4d.Thm_Formalism_L2_Fam_ThC_mem_cuspC
import Theorems.hex_73.hex_d6.Thm_Formalism_L2_Fam_ThC_pairC_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (hE : VolEx D) (hA : SmAdd D) (hC : CuspInt D) (hI : PetInt D) (V : HSp D) (F : afC D V) (G : cuspC D V) :
    IntegrableOn (fun h => star (F.1 h) * G.1.1 h) (pairC V).2 (pairC V).1 :=
  hI V _ _ (pairC_spec hE V).1 (pairC_spec hE V).2.1 _ _ ((mem_afC hA).1 F.2) ((mem_afC hA).1 G.1.2)
    ((mem_cuspC hA hC).1 G.2)
end Formalism.L2.Fam.ThC
