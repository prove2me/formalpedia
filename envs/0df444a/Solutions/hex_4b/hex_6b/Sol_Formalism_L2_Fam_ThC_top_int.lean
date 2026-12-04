-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.top_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:35:57.784902+00:00
-- url     : https://prove2.me/submissions/eec7deb8-47e3-473c-8ce0-3277f5b65f61

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
import Theorems.hex_e7.hex_68.Thm_Formalism_L2_Fam_ThC_embC_spec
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
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (G : FormGaps D) (hI : TopInt D) {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V} (h : EmbCond A B ι) (φ : afC D A)
    (F : cuspC D B) : IntegrableOn (fun x => star (φ.1 (embC h x)) * F.1.1 x) (pairC B).2 (pairC B).1 :=
  hI A B ι h.1 _ (embC_spec h) _ _ (pairC_spec G.volEx B).1 (pairC_spec G.volEx B).2.1 _ _ ((mem_afC G.add).1 φ.2)
    ((mem_afC G.add).1 F.1.2) ((mem_cuspC G.add G.cuspInt).1 F.2)
end Formalism.L2.Fam.ThC
